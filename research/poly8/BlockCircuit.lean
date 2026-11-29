import XorNet

open PolyMul PolyBlock PolyNet

namespace PolyCircuit

-- A staged Boolean circuit. Rewiring is free fanout; parallel copies are charged separately.
inductive Circuit : Type → Type → Type 1 where
  | wire {I O : Type} : (O → I) → Circuit I O
  | xor : Circuit Bool Unit
  | and : Circuit Bool Unit
  | linear {p q : Nat} (net : XorNet p q) (valid : net.valid = true) :
      Circuit (Fin p) (Fin q)
  | then {I U O : Type} : Circuit I U → Circuit U O → Circuit I O
  | beside {I J O P : Type} : Circuit I O → Circuit J P → Circuit (Sum I J) (Sum O P)
  | copies {I O : Type} (k : Nat) : Circuit I O → Circuit (Fin k × I) (Fin k × O)

def Circuit.run : Circuit I O → (I → Bool) → O → Bool
  | .wire f, x, i => x (f i)
  | .xor, x, _ => x false ^^ x true
  | .and, x, _ => x false && x true
  | .linear net _, x, i => net.eval x i
  | .then a b, x, i => b.run (a.run x) i
  | .beside a _, x, .inl i => a.run (fun j => x (.inl j)) i
  | .beside _ b, x, .inr i => b.run (fun j => x (.inr j)) i
  | .copies _ a, x, (j, i) => a.run (fun t => x (j, t)) i

def Circuit.cost : Circuit I O → Nat
  | .wire _ => 0
  | .xor => 1
  | .and => 1
  | .linear net _ => net.gates.length
  | .then a b => a.cost + b.cost
  | .beside a b => a.cost + b.cost
  | .copies k a => k * a.cost

theorem sum_fin_add (f : Fin (p+q) → Bool) :
    xorSum (List.finRange (p+q)) f =
      (xorSum (List.finRange p) (fun i => f (Fin.castAdd q i)) ^^
       xorSum (List.finRange q) (fun i => f (Fin.natAdd p i))) := by
  induction q with
  | zero => simp only [Nat.add_zero, List.finRange_zero, xorSum, Bool.xor_false]
            rfl
  | succ q ih =>
    change xorSum (List.finRange (p+q+1)) f = _
    rw [List.finRange_succ_last (n := p+q), sum_append, sum_map]
    rw [ih]
    rw [List.finRange_succ_last (n := q), sum_append, sum_map]
    simp only [xorSum, Bool.xor_false, Bool.xor_assoc]
    rfl

abbrev MulCirc (n : Nat) := Circuit (Sum (Fin n) (Fin n)) (Fin (2*n-1))

def Multiplies (c : MulCirc n) : Prop :=
  ∀ x d, c.run x d = convolution (fun i => x (.inl i)) (fun j => x (.inr j)) d.val

def matrix (net : XorNet p q) (o : Fin q) (i : Fin p) : Bool :=
  (net.mask o).testBit i.val

def w (net : XorNet r (2*n-1)) (s : Nat) (t : Fin r) : Bool :=
  if hs : s < 2*n-1 then matrix net ⟨s,hs⟩ t else false

def previous (net : XorNet r (2*n-1)) (s : Nat) (t : Fin r) : Bool :=
  if s = 0 then false else w net (s-1) t

def stitch (normal : XorNet r (2*n-1)) (o : Fin (n+n)) (i : Fin (r+r)) : Bool :=
  if hl : i.val < r then w normal o.val ⟨i.val,hl⟩
  else previous normal o.val ⟨i.val-r, by have := i.isLt; omega⟩

structure Split (n r : Nat) where
  left : XorNet n r
  right : XorNet n r
  normal : XorNet r (2*n-1)
  extended : XorNet (r+r) (n+n)
  leftValid : left.valid = true
  rightValid : right.valid = true
  normalValid : normal.valid = true
  extendedValid : extended.valid = true
  coeff : ∀ (s : Fin (2*n-1)) (i j : Fin n),
    xorSum (List.finRange r) (fun t => matrix normal s t &&
      matrix left t i && matrix right t j) = decide (i.val + j.val = s.val)
  stitched : ∀ s i, matrix extended s i = stitch normal s i

theorem convolution_past_end (a b : Fin n → Bool) (s : Nat) (h : 2*n-1 ≤ s) :
    convolution a b s = false := by
  unfold convolution
  have neq (i j : Fin n) : i.val + j.val ≠ s := by
    have := i.isLt
    have := j.isLt
    omega
  simp only [neq, decide_false, Bool.false_and, sum_false]

theorem scalar (d : Split n r) (s : Nat) (a b : Fin n → Bool) :
    xorSum (List.finRange r) (fun t => w d.normal s t &&
      (lin (matrix d.left t) a && lin (matrix d.right t) b)) = convolution a b s := by
  by_cases h : s < 2*n-1
  · have cs : ∀ k, k < 2*n-1 → ∀ i j,
        coefficient (List.finRange r) (matrix d.left) (matrix d.right)
          (fun t k => w d.normal k t) k i j = decide (i.val + j.val=k) := by
      intro k hk i j
      simpa only [coefficient, w, dif_pos hk] using d.coeff ⟨k,hk⟩ i j
    exact correct_of_coefficients _ _ _ _ cs a b s h
  · simp only [w, dif_neg h, Bool.false_and, sum_false, convolution_past_end a b s (by omega)]

def join (a b : Fin r → Bool) (i : Fin (r+r)) : Bool :=
  if h : i.val < r then a ⟨i.val,h⟩ else b ⟨i.val-r,by have := i.isLt; omega⟩

theorem extended_eval (d : Split n r) (a b : Fin r → Bool) (s : Fin (n+n)) :
    d.extended.eval (join a b) s =
      (lin (w d.normal s.val) a ^^ lin (previous d.normal s.val) b) := by
  rw [d.extended.eval_eq (stitch d.normal) d.stitched]
  unfold lin
  rw [sum_fin_add]
  have left (i : Fin r) : (Fin.castAdd r i).val < r := i.isLt
  have right (i : Fin r) : ¬ (Fin.natAdd r i).val < r := by
    change ¬ r+i.val < r
    omega
  have back (i : Fin r) : (Fin.natAdd r i).val-r=i.val := by
    change r+i.val-r=i.val
    omega
  simp only [stitch, join, dif_pos (left _), dif_neg (right _),
    back]
  rfl

def flatIndex (i : Fin n) (j : Fin m) : Fin (n*m) :=
  ⟨m*i.val+j.val, by
    have h := Nat.mul_le_mul_left m (Nat.succ_le_of_lt i.isLt)
    rw [Nat.mul_succ, Nat.mul_comm m n] at h
    have := j.isLt
    omega⟩

abbrev ChildSignals (r m : Nat) := Fin r × Fin (2*m-1)
abbrev SplitOutputs (n m : Nat) := Sum (Fin (m-1) × Fin (n+n)) (Fin (2*n-1))

def prep (d : Split n r) (m : Nat) :
    Circuit (Sum (Fin (n*m)) (Fin (n*m))) (Fin r × Sum (Fin m) (Fin m)) :=
  .then (.wire (fun
    | .inl (j,i) => .inl (flatIndex i j)
    | .inr (j,i) => .inr (flatIndex i j)))
    (.then (.beside (.copies m (.linear d.left d.leftValid))
                    (.copies m (.linear d.right d.rightValid)))
      (.wire (fun
        | (t, .inl j) => .inl (j,t)
        | (t, .inr j) => .inr (j,t))))

def products (d : Split n r) (child : MulCirc m) :
    Circuit (Sum (Fin (n*m)) (Fin (n*m))) (ChildSignals r m) :=
  .then (prep d m) (.copies r child)

def mixIndex (j : Fin (m-1)) (i : Fin (r+r)) : ChildSignals r m :=
  if h : i.val<r then (⟨i.val,h⟩, ⟨j.val,by have := j.isLt; omega⟩)
  else (⟨i.val-r,by have := i.isLt; omega⟩, ⟨m+j.val,by have := j.isLt; omega⟩)

def post (d : Split n r) (hm : 0 < m) : Circuit (ChildSignals r m) (SplitOutputs n m) :=
  .then (.wire (fun
    | .inl (j,i) => mixIndex j i
    | .inr t => (t, ⟨m-1,by omega⟩)))
    (.beside (.copies (m-1) (.linear d.extended d.extendedValid))
             (.linear d.normal d.normalValid))

def coeffAddress (m : Nat) : SplitOutputs n m → Nat
  | .inl (j,s) => m*s.val+j.val
  | .inr s => m*s.val+(m-1)

private theorem sBound (hm : 0<m) (k : Fin (2*(n*m)-1)) : k.val/m < n+n := by
  apply (Nat.div_lt_iff_lt_mul hm).2
  have hi := k.isLt
  rw [Nat.add_mul]
  omega

def outputIndex (hn : 0<n) (hm : 0<m) (k : Fin (2*(n*m)-1)) : SplitOutputs n m :=
  if h : k.val % m < m-1 then
    .inl (⟨k.val % m,h⟩, ⟨k.val/m,sBound hm k⟩)
  else .inr ⟨k.val/m, by
    have jlt := Nat.mod_lt k.val hm
    have hd := Nat.div_add_mod k.val m
    have hs := sBound hm k
    have hk := k.isLt
    apply Nat.lt_of_not_ge
    intro hs'
    have eq : k.val/m = n+n-1 := by omega
    have half : (n+n-1)+1 = n+n := by omega
    have means : m*(n+n-1)+m = (n+n)*m := by
      simpa only [Nat.mul_succ, Nat.mul_comm m (n+n)] using congrArg (m*·) half
    rw [eq] at hd
    rw [Nat.add_mul] at means
    omega⟩

theorem address_index (hn : 0<n) (hm : 0<m) (k : Fin (2*(n*m)-1)) :
    coeffAddress m (outputIndex hn hm k) = k.val := by
  unfold outputIndex
  split
  · exact Nat.div_add_mod k.val m
  · rename_i hp
    have mj := Nat.mod_lt k.val hm
    change m*(k.val/m)+(m-1)=k.val
    have eq : m-1 = k.val % m := by omega
    rw [eq, Nat.div_add_mod]

def transferred (d : Split n r) (hn : 0<n) (hm : 0<m) (child : MulCirc m) :
    MulCirc (n*m) :=
  .then (.then (products d child) (post d hm)) (.wire (outputIndex hn hm))

theorem transferred_cost (d : Split n r) (hn : 0<n) (hm : 0<m) (child : MulCirc m) :
    (transferred d hn hm child).cost =
      r*child.cost + m*(d.left.gates.length+d.right.gates.length)
        + (m-1)*d.extended.gates.length + d.normal.gates.length := by
  simp only [transferred, products, prep, post, Circuit.cost, Nat.zero_add, Nat.add_zero, Nat.mul_add]
  omega

theorem products_eq (d : Split n r) (child : MulCirc m) (hc : Multiplies child)
    (x : Sum (Fin (n*m)) (Fin (n*m)) → Bool) (t : Fin r) (k : Fin (2*m-1)) :
    (products d child).run x (t,k) =
      productAt (matrix d.left) (matrix d.right)
        (fun i j => x (.inl (flatIndex i j))) (fun i j => x (.inr (flatIndex i j))) t k.val := by
  unfold products prep
  simp only [Circuit.run]
  rw [hc]
  unfold productAt
  rw [coeffPair_eq]
  congr 1
  · funext j
    exact d.left.eval_eq (matrix d.left) (by intros; rfl) _ t
  · funext j
    exact d.right.eval_eq (matrix d.right) (by intros; rfl) _ t

private theorem prev_lin (net : XorNet r (2*n-1)) (p : Fin r → Nat → Bool) (s k : Nat) :
    lin (previous net s) (fun t => p t k) =
      if s=0 then false else reconstruct (w net) p (s-1) k := by
  by_cases h : s=0
  · simp only [lin, previous, h, ↓reduceIte, Bool.false_and, sum_false]
  · simp only [lin, previous, h, ↓reduceIte, reconstruct]

theorem post_eq (d : Split n r) (hm : 0<m) (a b : Block n m)
    (p : ChildSignals r m → Bool)
    (hp : ∀ t k, p (t,k) = productAt (matrix d.left) (matrix d.right) a b t k.val)
    (out : SplitOutputs n m) :
    (post d hm).run p out = flatSpec a b (coeffAddress m out) := by
  have factor (s k : Nat) :
      reconstruct (w d.normal) (productAt (matrix d.left) (matrix d.right) a b) s k =
        band a b s k := band_factor _ _ _ (scalar d) _ _ _ _
  cases out with
  | inl data =>
    rcases data with ⟨j,s⟩
    change d.extended.eval (fun i => p (mixIndex j i)) s = flatSpec a b (m*s.val+j.val)
    have hinput :
        (fun i => p (mixIndex j i)) =
          join (fun t => productAt (matrix d.left) (matrix d.right) a b t j.val)
            (fun t => productAt (matrix d.left) (matrix d.right) a b t (m+j.val)) := by
      funext i
      unfold mixIndex join
      split <;> simp only [*, dif_pos, dif_neg, hp]
    rw [hinput, extended_eval, prev_lin]
    change (reconstruct (w d.normal) (productAt (matrix d.left) (matrix d.right) a b) s.val j.val ^^ _) = _
    simp only [factor, assemble a b hm s.val j.val (by have := j.isLt; omega)]
  | inr s =>
    change d.normal.eval (fun t => p (t, ⟨m-1,by omega⟩)) s =
      flatSpec a b (m*s.val+(m-1))
    rw [d.normal.eval_eq (matrix d.normal) (by intros; rfl)]
    simp only [hp]
    have normal :
        lin (matrix d.normal s) (fun t => productAt (matrix d.left) (matrix d.right) a b t (m-1)) =
        reconstruct (w d.normal) (productAt (matrix d.left) (matrix d.right) a b) s.val (m-1) := by
      simp only [lin, reconstruct, w, dif_pos s.isLt]
    rw [normal, factor, assemble a b hm s.val (m-1) (by omega), band_edge]
    split <;> simp only [Bool.xor_false]

theorem transferred_eq_flat (d : Split n r) (hn : 0<n) (hm : 0<m) (child : MulCirc m)
    (hc : Multiplies child) (x : Sum (Fin (n*m)) (Fin (n*m)) → Bool)
    (k : Fin (2*(n*m)-1)) :
    (transferred d hn hm child).run x k =
      flatSpec (fun i j => x (.inl (flatIndex i j))) (fun i j => x (.inr (flatIndex i j))) k.val := by
  change (post d hm).run ((products d child).run x) (outputIndex hn hm k) = _
  rw [post_eq d hm _ _ _ (products_eq d child hc x), address_index]

private theorem fin_vals (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last, List.range_succ, List.map_append]
    simp only [List.map_map, List.map_cons, List.map_nil]
    rw [show (Fin.val ∘ @Fin.castSucc n) = Fin.val by funext i; rfl]
    rw [ih]
    rfl

theorem sum_fin_vals (f : Nat → Bool) (n : Nat) :
    xorSum (List.finRange n) (fun i => f i.val) = xorSum (List.range n) f := by
  rw [← sum_map, fin_vals]

theorem sum_addresses (n m : Nat) (f : Nat → Bool) :
    xorSum (List.range (n*m)) f =
      xorSum (List.range n) (fun i =>
        xorSum (List.range m) (fun u => f (m*i+u))) := by
  induction n with
  | zero => simp only [Nat.zero_mul, List.range_zero, xorSum]
  | succ n ih =>
    rw [Nat.succ_mul, List.range_add, sum_append, sum_map, ih]
    rw [List.range_succ, sum_append]
    simp only [xorSum, Bool.xor_false, Nat.mul_comm n m]

def extBit (a : Fin q → Bool) (i : Nat) : Bool :=
  if h : i < q then a ⟨i,h⟩ else false

private theorem at_fin (a : Fin q → Bool) (i : Fin q) : extBit a i.val = a i := by
  simp only [extBit, dif_pos i.isLt]

theorem flat_eq_ordinary (a b : Fin (n*m) → Bool) (d : Nat) :
    flatSpec (fun i u => a (flatIndex i u)) (fun j v => b (flatIndex j v)) d =
      convolution a b d := by
  let term := fun i j : Nat => decide (i+j=d) && extBit a i && extBit b j
  let finTerm := fun (i j : Fin n) (u v : Fin m) =>
    decide (m*(i.val+j.val)+u.val+v.val=d) && a (flatIndex i u) && b (flatIndex j v)
  have convolution_as_nat : convolution a b d =
      xorSum (List.range (n*m)) (fun i => xorSum (List.range (n*m)) (term i)) := by
    have inner (i : Nat) := sum_fin_vals (term i) (n*m)
    have outer := sum_fin_vals (fun i => xorSum (List.range (n*m)) (term i)) (n*m)
    unfold convolution
    simp only [← at_fin a, ← at_fin b]
    change (xorSum (List.finRange (n*m)) fun i =>
      xorSum (List.finRange (n*m)) fun j => term i.val j.val) = _
    simpa only [inner] using outer
  have flat_as_fin : flatSpec (fun i u => a (flatIndex i u)) (fun j v => b (flatIndex j v)) d =
      xorSum (List.finRange n) (fun i => xorSum (List.finRange n) (fun j =>
        xorSum (List.finRange m) (fun u => xorSum (List.finRange m) (finTerm i j u)))) := by
    change (xorSum (pairs (List.finRange n) (List.finRange n)) (fun ij =>
      xorSum (pairs (List.finRange m) (List.finRange m)) (fun uv => finTerm ij.1 ij.2 uv.1 uv.2))) = _
    rw [pair_sum (List.finRange n) (List.finRange n) (fun i j =>
      xorSum (pairs (List.finRange m) (List.finRange m)) (fun uv => finTerm i j uv.1 uv.2))]
    simp only [pair_sum (List.finRange m) (List.finRange m) (finTerm _ _)]
  rw [flat_as_fin, convolution_as_nat, sum_addresses n m]
  have nested (i u : Nat) : xorSum (List.range (n*m)) (term (m*i+u)) =
      xorSum (List.range n) (fun j => xorSum (List.range m) (fun v => term (m*i+u) (m*j+v))) :=
    sum_addresses n m _
  simp only [nested]
  have swapped (i : Nat) :
      xorSum (List.range m) (fun u =>
        xorSum (List.range n) (fun j => xorSum (List.range m) (fun v => term (m*i+u) (m*j+v)))) =
      xorSum (List.range n) (fun j =>
        xorSum (List.range m) (fun u => xorSum (List.range m) (fun v => term (m*i+u) (m*j+v)))) :=
    sum_swap _ _ _
  simp only [swapped]
  let g := fun i j u v => term (m*i+u) (m*j+v)
  change _ = xorSum (List.range n) (fun i => xorSum (List.range n) (fun j =>
    xorSum (List.range m) (fun u => xorSum (List.range m) (g i j u))))
  symm
  refine (sum_fin_vals (fun i => xorSum (List.range n) (fun j =>
    xorSum (List.range m) (fun u => xorSum (List.range m) (g i j u)))) n).symm.trans ?_
  apply congrArg (xorSum (List.finRange n))
  funext i
  refine (sum_fin_vals (fun j => xorSum (List.range m) (fun u =>
    xorSum (List.range m) (g i.val j u))) n).symm.trans ?_
  apply congrArg (xorSum (List.finRange n))
  funext j
  refine (sum_fin_vals (fun u => xorSum (List.range m) (g i.val j.val u)) m).symm.trans ?_
  apply congrArg (xorSum (List.finRange m))
  funext u
  refine (sum_fin_vals (g i.val j.val u.val) m).symm.trans ?_
  apply congrArg (xorSum (List.finRange m))
  funext v
  have address : m*(i.val+j.val)+u.val+v.val = (m*i.val+u.val)+(m*j.val+v.val) := by
    rw [Nat.mul_add]
    omega
  have ha : extBit a (m*i.val+u.val) = a (flatIndex i u) := at_fin a (flatIndex i u)
  have hb : extBit b (m*j.val+v.val) = b (flatIndex j v) := at_fin b (flatIndex j v)
  simp only [finTerm, g, term, address, ha, hb]

theorem transferred_multiplies (d : Split n r) (hn : 0<n) (hm : 0<m)
    (child : MulCirc m) (hc : Multiplies child) :
    Multiplies (transferred d hn hm child) := by
  intro x k
  rw [transferred_eq_flat d hn hm child hc x k]
  exact flat_eq_ordinary (fun i => x (.inl i)) (fun j => x (.inr j)) k.val

def Optimal (n k : Nat) : Prop :=
  (∃ c : MulCirc n, Multiplies c ∧ c.cost = k) ∧
  (∀ c : MulCirc n, Multiplies c → k ≤ c.cost)

theorem recursion (d : Split n r) (hn : 0<n) (hm : 0<m) (M : Nat → Nat)
    (minChild : Optimal m (M m)) (minFull : Optimal (n*m) (M (n*m))) :
    M (n*m) ≤ r*M m + m*(d.left.gates.length+d.right.gates.length)
            + (m-1)*d.extended.gates.length + d.normal.gates.length := by
  obtain ⟨c,hc,cost⟩ := minChild.1
  have bound := minFull.2 (transferred d hn hm c) (transferred_multiplies d hn hm c hc)
  rwa [transferred_cost, cost] at bound

-- These constructors realize schoolbook convolution and witness that the gate minimum exists.
def xorCircuit (items : List α) (operand : α → Circuit I Unit) (zero : Circuit I Unit) : Circuit I Unit :=
  match items with
  | [] => zero
  | a :: rest =>
    .then (.wire (fun | .inl i => i | .inr i => i))
      (.then (.beside (operand a) (xorCircuit rest operand zero))
        (.then (.wire (fun b => if b then .inr () else .inl ())) .xor))

theorem xorCircuit_run (items : List α) (operand : α → Circuit I Unit)
    (zero : Circuit I Unit) (x : I → Bool) (hz : zero.run x () = false) :
    (xorCircuit items operand zero).run x () = xorSum items (fun i => (operand i).run x ()) := by
  induction items with
  | nil => exact hz
  | cons a rest ih =>
    change ((operand a).run x () ^^ (xorCircuit rest operand zero).run x ()) = _
    rw [ih]
    rfl

def collect (q : Nat) (operand : Fin q → Circuit I Unit) : Circuit I (Fin q) :=
  match q with
  | 0 => .wire Fin.elim0
  | q+1 =>
    .then (.wire (fun | .inl i => i | .inr i => i))
      (.then (.beside (operand 0) (collect q (fun i => operand i.succ)))
        (.wire (Fin.cases (.inl ()) (fun i => .inr i))))

theorem collect_run (q : Nat) (operand : Fin q → Circuit I Unit) (x : I → Bool) (j : Fin q) :
    (collect q operand).run x j = (operand j).run x () := by
  induction q with
  | zero => exact Fin.elim0 j
  | succ q ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · exact ih _ j

def zeroWire (i : I) : Circuit I Unit := .then (.wire (fun _ => i)) .xor

def schoolTerm (d : Nat) (ij : Fin n × Fin n) :
    Circuit (Sum (Fin n) (Fin n)) Unit :=
  if ij.1.val + ij.2.val = d then
    .then (.wire (fun b => if b then .inr ij.2 else .inl ij.1)) .and
  else zeroWire (.inl ij.1)

def schoolbook : (n : Nat) → MulCirc n
  | 0 => .wire Fin.elim0
  | n+1 => collect (2*(n+1)-1) (fun d =>
      xorCircuit (pairs (List.finRange (n+1)) (List.finRange (n+1)))
        (schoolTerm d.val) (zeroWire (.inl 0)))

theorem schoolbook_multiplies (n : Nat) : Multiplies (schoolbook n) := by
  intro x d
  cases n with
  | zero => exact Fin.elim0 d
  | succ n =>
    unfold schoolbook
    rw [collect_run, xorCircuit_run _ _ _ _ (by simp only [zeroWire, Circuit.run, Bool.xor_self])]
    have term (ij : Fin (n+1) × Fin (n+1)) :
        (schoolTerm d.val ij).run x () = (decide (ij.1.val+ij.2.val=d.val) &&
          x (.inl ij.1) && x (.inr ij.2)) := by
      unfold schoolTerm
      split <;> simp_all only [zeroWire, Circuit.run, decide_true, decide_false,
        Bool.xor_self, Bool.true_and, Bool.false_and] <;> rfl
    simp only [term]
    exact pair_sum _ _ (fun i j => decide (i.val+j.val=d.val) && x (.inl i) && x (.inr j))

private theorem optimal_at_most (n k : Nat) (c : MulCirc n) (hc : Multiplies c) (h : c.cost ≤ k) :
    ∃ j, Optimal n j := by
  induction k using Nat.strongRecOn generalizing c with
  | ind k ih =>
    by_cases hsmaller : ∃ d : MulCirc n, Multiplies d ∧ d.cost < c.cost
    · obtain ⟨d,hd,hcost⟩ := hsmaller
      exact ih d.cost (by omega) d hd (Nat.le_refl _)
    · exact ⟨c.cost, ⟨c,hc,rfl⟩, fun d hd =>
        Nat.le_of_not_gt (fun ht => hsmaller ⟨d,hd,ht⟩)⟩

theorem optimal_exists (n : Nat) : ∃ k, Optimal n k :=
  optimal_at_most n _ (schoolbook n) (schoolbook_multiplies n) (Nat.le_refl _)

noncomputable def M (n : Nat) : Nat := Classical.choose (optimal_exists n)

theorem M_optimal (n : Nat) : Optimal n (M n) := Classical.choose_spec (optimal_exists n)

end PolyCircuit
