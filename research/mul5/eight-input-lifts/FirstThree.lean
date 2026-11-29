import Std

namespace FirstThree

/-- Binary linear evaluation. The recursion exposes its XOR linearity. -/
def dotIndices (a x : BitVec n) : List Nat → Bool
  | [] => false
  | j :: js => (a.getLsbD j && x.getLsbD j) ^^ dotIndices a x js

def dot (a x : BitVec n) : Bool := dotIndices a x (List.range n)

theorem dot_add (a b x : BitVec n) : dot (a ^^^ b) x = (dot a x ^^ dot b x) := by
  unfold dot
  induction List.range n with
  | nil => rfl
  | cons j js ih =>
    simp only [dotIndices, BitVec.getLsbD_xor, ih]
    have shuffle (u v p q r : Bool) :
        (((u ^^ v) && p) ^^ (q ^^ r)) = (((u && p) ^^ q) ^^ ((v && p) ^^ r)) := by
      decide +revert
    exact shuffle _ _ _ _ _

theorem dot_zero (x : BitVec n) : dot 0#n x = false := by
  unfold dot
  induction List.range n with
  | nil => rfl
  | cons j js ih => simp [dotIndices, ih]

structure Aff (n : Nat) where
  coeff : BitVec n
  bias : Bool

def Aff.eval (a : Aff n) (x : BitVec n) := dot a.coeff x ^^ a.bias
def Aff.add (a b : Aff n) : Aff n := ⟨a.coeff ^^^ b.coeff, a.bias ^^ b.bias⟩
def Aff.zero (n : Nat) : Aff n := ⟨0#n, false⟩

def Aff.scale (t : Bool) (a : Aff n) : Aff n := if t then a else Aff.zero n

def InPair (c a b : BitVec n) : Prop := c = 0#n ∨ c = a ∨ c = b ∨ c = a ^^^ b

def PairIndependent (a b : BitVec n) : Prop := a ≠ 0#n ∧ b ≠ 0#n ∧ a ≠ b

theorem Aff.eval_add (a b : Aff n) (x : BitVec n) :
    (a.add b).eval x = (a.eval x ^^ b.eval x) := by
  simp only [Aff.add, Aff.eval, dot_add]
  have shuffle (p q r s : Bool) : ((p ^^ q) ^^ (r ^^ s)) = ((p ^^ r) ^^ (q ^^ s)) := by
    decide +revert
  exact shuffle _ _ _ _

theorem Aff.eval_zero (x : BitVec n) : (Aff.zero n).eval x = false := by
  simp [Aff.zero, Aff.eval, dot_zero]

theorem Aff.eval_scale (t : Bool) (a : Aff n) (x : BitVec n) :
    (Aff.scale t a).eval x = (t && a.eval x) := by
  cases t <;> simp [Aff.scale, Aff.eval_zero]

theorem dependent_product (a b : Aff n) (h : ¬ PairIndependent a.coeff b.coeff) :
    ∃ r : Aff n, ∀ x, (a.eval x && b.eval x) = r.eval x := by
  by_cases ha : a.coeff = 0#n
  · refine ⟨Aff.scale a.bias b, ?_⟩
    intro x
    rw [Aff.eval_scale]
    simp [Aff.eval, ha, dot_zero]
  by_cases hb : b.coeff = 0#n
  · refine ⟨Aff.scale b.bias a, ?_⟩
    intro x
    rw [Aff.eval_scale]
    simp [Aff.eval, hb, dot_zero, Bool.and_comm]
  have heq : a.coeff = b.coeff := by
    by_cases hd : a.coeff = b.coeff
    · exact hd
    · exact (h ⟨ha, hb, hd⟩).elim
  refine ⟨Aff.scale (a.bias == b.bias) a, ?_⟩
  intro x
  rw [Aff.eval_scale]
  simp only [Aff.eval, ← heq]
  have calcbit (p c d : Bool) : ((p ^^ c) && (p ^^ d)) = ((c == d) && (p ^^ c)) := by
    decide +revert
  exact calcbit _ _ _

inductive Select where
  | left | right | sum

def Select.chosen (s : Select) (a b : Aff n) : Aff n :=
  match s with
  | .left => a
  | .right => b
  | .sum => a.add b

def Select.zeroBit (s : Select) (a b : Aff n) : Bool :=
  match s with
  | .left => a.bias
  | .right => b.bias
  | .sum => !(a.bias ^^ b.bias)

theorem choose (a b : Aff n) (c : BitVec n) (hc : InPair c a.coeff b.coeff) (hn : c ≠ 0#n) :
    ∃ s : Select, (s.chosen a b).coeff = c := by
  rcases hc with e | e | e | e
  · exact (hn e).elim
  · exact ⟨.left, e.symm⟩
  · exact ⟨.right, e.symm⟩
  · exact ⟨.sum, e.symm⟩

theorem selected_zero (s : Select) (a b : Aff n) (x : BitVec n)
    (h : dot (s.chosen a b).coeff x = s.zeroBit a b) : (a.eval x && b.eval x) = false := by
  cases s with
  | left => simp [Select.chosen, Select.zeroBit, Aff.eval, h] at *
  | right => simp [Select.chosen, Select.zeroBit, Aff.eval, h] at *
  | sum =>
    simp only [Select.chosen, Select.zeroBit, Aff.add, dot_add] at h
    simp only [Aff.eval]
    have f (p q c d : Bool) :
        (p ^^ q) = !(c ^^ d) → ((p ^^ c) && (q ^^ d)) = false := by decide +revert
    exact f _ _ _ _ h

theorem selected_affine (s : Select) (a b : Aff n) (k : Bool) :
    ∃ r : Aff n, ∀ x, dot (s.chosen a b).coeff x = k → (a.eval x && b.eval x) = r.eval x := by
  cases s with
  | left =>
    refine ⟨Aff.scale (k ^^ a.bias) b, ?_⟩
    intro x hx
    rw [Aff.eval_scale]
    simp only [Select.chosen] at hx
    simp only [Aff.eval, hx]
  | right =>
    refine ⟨Aff.scale (k ^^ b.bias) a, ?_⟩
    intro x hx
    rw [Aff.eval_scale]
    simp only [Select.chosen] at hx
    simp only [Aff.eval, hx]
    exact Bool.and_comm _ _
  | sum =>
    refine ⟨Aff.scale (!(k ^^ (a.bias ^^ b.bias))) a, ?_⟩
    intro x hx
    simp only [Select.chosen, Aff.add, dot_add] at hx
    rw [Aff.eval_scale]
    simp only [Aff.eval]
    have f (p q c d k : Bool) :
        (p ^^ q) = k → ((p ^^ c) && (q ^^ d)) = (!(k ^^ (c ^^ d)) && (p ^^ c)) := by
      decide +revert
    exact f _ _ _ _ _ hx

abbrev Equation (n : Nat) := BitVec n × Bool

def On (cs : List (Equation n)) (x : BitVec n) : Prop :=
  ∀ c ∈ cs, dot c.1 x = c.2

def Independent (cs : List (Equation n)) : Prop :=
  match cs with
  | [] => True
  | [c] => c.1 ≠ 0#n
  | [a,b] => PairIndependent a.1 b.1
  | _ => False

theorem on_append_left {cs ds : List (Equation n)} {x : BitVec n} (h : On (cs ++ ds) x) :
    On cs x := fun c hc => h c (List.mem_append_left _ hc)

theorem on_append_right {cs ds : List (Equation n)} {x : BitVec n} (h : On (cs ++ ds) x) :
    On ds x := fun c hc => h c (List.mem_append_right _ hc)

theorem affine_product_one_cut (a b : Aff n) (pre : List (Equation n))
    (hpre : Independent pre) (hlen : pre.length ≤ 1) :
    ∃ post : List (Equation n), ∃ r : Aff n,
      post.length ≤ 1 ∧ Independent (pre ++ post) ∧
      ∀ x, On (pre ++ post) x → (a.eval x && b.eval x) = r.eval x := by
  by_cases ha : a.coeff = 0#n
  · refine ⟨[], Aff.scale a.bias b, by simp, by simpa using hpre, ?_⟩
    intro x _
    rw [Aff.eval_scale]
    simp [Aff.eval, ha, dot_zero]
  rcases pre with _ | ⟨c, cs⟩
  · refine ⟨[(a.coeff,a.bias)], Aff.zero n, by simp, ha, ?_⟩
    intro x h
    exact (selected_zero .left a b x (h (a.coeff,a.bias) (by simp))).trans (Aff.eval_zero x).symm
  · rcases cs with _ | ⟨d,ds⟩
    · by_cases heq : c.1 = a.coeff
      · refine ⟨[], Aff.scale (c.2 ^^ a.bias) b, by simp, by simpa using hpre, ?_⟩
        intro x h
        have hh : dot a.coeff x = c.2 := by rw [← heq]; exact h c (by simp)
        rw [Aff.eval_scale]
        simp [Aff.eval, hh]
      · have hh : c.1 ≠ 0#n := hpre
        refine ⟨[(a.coeff,a.bias)], Aff.zero n, by simp, ⟨hh,ha,heq⟩, ?_⟩
        intro x h
        exact (selected_zero .left a b x (h (a.coeff,a.bias) (by simp))).trans (Aff.eval_zero x).symm
    · simp at hlen

structure Prefix (n : Nat) where
  a : Aff n
  b : Aff n
  c : Aff n
  d : Aff n
  e : Aff n
  f : Aff n
  c1 : Bool
  d1 : Bool
  e1 : Bool
  e2 : Bool
  f1 : Bool
  f2 : Bool

def Prefix.g1 (P : Prefix n) (x : BitVec n) := P.a.eval x && P.b.eval x

def Prefix.g2 (P : Prefix n) (x : BitVec n) :=
  (P.c.eval x ^^ (P.c1 && P.g1 x)) && (P.d.eval x ^^ (P.d1 && P.g1 x))

def Prefix.g3 (P : Prefix n) (x : BitVec n) :=
  ((P.e.eval x ^^ (P.e1 && P.g1 x)) ^^ (P.e2 && P.g2 x)) &&
  ((P.f.eval x ^^ (P.f1 && P.g1 x)) ^^ (P.f2 && P.g2 x))

/-- This includes every dependence among the six raw linear parts. A within-pair
relation is one of the first three cases. A cross-pair relation yields the
three selected pair-words in the last case. -/
def Prefix.Dependent (P : Prefix n) : Prop :=
  ¬ PairIndependent P.a.coeff P.b.coeff ∨
  ¬ PairIndependent P.c.coeff P.d.coeff ∨
  ¬ PairIndependent P.e.coeff P.f.coeff ∨
  ∃ A B C : BitVec n, InPair A P.a.coeff P.b.coeff ∧ InPair B P.c.coeff P.d.coeff ∧
    InPair C P.e.coeff P.f.coeff ∧ A ^^^ B = C ∧ (A ≠ 0#n ∨ B ≠ 0#n ∨ C ≠ 0#n)

def Prefix.Erased (P : Prefix n) (cs : List (Equation n))
    (a1 a2 a3 : Aff n) : Prop :=
  cs.length ≤ 2 ∧ Independent cs ∧
  ∀ x, On cs x → P.g1 x = a1.eval x ∧ P.g2 x = a2.eval x ∧ P.g3 x = a3.eval x

private theorem finish_with_one_more (P : Prefix n) (pre : List (Equation n)) (hpre : Independent pre)
    (hne : pre.length ≤ 1) (a1 a2 : Aff n)
    (previous : ∀ x, On pre x → P.g1 x = a1.eval x ∧ P.g2 x = a2.eval x) :
    ∃ cs u v w, P.Erased cs u v w := by
  let a := (P.e.add (Aff.scale P.e1 a1)).add (Aff.scale P.e2 a2)
  let b := (P.f.add (Aff.scale P.f1 a1)).add (Aff.scale P.f2 a2)
  obtain ⟨post, r, hp_len, hp, h⟩ := affine_product_one_cut a b pre hpre hne
  refine ⟨pre ++ post,a1,a2,r,by simp; omega,hp,?_⟩
  intro x hx
  obtain ⟨ha,hb⟩ := previous x (on_append_left hx)
  refine ⟨ha,hb,?_⟩
  simpa only [a,b,Aff.eval_add,Aff.eval_scale,Prefix.g3,ha,hb] using h x hx

private theorem kill_first_two (P : Prefix n) (s t : Select)
    (x : BitVec n)
    (hs : dot (s.chosen P.a P.b).coeff x = s.zeroBit P.a P.b)
    (ht : dot (t.chosen P.c P.d).coeff x = t.zeroBit P.c P.d) :
    P.g1 x = false ∧ P.g2 x = false := by
  have h1 : P.g1 x = false := selected_zero s _ _ x hs
  have h2 : P.g2 x = false := by
    simpa [Prefix.g2,h1] using selected_zero t _ _ x ht
  exact ⟨h1,h2⟩

private theorem erase_two_then (P : Prefix n) (s t : Select) (u : Aff n)
    (hd : PairIndependent (s.chosen P.a P.b).coeff (t.chosen P.c P.d).coeff)
    (hf : ∀ x, dot (s.chosen P.a P.b).coeff x = s.zeroBit P.a P.b →
        dot (t.chosen P.c P.d).coeff x = t.zeroBit P.c P.d →
        (P.e.eval x && P.f.eval x) = u.eval x) :
    ∃ cs v w z, P.Erased cs v w z := by
  let a := ((s.chosen P.a P.b).coeff, s.zeroBit P.a P.b)
  let b := ((t.chosen P.c P.d).coeff, t.zeroBit P.c P.d)
  refine ⟨[a,b], Aff.zero n, Aff.zero n, u, by simp, hd, ?_⟩
  intro x hx
  have hs := hx a (by simp)
  have ht := hx b (by simp)
  obtain ⟨h1,h2⟩ := kill_first_two P s t x hs ht
  exact ⟨h1.trans (Aff.eval_zero x).symm, h2.trans (Aff.eval_zero x).symm,
    by simpa [Prefix.g3,h1,h2] using hf x hs ht⟩


private theorem first_dependent (P : Prefix n) (h : ¬ PairIndependent P.a.coeff P.b.coeff) :
    ∃ cs u v w, P.Erased cs u v w := by
  obtain ⟨u, h1⟩ := dependent_product P.a P.b h
  let L := P.c.add (Aff.scale P.c1 u)
  let R := P.d.add (Aff.scale P.d1 u)
  obtain ⟨cs,v,hlen,hind,h2⟩ := affine_product_one_cut L R [] trivial (by simp)
  apply finish_with_one_more P cs hind hlen u v
  intro x hx
  have eq1 : P.g1 x = u.eval x := h1 x
  refine ⟨eq1,?_⟩
  simpa only [Prefix.g2,eq1,L,R,Aff.eval_add,Aff.eval_scale] using h2 x hx

private theorem second_dependent (P : Prefix n) (hn : P.a.coeff ≠ 0#n)
    (h : ¬ PairIndependent P.c.coeff P.d.coeff) :
    ∃ cs u v w, P.Erased cs u v w := by
  obtain ⟨v,h2⟩ := dependent_product P.c P.d h
  apply finish_with_one_more P [(P.a.coeff,P.a.bias)] hn (by simp) (Aff.zero n) v
  intro x hx
  have eq1 : P.g1 x = false := selected_zero .left _ _ x (hx (P.a.coeff,P.a.bias) (by simp))
  exact ⟨eq1.trans (Aff.eval_zero x).symm, by simpa [Prefix.g2,eq1] using h2 x⟩

private theorem shared_direction (P : Prefix n) (a : BitVec n)
    (ha : a ≠ 0#n) (h1 : InPair a P.a.coeff P.b.coeff) (h2 : InPair a P.c.coeff P.d.coeff) :
    ∃ cs u v w, P.Erased cs u v w := by
  obtain ⟨s,hs⟩ := choose P.a P.b a h1 ha
  obtain ⟨t,ht⟩ := choose P.c P.d a h2 ha
  obtain ⟨v,hv⟩ := selected_affine t P.c P.d (s.zeroBit P.a P.b)
  apply finish_with_one_more P [(a,s.zeroBit P.a P.b)] ha (by simp) (Aff.zero n) v
  intro x hx
  have hcut := hx (a,s.zeroBit P.a P.b) (by simp)
  have eq1 : P.g1 x = false := selected_zero s _ _ x (by rw [hs]; exact hcut)
  exact ⟨eq1.trans (Aff.eval_zero x).symm,
    by simpa [Prefix.g2,eq1] using hv x (by rw [ht]; exact hcut)⟩

private theorem no_shared_different (P : Prefix n)
    (hh : ¬ ∃ s : BitVec n, s ≠ 0#n ∧ InPair s P.a.coeff P.b.coeff ∧ InPair s P.c.coeff P.d.coeff)
    (a b : BitVec n) (ha : a ≠ 0#n) (hb : b ≠ 0#n)
    (hinA : InPair a P.a.coeff P.b.coeff) (hinB : InPair b P.c.coeff P.d.coeff) :
    PairIndependent a b := by
  refine ⟨ha,hb,?_⟩
  intro he
  subst b
  exact hh ⟨a,ha,hinA,hinB⟩

private theorem qualify_direction (a b v : BitVec n) (ha : a ≠ 0#n)
    (hv : InPair v a b) :
    (if v = 0#n then a else v) ≠ 0#n ∧ InPair (if v = 0#n then a else v) a b := by
  by_cases h : v = 0#n
  · rw [ite_eq_left h]
    exact ⟨ha,Or.inr (Or.inl rfl)⟩
  · rw [ite_eq_right h]
    exact ⟨h,hv⟩

private theorem relation_gives_cut (P : Prefix n)
    (ha : P.a.coeff ≠ 0#n) (hc : P.c.coeff ≠ 0#n)
    (hh : ¬ ∃ s : BitVec n, s ≠ 0#n ∧ InPair s P.a.coeff P.b.coeff ∧ InPair s P.c.coeff P.d.coeff)
    (A B C : BitVec n) (hinA : InPair A P.a.coeff P.b.coeff)
    (hinB : InPair B P.c.coeff P.d.coeff) (hinC : InPair C P.e.coeff P.f.coeff)
    (hsum : A ^^^ B = C) (hne : A ≠ 0#n ∨ B ≠ 0#n ∨ C ≠ 0#n) :
    ∃ cs u v w, P.Erased cs u v w := by
  have hnC : C ≠ 0#n := by
    intro h
    have heq : A = B := BitVec.xor_eq_zero_iff.mp (hsum.trans h)
    subst C
    subst B
    by_cases ha' : A = 0#n
    · simp [ha'] at hne
    · exact hh ⟨A,ha',hinA,hinB⟩
  let A' := if A = 0#n then P.a.coeff else A
  let B' := if B = 0#n then P.c.coeff else B
  obtain ⟨hnA',hinA'⟩ := qualify_direction _ _ A ha hinA
  obtain ⟨hnB',hinB'⟩ := qualify_direction _ _ B hc hinB
  obtain ⟨s,hs⟩ := choose P.a P.b A' hinA' hnA'
  obtain ⟨t,ht⟩ := choose P.c P.d B' hinB' hnB'
  obtain ⟨r,hr⟩ := choose P.e P.f C hinC hnC
  let av := if A = 0#n then false else s.zeroBit P.a P.b
  let bv := if B = 0#n then false else t.zeroBit P.c P.d
  obtain ⟨z,hz⟩ := selected_affine r P.e P.f (av ^^ bv)
  apply erase_two_then P s t z
  · rw [hs,ht]
    exact no_shared_different P hh _ _ hnA' hnB' hinA' hinB'
  · intro x sx tx
    apply hz x
    rw [hr, ← hsum, dot_add]
    have aa : dot A x = av := by
      by_cases h : A = 0#n
      · simp [av,h,dot_zero]
      · simpa [hs,A',av,h] using sx
    have bb : dot B x = bv := by
      by_cases h : B = 0#n
      · simp [bv,h,dot_zero]
      · simpa [ht,B',bv,h] using tx
    rw [aa,bb]

/-- Whenever the six input-linear parts are dependent, there is an affine
slice given by at most two independent equations on which all three early
AND outputs are affine functions of the original inputs. -/
theorem dependent_first_three (P : Prefix n) (h : P.Dependent) :
    ∃ cs u v w, P.Erased cs u v w := by
  classical
  by_cases hA : PairIndependent P.a.coeff P.b.coeff
  · by_cases hB : PairIndependent P.c.coeff P.d.coeff
    · by_cases hs : ∃ s : BitVec n, s ≠ 0#n ∧ InPair s P.a.coeff P.b.coeff ∧ InPair s P.c.coeff P.d.coeff
      · obtain ⟨u,hu,h1,h2⟩ := hs
        exact shared_direction P u hu h1 h2
      · rcases h with h | h | h | h
        · exact (h hA).elim
        · exact (h hB).elim
        · obtain ⟨r,hr⟩ := dependent_product P.e P.f h
          have hi := no_shared_different P hs P.a.coeff P.c.coeff hA.1 hB.1
            (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
          exact erase_two_then P .left .left r hi (fun x _ _ => hr x)
        · obtain ⟨A,B,C,ha,hb,hc,hsum,hne⟩ := h
          exact relation_gives_cut P hA.1 hB.1 hs A B C ha hb hc hsum hne
    · exact second_dependent P hA.1 hB
  · exact first_dependent P hA

/-- The covector selected by two Boolean bits from a factor pair. -/
def pairWord (a b : BitVec n) (e f : Bool) :=
  (if e then a else 0#n) ^^^ (if f then b else 0#n)

theorem pairWord_mem (a b : BitVec n) (e f : Bool) :
    InPair (pairWord a b e f) a b := by
  cases e <;> cases f <;> simp [pairWord, InPair]

theorem pairWord_zero_bits (a b : BitVec n) (e f : Bool) (hi : PairIndependent a b)
    (h : pairWord a b e f = 0#n) : e = false ∧ f = false := by
  rcases hi with ⟨ha,hb,hab⟩
  cases e <;> cases f <;> simp [pairWord,ha,hb,hab] at *

def Prefix.RawDependence (P : Prefix n) : Prop :=
  ∃ a b c d e f : Bool, (a = true ∨ b = true ∨
      c = true ∨ d = true ∨ e = true ∨ f = true) ∧
    (pairWord P.a.coeff P.b.coeff a b ^^^ pairWord P.c.coeff P.d.coeff c d) ^^^
      pairWord P.e.coeff P.f.coeff e f = 0#n

/-- The conventional nonzero Boolean dependence relation suffices. -/
theorem dependent_first_three_of_relation (P : Prefix n) (h : P.RawDependence) :
    ∃ cs u v w, P.Erased cs u v w := by
  apply dependent_first_three
  by_cases hA : PairIndependent P.a.coeff P.b.coeff
  · by_cases hB : PairIndependent P.c.coeff P.d.coeff
    · by_cases hC : PairIndependent P.e.coeff P.f.coeff
      · obtain ⟨a,b,c,d,e,f,hne,hsum⟩ := h
        let A := pairWord P.a.coeff P.b.coeff a b
        let B := pairWord P.c.coeff P.d.coeff c d
        let C := pairWord P.e.coeff P.f.coeff e f
        refine Or.inr (Or.inr (Or.inr ⟨A,B,C,pairWord_mem _ _ _ _, pairWord_mem _ _ _ _,
          pairWord_mem _ _ _ _, BitVec.xor_eq_zero_iff.mp hsum, ?_⟩))
        by_cases ha : A = 0#n
        · by_cases hb : B = 0#n
          · by_cases hc : C = 0#n
            · obtain ⟨e1,e2⟩ := pairWord_zero_bits _ _ _ _ hA ha
              obtain ⟨e3,e4⟩ := pairWord_zero_bits _ _ _ _ hB hb
              obtain ⟨e5,e6⟩ := pairWord_zero_bits _ _ _ _ hC hc
              simp [e1,e2,e3,e4,e5,e6] at hne
            · exact Or.inr (Or.inr hc)
          · exact Or.inr (Or.inl hb)
        · exact Or.inl ha
      · exact Or.inr (Or.inr (Or.inl hC))
    · exact Or.inr (Or.inl hB)
  · exact Or.inl hA


theorem dot_symm (a x : BitVec n) : dot a x = dot x a := by
  unfold dot
  induction List.range n with
  | nil => rfl
  | cons j js ih => simp [dotIndices,ih,Bool.and_comm]

theorem dot_add_right (a x y : BitVec n) : dot a (x ^^^ y) = (dot a x ^^ dot a y) := by
  rw [dot_symm a (x ^^^ y), dot_add, dot_symm x a, dot_symm y a]

theorem dot_zero_right (a : BitVec n) : dot a 0#n = false := by
  rw [dot_symm, dot_zero]

def unit (i : Fin n) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin n => decide (j.val = i.val)))).cast (by simp)

theorem unit_bit (i : Fin n) (j : Nat) (hj : j < n) :
    (unit i).getLsbD j = decide (j = i.val) := by
  simp only [unit,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
  change ((List.ofFn (fun k : Fin n => decide (k.val = i.val)))[j]?).getD false = _
  rw [List.getElem?_ofFn]
  simp [hj]

private theorem dot_with_single_bit (a x : BitVec n) (i : Nat)
    (js : List Nat) (hn : js.Nodup)
    (single : ∀ j ∈ js, x.getLsbD j = decide (j = i)) :
    dotIndices a x js = if i ∈ js then a.getLsbD i else false := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have ⟨nj,hsub⟩ := List.nodup_cons.mp hn
    have hz := single j (by simp)
    have rest := ih hsub (fun k hk => single k (List.mem_cons_of_mem _ hk))
    by_cases heq : j = i
    · subst j
      simp [dotIndices,hz,rest,nj]
    · have hine : i ≠ j := Ne.symm heq
      simp [dotIndices,hz,rest,heq,hine]

theorem dot_unit (a : BitVec n) (i : Fin n) : dot a (unit i) = a.getLsbD i.val := by
  unfold dot
  rw [dot_with_single_bit a (unit i) i.val _ List.nodup_range
    (fun j hj => unit_bit i j (List.mem_range.mp hj))]
  simp [List.mem_range,i.isLt]

theorem nonzero_has_pivot (a : BitVec n) (ha : a ≠ 0#n) :
    ∃ i : Fin n, a.getLsbD i.val = true := by
  apply Classical.byContradiction
  intro hf
  apply ha
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  cases e : a.getLsbD j
  · simp
  · exact (hf ⟨⟨j,hj⟩,e⟩).elim

def BScale (a : Bool) (x : BitVec n) : BitVec n := if a then x else 0#n

theorem dot_BScale (a : BitVec n) (t : Bool) (x : BitVec n) :
    dot a (BScale t x) = (t && dot a x) := by
  cases t <;> simp [BScale,dot_zero_right]

theorem BScale_bit (t : Bool) (x : BitVec n) (i : Nat) :
    (BScale t x).getLsbD i = (t && x.getLsbD i) := by
  cases t <;> simp [BScale]

def pivotDet (a b : BitVec n) (i j : Fin n) :=
  (a.getLsbD i.val && b.getLsbD j.val) ^^ (a.getLsbD j.val && b.getLsbD i.val)

theorem independent_pivots (a b : BitVec n) (h : PairIndependent a b) :
    ∃ i j : Fin n, i ≠ j ∧ pivotDet a b i j = true := by
  obtain ⟨i,hi⟩ := nonzero_has_pivot a h.1
  cases hb : b.getLsbD i.val
  · obtain ⟨j,hj⟩ := nonzero_has_pivot b h.2.1
    have hne : i ≠ j := by
      intro he
      subst j
      rw [hb] at hj
      cases hj
    exact ⟨i,j,hne,by simp only [pivotDet, hi,hb,hj,Bool.true_and,Bool.and_false,Bool.xor_false]⟩
  · have hxor : a ^^^ b ≠ 0#n := fun hh => h.2.2 (BitVec.xor_eq_zero_iff.mp hh)
    obtain ⟨j,hj⟩ := nonzero_has_pivot (a^^^b) hxor
    simp only [BitVec.getLsbD_xor] at hj
    have hne : i ≠ j := by
      intro he
      subst j
      rw [hi,hb] at hj
      cases hj
    have hs (c d : Bool) : (c ^^ d) = true → (d ^^ c) = true := by decide +revert
    exact ⟨i,j,hne,by simpa only [pivotDet,hi,hb,Bool.true_and,Bool.and_true] using hs _ _ hj⟩

def editOne (x : BitVec n) (i : Fin n) (u : Bool) := x ^^^ BScale u (unit i)

def editTwo (x : BitVec n) (i j : Fin n) (u v : Bool) := editOne (editOne x i u) j v

theorem editOne_other_bits (x : BitVec n) (i : Fin n) (u : Bool) (j : Fin n) (h : j ≠ i) :
    (editOne x i u).getLsbD j.val = x.getLsbD j.val := by
  have hval : j.val ≠ i.val := fun e => h (Fin.ext e)
  rw [editOne, BitVec.getLsbD_xor, BScale_bit, unit_bit _ _ j.isLt]
  simp only [hval, decide_false, Bool.and_false, Bool.xor_false]

theorem editTwo_other_bits (x : BitVec n) (i j : Fin n) (u v : Bool) (k : Fin n)
    (hi : k ≠ i) (hj : k ≠ j) :
    (editTwo x i j u v).getLsbD k.val = x.getLsbD k.val := by
  rw [editTwo, editOne_other_bits _ _ _ _ hj, editOne_other_bits _ _ _ _ hi]

/-- With one independent normal, all input bits except the selected pivot
may be fixed arbitrarily. There is exactly one valid pivot edit. -/
theorem one_equation_one_free_edit (a : BitVec n) (ha : a ≠ 0#n) :
    ∃ i : Fin n, ∀ (x : BitVec n) (c : Bool), ∃ u : Bool,
      dot a (editOne x i u) = c ∧
      ∀ u', dot a (editOne x i u') = c → u' = u := by
  obtain ⟨i, hi⟩ := nonzero_has_pivot a ha
  refine ⟨i,?_⟩
  intro x c
  have solve (p c : Bool) : ∃ u : Bool, (p ^^ u) = c ∧ ∀ u', (p ^^ u') = c → u' = u := by
    decide +revert
  simpa only [editOne,dot_add_right,dot_BScale,dot_unit,hi,Bool.and_true] using solve (dot a x) c

/-- Two independent normals allow arbitrary settings outside two distinct
pivots. There is exactly one editing pair satisfying the two cut equations. -/
theorem two_equations_two_free_edits (a b : BitVec n) (h : PairIndependent a b) :
    ∃ i j : Fin n, i ≠ j ∧ ∀ (x : BitVec n) (c d : Bool), ∃ u v : Bool,
      (dot a (editTwo x i j u v) = c ∧ dot b (editTwo x i j u v) = d) ∧
      ∀ u' v', (dot a (editTwo x i j u' v') = c ∧ dot b (editTwo x i j u' v') = d) →
        (u' = u ∧ v' = v) := by
  obtain ⟨i,j,hij,hd⟩ := independent_pivots a b h
  refine ⟨i,j,hij,?_⟩
  intro x c d
  have solve (a0 a1 b0 b1 p q c d : Bool) :
      ((a0 && b1) ^^ (a1 && b0)) = true → ∃ u v : Bool,
      (((p ^^ (u && a0)) ^^ (v && a1)) = c ∧ ((q ^^ (u && b0)) ^^ (v && b1)) = d) ∧
      ∀ u' v', (((p ^^ (u' && a0)) ^^ (v' && a1)) = c ∧ ((q ^^ (u' && b0)) ^^ (v' && b1)) = d) →
        u' = u ∧ v' = v := by decide +revert
  simpa only [editTwo,editOne,dot_add_right,dot_BScale,dot_unit] using
    solve _ _ _ _ (dot a x) (dot b x) c d hd

theorem independent_slice_nonempty (cs : List (Equation n)) (hi : Independent cs) :
    ∃ x, On cs x := by
  rcases cs with _ | ⟨a,cs⟩
  · exact ⟨0#n,by simp [On]⟩
  rcases cs with _ | ⟨b,cs⟩
  · obtain ⟨i,h⟩ := one_equation_one_free_edit a.1 hi
    obtain ⟨u,hs,_⟩ := h 0#n a.2
    exact ⟨editOne 0#n i u,by simpa [On] using hs⟩
  rcases cs with _ | ⟨c,cs⟩
  · obtain ⟨i,j,_,h⟩ := two_equations_two_free_edits a.1 b.1 hi
    obtain ⟨u,v,hs,_⟩ := h 0#n a.2 b.2
    refine ⟨editTwo 0#n i j u v,?_⟩
    intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with hs' | hs'
    · subst c
      exact hs.1
    · subst c
      exact hs.2
  · exact (show False from hi).elim

theorem slice_affine_translate (cs : List (Equation n)) (x₀ x : BitVec n) (h₀ : On cs x₀) :
    On cs (x₀ ^^^ x) ↔ ∀ c ∈ cs, dot c.1 x = false := by
  have cancel (a b : Bool) : (a ^^ b) = a ↔ b = false := by decide +revert
  constructor
  · intro h c hc
    apply (cancel c.2 (dot c.1 x)).mp
    simpa [dot_add_right,h₀ c hc] using h c hc
  · intro h c hc
    have hc' := h₀ c hc
    rw [dot_add_right, hc', h c hc]
    simp

#print axioms dependent_first_three
#print axioms dependent_first_three_of_relation
#print axioms two_equations_two_free_edits
#print axioms independent_slice_nonempty
#print axioms slice_affine_translate

end FirstThree
