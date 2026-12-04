import Input
import Upstream

namespace WeightedCSP.Access

open Finset Groundwork Groundwork.Prog Eight.SecNetworks Wires Input

variable {g : ℕ} {X Y : Type}
structure Naming (N : Network (Fin g) X Y) where
  len : Fin g → ℕ
  cap : Fin g → Fin g → ℕ
  sc : ∀ a, Code (N.S a) (len a)
  lc : ∀ a b, Code (N.Θ a b) (cap a b)

def emit {N : Network (Fin g) X Y} (C : Naming N) : Net g where
  len := C.len
  S a := (C.sc a).D
  W a z := N.W a ((C.sc a).dec z)
  Ψ a b z z' := N.Ψ a b ((C.sc a).dec z) ((C.sc b).dec z')
  c a b := C.cap (min a b) (max a b)
  f a b z t := if t ∈ (C.lc (min a b) (max a b)).D then
    N.f a b ((C.sc a).dec z) ((C.lc (min a b) (max a b)).dec t) else 0

theorem emit_value {N : Network (Fin g) X Y} (C : Naming N) : (emit C).value = N.value :=
  sum_names C.len C.sc
    (fun z => (∏ a, N.W a (z a)) * ∏ p ∈ pairs (Fin g), N.Ψ p.1 p.2 (z p.1) (z p.2))

theorem emit_is {N : Network (Fin g) X Y} (C : Naming N) {P B : ℕ}
    (hp : 1 ≤ P) (hN : N.Sized P B) (hl : ∀ a, C.len a ≤ P)
    (hc : ∀ a b, a ≠ b → C.cap (min a b) (max a b) ≤ N.c a b) :
    (emit C).Is P (B+1) := by
  have strict {x : ℤ} (hx : |x| ≤ 2^B) : |x| < 2^(B+1) :=
    hx.trans_lt (by rw [pow_succ]; have h : (0:ℤ)<2^B := pow_pos (by decide) _; linarith)
  refine ⟨hp,by omega,fun a => (C.sc a).len,hl,fun a b _ z _ z' _ => N.Ψ_comm b a _ _,
    fun a b => by simp only [emit,min_comm a b,max_comm a b],?_,?_,?_,?_,?_⟩
  · intro a b _ z _ z' _
    simp only [emit, Network.Ψ, Network.lab]
    rw [min_comm b a,max_comm b a, ← (C.lc (min a b) (max a b)).sum_words]
    apply sum_congr rfl
    intro t _
    split_ifs <;> simp
  · intro a
    exact (sum_le_sum fun b hb => hc a b (Ne.symm (mem_erase.mp hb).1)).trans (hN.sum_c a)
  · exact fun a z _ => strict (hN.abs_W _ _)
  · exact fun a b hab z _ z' _ => strict (hN.abs_Ψ _ _ _ _ hab)
  · intro a b _ z _ t _
    simp only [emit]
    split
    · exact strict (hN.abs_f _ _ _ _)
    · simp

/-- Masks indexed by the source variable or ordered source pair. All offsets
are determined by the input and the two group numbers. -/
def nodeMask (g G i : ℕ) : Bool := i%g == G
def linkMask (x : Word) (g G H i : ℕ) : Bool :=
  let a := i / vertices x
  let b := i % vertices x
  nodeMask g G a && nodeMask g H b && edge x a b

variable (x : Word) [NeZero (domain x)] (hg : 0 < g)

abbrev merged := (model x).network.merge (bucket (v := vertices x) hg) 0 0
def nodeLen (x : Word) (g G : ℕ) := total (domain x) (vertices x) (nodeMask g G)
def linkLen (x : Word) (g G H : ℕ) := total (domain x) (vertices x * vertices x) (linkMask x g G H)

def states (G : Fin g) : Code ((merged x hg).S G) (nodeLen x g G) :=
  (chunksCode (Equiv.refl (Fin (vertices x))) (nodeMask g G) (domain x)).cast (by
    change tuples _ _ _ = tuples _ _ _
    unfold tuples
    congr 1
    funext a
    have iff : nodeMask g G a = true ↔ bucket hg a = G := by simp [nodeMask,bucket,Fin.ext_iff]
    simp only [Equiv.refl_apply, iff, Instance.network]) rfl

omit [NeZero (domain x)] in
theorem mask_pair (G H : Fin g) (p : Fin (vertices x) × Fin (vertices x)) :
    linkMask x g G H ((finProdFinEquiv p).val) =
      (nodeMask g G p.1 && nodeMask g H p.2 && edge x p.1 p.2) := by
  have hv : 0 < vertices x := Nat.zero_lt_of_lt p.2.isLt
  simp [linkMask, finProdFinEquiv_apply_val, Nat.add_mul_div_left _ _ hv,
    Nat.div_eq_of_lt p.2.isLt, Nat.mod_eq_of_lt p.2.isLt]

theorem lab_set (a b : Fin (vertices x)) : (model x).network.lab a b =
    if edge x a b then univ else {0} := by
  have eq : (model x).adjacent (min a b) (max a b) = edge x a b := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,max_eq_right h]; rfl
    · rw [min_eq_right h,max_eq_left h,(model x).symm b a]; rfl
  change (if (model x).adjacent (min a b) (max a b) then univ else {0}) = _
  simp only [eq]

def labels (G H : Fin g) : Code ((merged x hg).Θ G H) (linkLen x g G H) :=
  (chunksCode finProdFinEquiv (linkMask x g G H) (domain x)).cast (by
    change tuples _ _ _ = tuples _ _ _
    unfold tuples
    congr 1
    funext p
    dsimp only
    simp only [mask_pair x G H p, lab_set]
    simp only [nodeMask, beq_iff_eq, Bool.and_eq_true, bucket, Fin.ext_iff]
    split_ifs <;> simp_all) rfl

def naming : Naming (merged x hg) where
  len G := nodeLen x g G
  cap G H := linkLen x g G H
  sc := states x hg
  lc := labels x hg

def net := emit (naming x hg)
theorem net_value : (net x hg).value = (model x).value :=
  (emit_value _).trans ((model x).value_grouped _)

omit [NeZero (domain x)] in
theorem nodeLen_eq (G : Fin g) : nodeLen x g G =
    (univ.filter fun a : Fin (vertices x) => bucket hg a = G).card * Nat.clog 2 (domain x) := by
  rw [nodeLen, total_eq_sum (Equiv.refl (Fin (vertices x)))]
  simp only [Equiv.refl_apply, digWidth, nodeMask, beq_iff_eq, bucket, Fin.ext_iff]
  rw [← sum_filter]; simp

theorem cap_eq (G H : Fin g) : linkLen x g G H = (merged x hg).c G H := by
  rw [linkLen, total_eq_sum (finProdFinEquiv (m := vertices x) (n := vertices x))]
  change _ = ∑ p : Fin (vertices x) × Fin (vertices x) with
    bucket hg p.1 = G ∧ bucket hg p.2 = H, (if edge x p.1 p.2 then Nat.clog 2 (domain x) else 0)
  rw [sum_filter]
  apply sum_congr rfl
  intro p _
  rw [mask_pair]
  simp only [digWidth, nodeMask, Bool.and_eq_true, beq_iff_eq, bucket, Fin.ext_iff]
  split_ifs <;> simp_all

theorem net_is {d : ℕ} (hn : 2 ≤ domain x) (hd : (model x).DegreeLE d) :
    (net x hg).Is (stateWidth (vertices x) (domain x) d g) (valueWidth (vertices x) (precision x) g) := by
  let hs := (model x).grouped_sized (bucket hg) hd (model_bits x) (bucket_bound hg)
  apply emit_is _ (stateWidth_pos hn) hs
  · intro G
    change nodeLen x g G ≤ _
    rw [nodeLen_eq x hg G]
    have hm := bucket_bound (v:=vertices x) hg G
    unfold stateWidth
    calc _ ≤ slots (vertices x) g * Nat.clog 2 (domain x) := Nat.mul_le_mul_right _ hm
         _ ≤ _ := by rw [Nat.mul_comm (slots _ _)]; exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
  · intro a b _
    change linkLen x g ((min a b : Fin g):ℕ) ((max a b : Fin g):ℕ) ≤ _
    rw [cap_eq x hg (min a b) (max a b)]
    rcases le_total a b with h|h
    · simp [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,hs.c_symm]

end WeightedCSP.Access
