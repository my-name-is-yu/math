import Core.MonotoneSquare
namespace MonotoneSquare
open Equiv Finset AvoidanceClasses
open Classical
noncomputable section
variable {R : Type*} [CommRing R] {n r c : ℕ} (hr : r ≤ n) (hc : c ≤ n)

def fixed (n r c : ℕ) : Finset (PermN n) :=
  univ.filter fun p => Fits (fun i => (p i).val) r c

def twoBasis : Family := fun _ => univ.filter fun p =>
  ¬ClassCellAudit.Occurs pat4 (fun i => (p i).val) ∧ ¬ClassCellAudit.Occurs pat6 (fun i => (p i).val)

/-- The statement uses the same ordinary (ungridded) permutation families as perC and detC. -/
theorem sandwich_mem (C : Finset (PermN (n+8)))
    (lo : family (n+8) ⊆ C) (hi : C ⊆ twoBasis (n+8)) (p : PermN n) :
    padded hr hc p ∈ C ↔ p ∈ fixed n r c := by
  constructor
  · intro h; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    exact (padded_avoids_iff hr hc p).mp ((mem_filter.mp (hi h)).2)
  · intro h; apply lo; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    exact (pinned_square_iff hr hc p).mpr ((mem_filter.mp h).2)

def block (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n ⊕ Fin 8) (Fin n ⊕ Fin 8) R
  | .inl i, .inl j => A i j
  | .inr i, .inr j => if mark i=j then 1 else 0
  | _, _ => 0

def board (A : Matrix (Fin n) (Fin n) R) :=
  (block A).submatrix (place hr).symm (place hc).symm

theorem weight_padded (A : Matrix (Fin n) (Fin n) R) (p : PermN n) :
    weight (board hr hc A) (padded hr hc p) = weight A p := by
  unfold weight; rw [← (place hr).prod_comp (fun i => board hr hc A i (padded hr hc p i))]
  simp [padded_on, board, Matrix.submatrix_apply, Fintype.prod_sum_type,block]

theorem padded_inj : Function.Injective (padded hr hc) := by
  intro a b h; apply Equiv.ext; intro i
  have v := congrFun (congrArg DFunLike.coe h) (place hr (.inl i))
  simp only [padded_on] at v
  exact Sum.inl.inj ((place hc).injective v)

theorem supported_image (A : Matrix (Fin n) (Fin n) R) (q : PermN (n+8))
    (nz : ∀ i, board hr hc A i (q i) ≠ 0) : ∃ p, padded hr hc p=q := by
  let f := (place hr).trans (q.trans (place hc).symm)
  have supp (a) : block A a (f a) ≠ 0 := by
    simpa [board,f] using nz (place hr a)
  have old (i : Fin n) : ∃ j, f (.inl i) = .inl j := by
    cases h : f (.inl i) with
    | inl j => exact ⟨j,rfl⟩
    | inr j => simpa [h,block] using supp (.inl i)
  choose v hv using old
  have inj : Function.Injective v := by
    intro i j h
    exact Sum.inl.inj (f.injective ((hv i).trans ((congrArg Sum.inl h).trans (hv j).symm)))
  let p := Equiv.ofBijective v (Finite.injective_iff_bijective.mp inj)
  refine ⟨p,?_⟩
  apply Equiv.ext; intro x; obtain ⟨a,rfl⟩ := (place hr).surjective x
  rw [padded_on]; apply (place hc).symm.injective
  simp only [symm_apply_apply]; change Equiv.sumCongr p mark a = f a
  cases a with
  | inl i => exact (hv i).symm
  | inr i =>
    have lim := supp (.inr i)
    cases h : f (.inr i) with
    | inl j => simp [h,block] at lim
    | inr j =>
      have eq : mark i=j := by by_contra he; simp [h,block,he] at lim
      exact congrArg Sum.inr eq

/-- A computable global sign, independent of the selected original permutation. -/
def padSign : ℤˣ := (padded hr hc (1 : PermN n)).sign

theorem sign_padded (p : PermN n) :
    (padded hr hc p).sign = padSign hr hc * p.sign := by
  simp [padSign,padded,mul_assoc,mul_comm]

def padEmbedding : PermN n ↪ PermN (n+8) := ⟨_,padded_inj hr hc⟩

private theorem sum_transport (C : Finset (PermN (n+8))) (lo : family (n+8) ⊆ C)
    (hi : C ⊆ twoBasis (n+8)) (A : Matrix (Fin n) (Fin n) R) (v : PermN (n+8) → R)
    (nz : ∀ q, v q ≠ 0 → ∀ i, board hr hc A i (q i) ≠ 0) :
    ∑ q ∈ C, v q = ∑ p ∈ fixed n r c, v (padded hr hc p) := by
  let e := padEmbedding hr hc
  have sub : (fixed n r c).map e ⊆ C := by
    intro q h; obtain ⟨p,hp,rfl⟩ := mem_map.mp h
    exact (sandwich_mem hr hc C lo hi p).mpr hp
  rw [←sum_subset sub]
  · exact sum_map ..
  · intro q hq no
    by_contra ne
    obtain ⟨p,rfl⟩ := supported_image hr hc A q (nz q ne)
    exact no (mem_map.mpr ⟨p,(sandwich_mem hr hc C lo hi p).mp hq,rfl⟩)

theorem per_sandwich (C : Finset (PermN (n+8))) (lo : family (n+8) ⊆ C)
    (hi : C ⊆ twoBasis (n+8)) (A : Matrix (Fin n) (Fin n) R) :
    perC C (board hr hc A) = perC (fixed n r c) A := by
  unfold perC
  rw [sum_transport hr hc C lo hi A _ (by
    intro q nz i h; exact nz (Finset.prod_eq_zero (mem_univ i) h))]
  simp [weight_padded]

theorem det_sandwich (C : Finset (PermN (n+8))) (lo : family (n+8) ⊆ C)
    (hi : C ⊆ twoBasis (n+8)) (A : Matrix (Fin n) (Fin n) R) :
    detC C (board hr hc A) = ((padSign hr hc : ℤ) : R) * detC (fixed n r c) A := by
  unfold detC
  rw [sum_transport hr hc C lo hi A _ (by
    intro q nz i h; exact nz (by simp [PosetDet.term,Finset.prod_eq_zero (f:=fun j => board hr hc A j (q j)) (mem_univ i) h]))]
  rw [mul_sum]; apply sum_congr rfl; intro p _
  change ((((padded hr hc p).sign : ℤ) : R) * weight _ _) = _ * (((p.sign : ℤ) : R)*weight _ _)
  rw [weight_padded,sign_padded]; push_cast; ring

end
end MonotoneSquare
