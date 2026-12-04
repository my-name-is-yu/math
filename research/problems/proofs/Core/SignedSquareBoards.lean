import Core.SignedSquarePins
namespace SignedSquare
open Finset Equiv AvoidanceClasses
open MonotoneSquare (place)
noncomputable section
open Classical
variable {R : Type*} [CommRing R] {n r c : ℕ} (hr : r≤n) (hc : c≤n) (m : Fin 16)
def block (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n ⊕ Fin 8) (Fin n ⊕ Fin 8) R
  | .inl i, .inl j => A i j
  | .inr i, .inr j => if mark m i=j then 1 else 0
  | _, _ => 0

def board (A : Matrix (Fin n) (Fin n) R) :=
  (block m A).submatrix (place hr).symm (place hc).symm

theorem weight_pad (A : Matrix (Fin n) (Fin n) R) (p : PermN n) :
    weight (board hr hc m A) (pad hr hc m p) = weight A p := by
  unfold weight; rw [← (place hr).prod_comp (fun i => board hr hc m A i (pad hr hc m p i))]
  simp [pad_on, board, Matrix.submatrix_apply, Fintype.prod_sum_type,block]

theorem pad_inj : Function.Injective (pad hr hc m) := by
  intro a b h; apply Equiv.ext; intro i
  have v := congrFun (congrArg DFunLike.coe h) (place hr (.inl i))
  simp only [pad_on] at v
  exact Sum.inl.inj ((place hc).injective v)

theorem image_of_support (A : Matrix (Fin n) (Fin n) R) (q : PermN (n+8))
    (nz : ∀ i, board hr hc m A i (q i) ≠ 0) : ∃ p, pad hr hc m p=q := by
  let f := (place hr).trans (q.trans (place hc).symm)
  have supp (a) : block m A a (f a) ≠ 0 := by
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
  rw [pad_on]; apply (place hc).symm.injective
  simp only [symm_apply_apply]; change Equiv.sumCongr p (mark m) a = f a
  cases a with
  | inl i => exact (hv i).symm
  | inr i =>
    have lim := supp (.inr i)
    cases h : f (.inr i) with
    | inl j => simp [h,block] at lim
    | inr j =>
      have eq : mark m i=j := by by_contra he; simp [h,block,he] at lim
      exact congrArg Sum.inr eq

def padPhase : ℤˣ := (pad hr hc m (1 : PermN n)).sign

theorem pad_sign (p : PermN n) : (pad hr hc m p).sign=padPhase hr hc m*p.sign := by
  simp [padPhase,pad,mul_assoc,mul_comm]

private theorem transport (A : Matrix (Fin n) (Fin n) R) (v : PermN (n+8) → R)
    (nz : ∀ q,v q≠0 → ∀ i,board hr hc m A i (q i)≠0) :
    ∑ q∈family m _,v q=∑ p∈fixed m r c,v (pad hr hc m p) := by
  let e : PermN n ↪ PermN (n+8) := ⟨_,pad_inj hr hc m⟩
  have sub : (fixed m r c).map e ⊆ family m _ := by
    intro q h; obtain ⟨p,hp,rfl⟩ := mem_map.mp h
    exact (pinned_iff hr hc m p).mpr hp
  rw [←sum_subset sub]
  · exact sum_map ..
  · intro q hq no; by_contra ne
    obtain ⟨p,rfl⟩ := image_of_support hr hc m A q (nz q ne)
    exact no (mem_map.mpr ⟨p,(pinned_iff hr hc m p).mp hq,rfl⟩)

theorem board_per (A : Matrix (Fin n) (Fin n) R) :
    perC (family m _) (board hr hc m A)=perC (fixed m r c) A := by
  unfold perC
  rw [transport hr hc m A _ (by intro q nz i h; exact nz (prod_eq_zero (mem_univ i) h))]
  simp [weight_pad]
theorem board_det (A : Matrix (Fin n) (Fin n) R) :
    detC (family m _) (board hr hc m A)=((padPhase hr hc m : ℤ) : R)*detC (fixed m r c) A := by
  unfold detC
  rw [transport hr hc m A _ (by
    intro q nz i h; exact nz (by simp [PosetDet.term,prod_eq_zero (f:=fun j => board hr hc m A j (q j)) (mem_univ i) h]))]
  rw [mul_sum]; apply sum_congr rfl; intro p _
  change ((((pad hr hc m p).sign : ℤ) : R)*weight _ _) = _ * (((p.sign : ℤ) : R)*weight _ _)
  rw [weight_pad,pad_sign]; push_cast; ring

end
end SignedSquare
