import Core.LocalSignMatchings
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Order.Preorder.Finite

set_option backward.isDefEq.respectTransparency false
namespace PosetDet
open Equiv Finset
noncomputable section
open Classical
variable {ι β R : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder β] [CommRing R]

def Fits (P : ι → ι → Prop) (v : ι → β) := ∀ i j, P i j → v i < v j

def term (A : Matrix ι ι R) (σ : Perm ι) : R :=
  ((σ.sign : ℤ) : R) * ∏ i, A i (σ i)

def det (P : ι → ι → Prop) (v : ι → β) (A : Matrix ι ι R) : R :=
  ∑ σ : Perm ι, if Fits P (v ∘ σ) then term A σ else 0

theorem antichain (v : ι → β) (A : Matrix ι ι R) :
    det (fun _ _ => False) v A = A.det := by
  classical
  rw [← Matrix.det_transpose A, Matrix.det_apply']
  simp [det, Fits, term, Matrix.transpose_apply]

theorem total {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    det (· < ·) id A = ∏ i, A i i := by
  classical
  have h (σ : Perm (Fin n)) : Fits (· < ·) (id ∘ σ) ↔ σ = 1 := by
    constructor
    · intro hh
      have mono : StrictMono σ := fun _ _ h => hh _ _ h
      exact Equiv.ext (fun i => congrFun mono.eq_id i)
    · rintro rfl; exact fun _ _ h => h
  unfold det
  simp_rw [h]
  simp [term]

theorem branch (P : ι → ι → Prop) (v : ι → β) (hv : Function.Injective v)
    (i j : ι) (hne : i ≠ j) (A : Matrix ι ι R) :
    det P v A =
      det (fun x y => P x y ∨ (x=i ∧ y=j)) v A +
      det (fun x y => P x y ∨ (x=j ∧ y=i)) v A := by
  classical
  have addEdge (x y : ι) (w : ι → β) :
      Fits (fun a b => P a b ∨ (a=x ∧ b=y)) w ↔ Fits P w ∧ w x < w y := by
    constructor
    · intro h; exact ⟨fun a b hab => h _ _ (Or.inl hab), h _ _ (Or.inr ⟨rfl,rfl⟩)⟩
    · rintro ⟨h,hxy⟩ a b (hab|⟨rfl,rfl⟩)
      · exact h _ _ hab
      · exact hxy
  unfold det
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro σ _
  simp only [addEdge, Function.comp_apply]
  rcases lt_or_gt_of_ne ((hv.comp σ.injective).ne hne) with hh|hh
  · change v (σ i) < v (σ j) at hh
    simp [hh, hh.not_gt]
  · change v (σ j) < v (σ i) at hh
    simp [hh, hh.not_gt]

def pairRel {n : ℕ} (es : List (LocalSignMatching.E n)) (i j : Fin n) := (j,i) ∈ es

private theorem selection {n : ℕ} (es : List (LocalSignMatching.E n)) (σ : Perm (Fin n)) :
    LocalSignMatching.selected es σ = if Fits (pairRel es) (id ∘ σ) then 1 else 0 := by
  induction es with
  | nil => simp [LocalSignMatching.selected, Fits, pairRel]
  | cons e es ih =>
    have h : Fits (pairRel (e::es)) (id ∘ σ) ↔ σ e.2 < σ e.1 ∧ Fits (pairRel es) (id ∘ σ) := by
      constructor
      · intro h
        exact ⟨h _ _ (by simp [pairRel]),fun i j hij => h _ _ (List.mem_cons_of_mem _ hij)⟩
      · rintro ⟨h,hs⟩ i j hij
        rcases List.mem_cons.mp hij with he|he
        · obtain rfl : j=e.1 := congrArg Prod.fst he
          obtain rfl : i=e.2 := congrArg Prod.snd he
          exact h
        · exact hs _ _ he
    change LocalSignMatching.ind σ e * LocalSignMatching.selected es σ = _
    rw [ih,h]; unfold LocalSignMatching.ind
    split_ifs <;> simp_all

theorem permanent {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    A.permanent = ∑ es ∈ LocalSignMatching.allMatchings n,
      (-2:R)^es.length * (LocalSignMatching.epsilon univ es : R) * det (pairRel es) id A := by
  classical
  rw [LocalSignMatching.permanent_ring]
  apply sum_congr rfl; intro es _
  congr 1
  unfold det
  apply sum_congr (by ext; simp); intro σ _
  rw [selection]; by_cases h : Fits (pairRel es) (id ∘ σ) <;> simp [term, *]

/-- A sign-reversing involution may be applied after assigning weights when
paired extensions have equal monomials. Fixed extensions keep their weights. -/
theorem weighted_involution (P : ι → ι → Prop) (v : ι → β) (A : Matrix ι ι R)
    (f : Perm ι → Perm ι) (inv : Function.Involutive f)
    (admissible : ∀ s, Fits P (v ∘ f s) ↔ Fits P (v ∘ s))
    (opposite : ∀ s : Perm ι, Fits P (v ∘ s) → f s ≠ s → (f s).sign = -s.sign)
    (weights : ∀ s : Perm ι, Fits P (v ∘ s) → f s ≠ s →
      (∏ i, A i ((f s) i)) = ∏ i, A i (s i)) :
    det P v A = ∑ s ∈ univ.filter (fun s => f s = s),
      if Fits P (v ∘ s) then term A s else 0 := by
  classical
  let w (s : Perm ι) : R := if Fits P (v ∘ s) then term A s else 0
  change (∑ s, w s) = _
  have hz : (∑ s ∈ univ.filter (fun s => ¬f s=s), w s) = 0 := by
    apply sum_involution (fun s _ => f s)
    · intro s hs
      have ne := (mem_filter.mp hs).2
      by_cases fit : Fits P (v ∘ s)
      · simp [w, fit, admissible, term, weights s fit ne, opposite s fit ne]
      · simp [w, fit, admissible]
    · exact fun s hs _ => (mem_filter.mp hs).2
    · intro s hs; apply mem_filter.mpr
      exact ⟨mem_univ _,fun eq => (mem_filter.mp hs).2 (eq.symm.trans (inv s))⟩
    · exact fun s _ => inv s
  rw [← sum_filter_add_sum_filter_not univ (fun s => f s=s) w, hz, add_zero]

section Blocks
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def parallel (P : I → I → Prop) (Q : J → J → Prop) : I ⊕ J → I ⊕ J → Prop
  | .inl i, .inl j => P i j
  | .inr i, .inr j => Q i j
  | _, _ => False

def serial (P : I → I → Prop) (Q : J → J → Prop) : I ⊕ J → I ⊕ J → Prop
  | .inl i, .inl j => P i j
  | .inr i, .inr j => Q i j
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem parallel_fits (P : I → I → Prop) (Q : J → J → Prop) (w : I ⊕ J → β) :
    Fits (parallel P Q) w ↔ Fits P (w ∘ Sum.inl) ∧ Fits Q (w ∘ Sum.inr) := by
  constructor
  · intro h; exact ⟨fun i j hP => h (.inl i) (.inl j) hP, fun i j hQ => h (.inr i) (.inr j) hQ⟩
  · rintro ⟨hP,hQ⟩ (i|i) (j|j) h <;> first | exact hP _ _ h | exact hQ _ _ h | exact False.elim h

def columns (σ : Perm (I ⊕ J)) : Finset (I ⊕ J) := univ.image (fun i : I => σ (.inl i))

private def cos (τ : Perm (I ⊕ J)) (z : Perm I × Perm J) :=
  τ * (Perm.sumCongrHom I J z)

private theorem cos_fiber (τ : Perm (I ⊕ J)) :
    univ.filter (fun σ => columns σ = columns τ) = univ.image (cos τ) := by
  classical
  ext σ
  simp only [mem_filter,mem_image,mem_univ,true_and]
  constructor
  · intro h
    have hm : Set.MapsTo (τ⁻¹ * σ) (Set.range Sum.inl) (Set.range Sum.inl) := by
      rintro _ ⟨i,rfl⟩
      have hh : σ (.inl i) ∈ columns τ := h ▸ mem_image_of_mem _ (mem_univ i)
      obtain ⟨j,_,hj⟩ := mem_image.mp hh
      exact ⟨j,by simp [Perm.mul_apply,← hj]⟩
    obtain ⟨z,hz⟩ := Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hm
    exact ⟨z,by simp [cos,hz]⟩
  · rintro ⟨⟨a,b⟩,rfl⟩
    ext x
    simp only [columns,mem_image,mem_univ,true_and,cos,Perm.sumCongrHom_apply,
      Perm.mul_apply,Perm.sumCongr_apply,Sum.map_inl]
    exact ⟨fun ⟨i,h⟩ => ⟨a i,h⟩, fun ⟨i,h⟩ => ⟨a.symm i,by simpa using h⟩⟩

def blockValue (P : I → I → Prop) (Q : J → J → Prop) (v : I ⊕ J → β)
    (A : Matrix (I ⊕ J) (I ⊕ J) R) (τ : Perm (I ⊕ J)) : R :=
  ((τ.sign : ℤ) : R) *
  (det P (fun i => v (τ (.inl i))) (fun i j => A (.inl i) (τ (.inl j))) *
   det Q (fun i => v (τ (.inr i))) (fun i j => A (.inr i) (τ (.inr j))))

theorem block_fiber (P : I → I → Prop) (Q : J → J → Prop) (v : I ⊕ J → β)
    (A : Matrix (I ⊕ J) (I ⊕ J) R) (τ : Perm (I ⊕ J)) :
    (∑ σ ∈ univ.filter (fun σ => columns σ = columns τ),
      if Fits (parallel P Q) (v ∘ σ) then term A σ else 0) = blockValue P Q v A τ := by
  classical
  have inj : Function.Injective (cos τ) := fun _ _ h => Perm.sumCongrHom_injective (mul_left_cancel h)
  rw [cos_fiber, sum_image inj.injOn]
  unfold blockValue det
  rw [sum_mul_sum, Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl; intro a _
  rw [mul_sum]; apply sum_congr rfl; intro b _
  simp only [parallel_fits,cos,Perm.sumCongrHom_apply]
  have hl : ((v ∘ ⇑(τ * a.sumCongr b)) ∘ Sum.inl) = (fun i => v (τ (.inl i))) ∘ a := rfl
  have hr : ((v ∘ ⇑(τ * a.sumCongr b)) ∘ Sum.inr) = (fun i => v (τ (.inr i))) ∘ b := rfl
  rw [hl,hr]
  split_ifs <;> simp_all [term,Fintype.prod_sum_type,Perm.sign_sumCongr,
    Perm.mul_apply]; ring

/-- One representative per column subset; its internal orders need not be sorted. -/
theorem laplace (P : I → I → Prop) (Q : J → J → Prop) (v : I ⊕ J → β)
    (A : Matrix (I ⊕ J) (I ⊕ J) R) (rep : Finset (I ⊕ J) → Perm (I ⊕ J))
    (hre : ∀ σ : Perm (I ⊕ J), columns (rep (columns σ)) = columns σ) :
    det (parallel P Q) v A = ∑ U ∈ univ.image (fun σ : Perm (I ⊕ J) => columns σ), blockValue P Q v A (rep U) := by
  classical
  unfold det
  symm
  apply sum_image'
  intro σ _
  rw [← block_fiber, hre]

theorem serial_product (P : I → I → Prop) (Q : J → J → Prop) (v : I ⊕ J → β)
    (ordered : ∀ i j, v (.inl i) < v (.inr j)) (A : Matrix (I ⊕ J) (I ⊕ J) R) :
    det (serial P Q) v A =
    det P (v ∘ Sum.inl) (fun i j => A (.inl i) (.inl j)) *
    det Q (v ∘ Sum.inr) (fun i j => A (.inr i) (.inr j)) := by
  classical
  have hf (σ : Perm (I ⊕ J)) : Fits (serial P Q) (v ∘ σ) ↔
      columns σ = columns (1 : Perm (I ⊕ J)) ∧ Fits (parallel P Q) (v ∘ σ) := by
    constructor
    · intro h
      have maps : Set.MapsTo σ (Set.range Sum.inl) (Set.range Sum.inl) := by
        rintro _ ⟨i,rfl⟩
        cases he : σ (.inl i) with
        | inl x => exact ⟨x,rfl⟩
        | inr x =>
          by_contra hn
          have bad : ¬ Set.MapsTo σ (Set.range Sum.inl) (Set.range Sum.inl) :=
            fun hh => by simpa [he] using hh (Set.mem_range_self i)
          have badr := mt (Perm.perm_mapsTo_inl_iff_mapsTo_inr σ).mpr bad
          simp only [Set.MapsTo,Set.mem_range,forall_exists_index,forall_apply_eq_imp_iff] at badr
          push Not at badr
          obtain ⟨j,hj⟩ := badr
          cases hjj : σ (.inr j) with
          | inl y =>
            have hi := h (.inl i) (.inr j) trivial
            simp only [Function.comp_apply,he,hjj] at hi
            exact (ordered y x).not_gt hi
          | inr y => exact hj y hjj.symm
      obtain ⟨z,hz⟩ := Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl maps
      constructor
      · have mem : σ ∈ univ.image (cos (1 : Perm (I ⊕ J))) :=
          mem_image.mpr ⟨z,mem_univ _,by simp [cos,hz]⟩
        rw [←cos_fiber] at mem; exact (mem_filter.mp mem).2
      · apply (parallel_fits ..).mpr
        exact ⟨fun i j hp => h (.inl i) (.inl j) hp,fun i j hq => h (.inr i) (.inr j) hq⟩
    · rintro ⟨hc,h⟩
      have mem : σ ∈ univ.filter (fun τ => columns τ = columns (1 : Perm (I ⊕ J))) :=
        mem_filter.mpr ⟨mem_univ _,hc⟩
      rw [cos_fiber] at mem
      obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp mem
      intro i j hij
      cases i with
      | inl i => cases j with
        | inl j => exact h (.inl i) (.inl j) hij
        | inr j => simpa [cos,Perm.sumCongrHom_apply,Perm.sumCongr_apply] using ordered (a i) (b j)
      | inr i => cases j with
        | inl j => exact False.elim hij
        | inr j => exact h (.inr i) (.inr j) hij
  rw [show det P (v ∘ Sum.inl) _ * det Q (v ∘ Sum.inr) _ = blockValue P Q v A 1 by simp [blockValue,Function.comp_def]]
  rw [←block_fiber,Finset.sum_filter]
  unfold det
  apply sum_congr rfl; intro σ _
  rw [hf]; split_ifs <;> simp_all
end Blocks
end
end PosetDet
