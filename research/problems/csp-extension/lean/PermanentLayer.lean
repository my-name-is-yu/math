import PermanentRing
import PermanentLabels

noncomputable section
namespace PermanentMod
open Finset Equiv Matrix
variable {R : Type*} [CommRing R] {N a : ℕ}

def layer (A : Square N R) (a t : ℕ) : R :=
  ∑ F : Finset (Edge N) with F.card=t ∧ (vertices F).card=a,
    signedSum A (fun σ => F⊆inversions σ)

def comparison (E : Finset (Edge a)) (x y : Fin a→Fin N) : Prop :=
  ∀ p ∈ E, x p.1 < x p.2 ∧ y p.2 < y p.1
instance (E : Finset (Edge a)) (x y : Fin a→Fin N) : Decidable (comparison E x y) :=
  inferInstanceAs (Decidable (∀ p ∈ E, _))

theorem represented_inv (E : Finset (Edge a)) (x : Fin a→Fin N) (σ : Perm (Fin N)) :
    represented E x ⊆ inversions σ ↔ comparison E x (σ ∘ x) := by
  classical
  simp [represented,Finset.image_subset_iff,inversions,comparison]

def multiplicity (F : Finset (Edge N)) (a : ℕ) := Fintype.card {p : Placement N a // represented p.edges p.rows=F}

theorem mult_eq (F : Finset (Edge N)) (a : ℕ) :
    multiplicity F a = if (vertices F).card=a then a.factorial else 0 := by
  unfold multiplicity
  rw [← Fintype.card_congr (fiberEquiv F)]
  split_ifs with h
  · exact labeling_count _ h
  · apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun l => h (by simpa using (Fintype.card_congr l).symm)⟩

theorem labelled_layer (A : Square N R) (a t : ℕ) :
    (a.factorial:R)*layer A a t =
      ∑ p : Placement N a with p.edges.card=t,
        signedSum A (fun σ => comparison p.edges p.rows (σ ∘ p.rows)) := by
  classical
  let w (F : Finset (Edge N)) := if F.card=t then signedSum A (fun σ => F ⊆ inversions σ) else 0
  have card (p : Placement N a) : (represented p.edges p.rows).card=p.edges.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Prod.ext (p.rows.injective (congrArg Prod.fst h))
      (p.rows.injective (congrArg Prod.snd h)))
  calc _ = ∑ F : Finset (Edge N), (multiplicity F a:R)*w F := by
         rw [layer,sum_filter,mul_sum]
         refine sum_congr rfl fun F _ => ?_
         simp only [mult_eq,w]; split_ifs <;> simp_all
       _ = ∑ F : Finset (Edge N), ∑ p : Placement N a with represented p.edges p.rows=F, w F := by
         apply sum_congr rfl; intro F _
         simp [multiplicity,Fintype.card_subtype]
       _ = ∑ p : Placement N a, w (represented p.edges p.rows) := by
         simp_rw [sum_filter]
         rw [sum_comm]
         simp
       _ = _ := by
         rw [sum_filter]
         apply sum_congr rfl; intro p _
         simp only [w,card,represented_inv]

theorem sum_images (A : Square N R) (E : Finset (Edge a)) (x : Fin a↪Fin N) :
    signedSum A (fun σ => comparison E x (σ ∘ x)) =
    ∑ y : Fin a→Fin N with Function.Injective y,
      (if comparison E x y then (1:R) else 0)* signedSum A (fun σ => ∀ i, σ (x i)=y i) := by
  classical
  simp only [signedSum,mul_sum,sum_filter,Finset.ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl; intro σ _
  have h : ∀ y : Fin a→Fin N, (∀ i, σ (x i)=y i) ↔ σ ∘ x = y := fun _ => ⟨funext,congrFun⟩
  simp only [h]
  rw [Finset.sum_eq_single (σ ∘ x)]
  · simp [σ.injective.comp x.injective]
  · intro y _ ne; simp [Ne.symm ne]
  · simp

/-- The signed t-layer split by its number of incident rows.
The cutoff uses 2^k=0, including k=0 in the zero ring. -/
theorem truncated_layers (A : Square N R) (k : ℕ) (h2 : (2:R)^k=0) :
    A.permanent = ∑ t ∈ range k, (-2:R)^t * ∑ a ∈ range (2*t+1), layer A a t := by
  classical
  rw [expansion]
  simp only [layer,sum_filter,mul_sum]
  conv_rhs => enter [2,t]; rw [sum_comm]
  rw [sum_comm (s:=range k) (t:=univ)]
  apply sum_congr rfl; intro F _
  have va := vertex_count F
  by_cases ht : F.card < k
  · rw [Finset.sum_eq_single F.card]
    · rw [Finset.sum_eq_single (vertices F).card]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp [va]
    · intro t _ h; simp [Ne.symm h]
    · simp [ht]
  · have hz : (-2:R)^k=0 := by rw [neg_pow,h2,mul_zero]
    nth_rw 1 [← Nat.sub_add_cancel (Nat.le_of_not_gt ht) (m:=k)]
    rw [pow_add,hz,mul_zero,zero_mul]
    symm; apply sum_eq_zero
    intro t ht'; have hh : F.card≠t := by have := mem_range.mp ht'; omega
    simp [hh]

abbrev Pattern (a : ℕ) := {E : Finset (Edge a) // vertices E=univ}

def placementEquiv : Placement N a ≃ Pattern a × (Fin a ↪ Fin N) where
  toFun p := (⟨p.edges,p.full⟩,p.rows)
  invFun := fun ⟨⟨E,he⟩,x⟩ => ⟨E,he,x⟩
  left_inv _ := rfl
  right_inv _ := rfl

def embeddingEquiv : (Fin a ↪ Fin N) ≃ {x : Fin a→Fin N // Function.Injective x} where
  toFun x := ⟨x,x.injective⟩
  invFun x := ⟨x.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def piece {S : Type*} [CommSemiring S] (B U : Square N S) (E : Finset (Edge a)) (π : Perm (Fin a)) :=
  ∑ x : Fin a→Fin N, ∑ y : Fin a→Fin N,
    (if comparison E x y then (1:S) else 0) * (∏ i, B (x i) (y i)) * ∏ i, U (y i) (x (π i))

theorem minor_pieces (B U : Square N R) (E : Finset (Edge a)) :
    (∑ x : Fin a→Fin N, ∑ y : Fin a→Fin N, (if comparison E x y then (1:R) else 0)*
      (B.det*(∏ i,B (x i) (y i))*(U.submatrix y x).det)) =
    B.det * ∑ π : Perm (Fin a), ((π.sign:ℤ):R)*piece B U E π := by
  classical
  simp only [piece,mul_sum]
  rw [Finset.sum_comm (s:=univ (α:=Perm (Fin a)))]
  apply sum_congr rfl; intro x _
  rw [Finset.sum_comm (s:=univ (α:=Perm (Fin a)))]
  apply sum_congr rfl; intro y _
  rw [← det_transpose (U.submatrix y x),det_apply' (U.submatrix y x)ᵀ]
  simp only [mul_sum,transpose_apply,submatrix_apply]
  apply sum_congr rfl; intro π _; ring

theorem layer_pieces (B U : Square N R) (hBU : B*U=1) (a t : ℕ) :
    (a.factorial:R)*layer B a t = ∑ E : Pattern a with E.val.card=t,
      B.det*∑ π : Perm (Fin a), ((π.sign:ℤ):R)*piece B U E.val π := by
  classical
  rw [labelled_layer]
  simp only [sum_filter]
  rw [← Equiv.sum_comp (placementEquiv (N:=N) (a:=a)).symm, Fintype.sum_prod_type]
  apply sum_congr rfl; intro E _
  by_cases he : E.val.card=t
  · simp only [placementEquiv,Equiv.coe_fn_symm_mk,he,if_true]
    rw [← minor_pieces,← extend_all B U hBU]
    rw [← Equiv.sum_comp (embeddingEquiv (N:=N) (a:=a)).symm]
    rw [Finset.sum_subtype (p:=fun x : Fin a→Fin N => Function.Injective x) (univ.filter Function.Injective) (by simp)]
    apply sum_congr rfl; intro x hx
    exact sum_images B E.val ⟨x.val,x.property⟩
  · simp [placementEquiv,he]

end PermanentMod
