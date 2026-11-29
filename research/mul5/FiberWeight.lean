import UnrestrictedBooleanMul.N4.ReedMuller

namespace UnrestrictedBooleanMul.RankOneFiber

open N4

/-- Removing the one high direction from a product's four Boolean fibers
adds at most two ones at a point in the support of its representative. -/
theorem bits_bound (p q h a b c : F₂) :
    let z := (p + a*h)*(q + b*h) + c*h
    truthBit z + truthBit (z+p) + truthBit (z+q) + truthBit (z+p+q+1)
       ≤ 1 + 2 * truthBit h := by
  decide +revert

/-- For exactly one high factor and a quadratic product, compute the
correction's precise cost pointwise. -/
theorem bits_high_use (p q h : F₂) :
    let z := (p+h)*q
    truthBit z + truthBit (z+p) + truthBit (z+q) + truthBit (z+p+q+1)
       = 1 + 2 * truthBit (h*q) := by
  decide +revert

theorem weight_quad_corrections {X : Type*} [Fintype X]
    (p q h : X → F₂) (a b c : F₂) :
    let z := fun x => (p x + a*h x)*(q x + b*h x) + c*h x
    truthWeight z + truthWeight (fun x => z x + p x) +
      truthWeight (fun x => z x + q x) + truthWeight (fun x => z x + p x + q x + 1) ≤
      Fintype.card X + 2 * truthWeight h := by
  dsimp only
  unfold truthWeight
  simp only [← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  rw [← show (∑ _ : X, (1 : Nat)) = Fintype.card X by simp]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => bits_bound (p x) (q x) (h x) a b c

theorem weight_quad_corrections_high_use {X : Type*} [Fintype X]
    (p q h : X → F₂) :
    let z := fun x => (p x+h x)*q x
    truthWeight z + truthWeight (fun x => z x + p x) +
      truthWeight (fun x => z x + q x) + truthWeight (fun x => z x + p x + q x + 1) =
      Fintype.card X + 2 * truthWeight (fun x => h x * q x) := by
  dsimp only
  unfold truthWeight
  simp only [← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  rw [← show (∑ _ : X, (1 : Nat)) = Fintype.card X by simp]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => bits_high_use (p x) (q x) (h x)

theorem exists_light_correction {X : Type*} [Fintype X]
    (p q h : X → F₂) (a b c : F₂)
    (hLight : 4 * truthWeight h < Fintype.card X) :
    let z := fun x => (p x + a*h x)*(q x + b*h x) + c*h x
    8 * truthWeight z < 3 * Fintype.card X ∨
    8 * truthWeight (fun x => z x + p x) < 3 * Fintype.card X ∨
    8 * truthWeight (fun x => z x + q x) < 3 * Fintype.card X ∨
    8 * truthWeight (fun x => z x + p x + q x + 1) < 3 * Fintype.card X := by
  dsimp only
  have hi := weight_quad_corrections p q h a b c
  dsimp only at hi
  omega

theorem exists_light_correction_high_use {X : Type*} [Fintype X]
    (p q h : X → F₂)
    (hLight : 4 * truthWeight (fun x => h x * q x) < Fintype.card X) :
    let z := fun x => (p x+h x)*q x
    8 * truthWeight z < 3 * Fintype.card X ∨
    8 * truthWeight (fun x => z x + p x) < 3 * Fintype.card X ∨
    8 * truthWeight (fun x => z x + q x) < 3 * Fintype.card X ∨
    8 * truthWeight (fun x => z x + p x + q x + 1) < 3 * Fintype.card X := by
  dsimp only
  have hi := weight_quad_corrections_high_use p q h
  dsimp only at hi
  omega


section Semantic

variable {X : Type*} [Fintype X]

private theorem recover_of_light_corrections
    (Quad Old : Submodule F₂ (X → F₂)) (iOld : Old ≤ Quad)
    (Good : (X → F₂) → Prop)
    (weightGap : ∀ f : X → F₂, f ∈ Quad → 8 * truthWeight f < 3 * Fintype.card X → Good f)
    (p q z : X → F₂) (hp : p ∈ Old) (hq : q ∈ Old) (h1 : 1 ∈ Old) (hz : z ∈ Quad)
    (hlight : 8 * truthWeight z < 3 * Fintype.card X ∨
      8 * truthWeight (z+p) < 3 * Fintype.card X ∨
      8 * truthWeight (z+q) < 3 * Fintype.card X ∨
      8 * truthWeight (z+p+q+1) < 3 * Fintype.card X) :
    ∃ good, Good good ∧ good + z ∈ Old := by
  have cancel (b : X → F₂) : z + b + z = b := by
    ext x
    change z x + b x + z x = b x
    calc
      z x + b x + z x = (z x + z x) + b x := by ac_rfl
      _ = b x := by rw [CharTwo.add_self_eq_zero, zero_add]
  rcases hlight with h | h | h | h
  · exact ⟨z, weightGap z hz h, by
      have hzz : z + z = 0 := by
        ext x
        exact CharTwo.add_self_eq_zero _
      rw [hzz]
      exact Old.zero_mem⟩
  · exact ⟨z+p, weightGap _ (Quad.add_mem hz (iOld hp)) h, by rw [cancel]; exact hp⟩
  · exact ⟨z+q, weightGap _ (Quad.add_mem hz (iOld hq)) h, by rw [cancel]; exact hq⟩
  · refine ⟨z+p+q+1, weightGap _ (Quad.add_mem (Quad.add_mem (Quad.add_mem hz (iOld hp)) (iOld hq)) (iOld h1)) h, ?_⟩
    rw [show z + p + q + 1 = z + (p + q + 1) by ac_rfl, cancel]
    exact Old.add_mem (Old.add_mem hp hq) h1

/-- Recover a new quadratic direction by one good function when a high
representative weighs strictly less than one quarter of the domain. Old
may be any prior quadratic wire space containing the affine functions. -/
theorem recover_with_light_high
    (Quad Old : Submodule F₂ (X → F₂)) (iOld : Old ≤ Quad)
    (Good : (X → F₂) → Prop)
    (weightGap : ∀ f : X → F₂, f ∈ Quad → 8 * truthWeight f < 3 * Fintype.card X → Good f)
    (p q h : X → F₂) (a b c : F₂) (hp : p ∈ Old) (hq : q ∈ Old) (h1 : 1 ∈ Old)
    (hLight : 4 * truthWeight h < Fintype.card X)
    (hQuad : (fun x => (p x + a*h x)*(q x + b*h x) + c*h x) ∈ Quad) :
    ∃ good, Good good ∧
      good + (fun x => (p x + a*h x)*(q x + b*h x) + c*h x) ∈ Old := by
  exact recover_of_light_corrections Quad Old iOld Good weightGap p q _ hp hq h1 hQuad
    (exists_light_correction p q h a b c hLight)

private theorem weight_mul_lt_of_zero_at_one
    (h q : X → F₂) (x₀ : X) (hh : h x₀ = 1) (hq : q x₀ = 0) :
    truthWeight (fun x => h x * q x) < truthWeight h := by
  unfold truthWeight
  apply Finset.sum_lt_sum
  · intro i _
    have hb (a b : F₂) : truthBit (a*b) ≤ truthBit a := by decide +revert
    exact hb (h i) (q i)
  · exact ⟨x₀, Finset.mem_univ _, by simp [hh, hq, truthBit_zero, truthBit_one]⟩

/-- In the balanced birth case, one of the four high representatives
meets the zero set of the low factor. This supplies the strict bound for a
normalized high-use gate, even though every representative may weigh 1/4. -/
theorem recover_high_use_from_balanced_partition
    (Quad Old : Submodule F₂ (X → F₂)) (iOld : Old ≤ Quad)
    (Good : (X → F₂) → Prop)
    (weightGap : ∀ f : X → F₂, f ∈ Quad → 8 * truthWeight f < 3 * Fintype.card X → Good f)
    (p q h : X → F₂) (H : Fin 4 → X → F₂)
    (hp : p ∈ Old) (hq : q ∈ Old) (h1 : 1 ∈ Old)
    (hShift : ∀ i, h + H i ∈ Old)
    (hCover : ∀ x, ∃ i, H i x = 1)
    (hBalanced : ∀ i, 4 * truthWeight (H i) = Fintype.card X)
    (hNonUnit : ∃ x, q x = 0)
    (hQuad : (fun x => (p x + h x)*q x) ∈ Quad) :
    ∃ good, Good good ∧ good + (fun x => (p x + h x)*q x) ∈ Old := by
  obtain ⟨x, hx⟩ := hNonUnit
  obtain ⟨i, hi⟩ := hCover x
  have hlt := weight_mul_lt_of_zero_at_one (H i) q x hi hx
  have hb := hBalanced i
  have hstrict : 4 * truthWeight (fun x => H i x * q x) < Fintype.card X := by
    omega
  let p' := p + (h + H i)
  have hp' : p' ∈ Old := Old.add_mem hp (hShift i)
  have heq : (fun x => (p' x + H i x)*q x) = fun x => (p x + h x)*q x := by
    funext x
    change (p x + (h x + H i x) + H i x) * q x = (p x + h x) * q x
    rw [← add_assoc (p x) (h x) (H i x), add_assoc (p x + h x) (H i x) (H i x), CharTwo.add_self_eq_zero, add_zero]
  rw [← heq] at hQuad ⊢
  exact recover_of_light_corrections Quad Old iOld Good weightGap p' q _ hp' hq h1 hQuad
    (exists_light_correction_high_use p' q (H i) hstrict)

end Semantic

end UnrestrictedBooleanMul.RankOneFiber

#print axioms UnrestrictedBooleanMul.RankOneFiber.exists_light_correction
#print axioms UnrestrictedBooleanMul.RankOneFiber.exists_light_correction_high_use

#print axioms UnrestrictedBooleanMul.RankOneFiber.recover_with_light_high
#print axioms UnrestrictedBooleanMul.RankOneFiber.recover_high_use_from_balanced_partition
