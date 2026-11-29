import FivePower

/-! The seven affine products in the transfer-gap coefficient table and their
independent concatenation in exactly the shadow model used by FivePowerLower. -/
namespace FiveBlock
open BooleanShadows Submodule

private def coord (i : Fin 6) : B →ₗ[F] F := LinearMap.proj i

/-- The pairs of coefficient masks are (1,2), (4,8), (9,6), (1,44),
(8,16), (2,44), and (4,16), in chronological order. -/
private def flatRow (i : Fin 7) : (B →ₗ[F] F) × (B →ₗ[F] F) :=
  match i.val with
  | 0 => (coord 0, coord 1)
  | 1 => (coord 2, coord 3)
  | 2 => (coord 0 + coord 3, coord 1 + coord 2)
  | 3 => (coord 0, coord 2 + coord 3 + coord 5)
  | 4 => (coord 3, coord 4)
  | 5 => (coord 1, coord 2 + coord 3 + coord 5)
  | _ => (coord 2, coord 4)

private def flatValue (i : Fin 7) (x : B) : F := (flatRow i).1 x * (flatRow i).2 x
private def flatShadow (i : Fin 7) : Shadow B := (affines B).mkQ (flatValue i)

private theorem flat_product (i : Fin 7) : IsProduct B (flatShadow i) :=
  ⟨(flatRow i).1, ⟨(flatRow i).1, 0, fun _ => (add_zero _).symm⟩,
   (flatRow i).2, ⟨(flatRow i).2, 0, fun _ => (add_zero _).symm⟩, rfl⟩

private def combine {Y : Type*} [Add Y] (g : Fin 7 → Y) (i : Fin 5) : Y :=
  match i.val with
  | 0 => g 0
  | 1 => g 1
  | 2 => g 2
  | 3 => g 0 + g 1 + g 3 + g 4
  | _ => g 0 + g 1 + g 5 + g 6

private theorem flat_readout (i : Fin 5) : H i = combine flatValue i := by
  funext x
  fin_cases i <;> simp [H, combine, flatValue, flatRow, coord, LinearMap.proj_apply] <;> ring

private theorem output_readout (i : Fin 5) : output i = combine flatShadow i := by
  unfold output
  rw [flat_readout]
  fin_cases i <;> simp [combine, flatShadow]

theorem achieves_seven : Achieves B S 7 := by
  refine ⟨flatShadow, flat_product, span_le.mpr ?_⟩
  rintro _ ⟨i,rfl⟩
  rw [output_readout]
  have hits (j : Fin 7) : flatShadow j ∈ span F (Set.range flatShadow) :=
    subset_span ⟨j,rfl⟩
  fin_cases i <;> simp only [combine, Fin.isValue]
  all_goals repeat first | exact hits _ | apply Submodule.add_mem

private theorem append_block {A : Type} [AddCommGroup A] [Module F A]
    {T : Submodule F (Shadow A)} {r t : ℕ}
    (old : Achieves A T r) (next : Achieves B S t) :
    Achieves (A × B) (addBlock A T) (r+t) := by
  rcases old with ⟨g, hg, covers⟩
  rcases next with ⟨h, hh, coversNew⟩
  let bank := Fin.append (liftOld A ∘ g) (liftNew A ∘ h)
  refine ⟨bank, ?_, sup_le ?_ ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [bank] using restrict_product (A × B) A (LinearMap.fst F A B) 0 (hg j)
    · simpa [bank] using restrict_product (A × B) B (LinearMap.snd F A B) 0 (hh j)
  · apply map_le_iff_le_comap.mpr
    refine covers.trans (span_le.mpr ?_)
    rintro _ ⟨j,rfl⟩
    exact subset_span ⟨Fin.castAdd t j, Fin.append_left _ _ _⟩
  · apply map_le_iff_le_comap.mpr
    refine coversNew.trans (span_le.mpr ?_)
    rintro _ ⟨j,rfl⟩
    exact subset_span ⟨Fin.natAdd r j, Fin.append_right _ _ _⟩

/-- Seven disjoint affine-input ANDs per block realize all five outputs on every block. -/
theorem power_achieves_seven (k : ℕ) :
    Achieves (power k).Inputs (power k).target (k*7) := by
  induction k with
  | zero =>
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, bot_le⟩
  | succ k ih =>
    rw [Nat.succ_mul]
    exact append_block ih achieves_seven

#print axioms power_achieves_seven
end FiveBlock
