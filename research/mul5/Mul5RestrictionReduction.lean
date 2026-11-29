import AffineRestriction
import Mul5Ledger
import UnrestrictedBooleanMul.N5.Upper

namespace UnrestrictedBooleanMul.LocalMul5

noncomputable section

private theorem eval_rebuild {n : Nat} (f : (Fin n → F₂) → F₂) (x : Fin n → F₂) :
    eval ((evalLinearEquiv n).symm f) x = f x :=
  congrFun ((evalLinearEquiv n).apply_symm_apply f) x

private def pullback {m n : Nat} (sub : (Fin n → F₂) → (Fin m → F₂)) :
    ANF m →ₐ[F₂] ANF n where
  toFun p := (evalLinearEquiv n).symm fun x => eval p (sub x)
  map_one' := by
    apply eval_injective n
    change (evalLinearEquiv n) ((evalLinearEquiv n).symm _) = eval (1 : ANF n)
    rw [LinearEquiv.apply_symm_apply]
    funext x
    simp
  map_zero' := by
    apply eval_injective n
    change (evalLinearEquiv n) ((evalLinearEquiv n).symm _) = eval (0 : ANF n)
    rw [LinearEquiv.apply_symm_apply]
    funext x
    simp
  map_mul' p q := by
    apply eval_injective n
    change (evalLinearEquiv n) ((evalLinearEquiv n).symm _) = _
    rw [LinearEquiv.apply_symm_apply]
    funext x
    change eval (p*q) (sub x) = eval ((evalLinearEquiv n).symm _ * (evalLinearEquiv n).symm _) x
    simp only [eval_mul', eval_rebuild]
  map_add' p q := by
    apply eval_injective n
    change (evalLinearEquiv n) ((evalLinearEquiv n).symm _) = _
    rw [LinearEquiv.apply_symm_apply]
    funext x
    change eval (p+q) (sub x) = eval ((evalLinearEquiv n).symm _ + (evalLinearEquiv n).symm _) x
    simp only [eval_add', eval_rebuild]
  commutes' c := by
    apply eval_injective n
    change (evalLinearEquiv n) ((evalLinearEquiv n).symm _) = eval (algebraMap F₂ (ANF n) c)
    rw [LinearEquiv.apply_symm_apply]
    funext x
    rw [eval_eq_evalHom, eval_eq_evalHom]
    exact ((evalHom (sub x)).commutes c).trans ((evalHom x).commutes c).symm

private theorem eval_pullback {m n : Nat} (sub : (Fin n → F₂) → (Fin m → F₂))
    (p : ANF m) (x : Fin n → F₂) : eval (pullback sub p) x = eval p (sub x) := by
  change ((evalLinearEquiv n) ((evalLinearEquiv n).symm _) : (Fin n → F₂) → F₂) x = _
  rw [LinearEquiv.apply_symm_apply]

private def inputSection (x : Fin 8 → F₂) (i : Fin 10) : F₂ :=
  if h : i.val = 0 ∨ i.val = 5 then 0
  else x ⟨if i.val < 5 then i.val - 1 else i.val - 2, by split <;> omega⟩

private def shift : ANF 10 →ₐ[F₂] ANF 8 := pullback inputSection

private def inputWire : Fin 10 → ANF 8 :=
  ![0, X 0, X 1, X 2, X 3, 0, X 4, X 5, X 6, X 7]

private theorem shift_X (i : Fin 10) : shift (X i) = inputWire i := by
  apply eval_injective 8
  funext x
  change eval (pullback inputSection (X i)) x = eval (inputWire i) x
  rw [eval_pullback, eval_X]
  fin_cases i <;> simp [inputSection, inputWire, eval_X]

private theorem shift_affine (p : ANF 10) (hp : p ∈ affine 10) : shift p ∈ affine 8 := by
  refine Submodule.span_induction (p := fun z _ => shift z ∈ affine 8) ?_ ?_ ?_ ?_ hp
  · intro z hz
    rcases hz with hz | ⟨i, rfl⟩
    · have heq : z = 1 := hz
      simpa [heq] using one_mem_affine 8
    · rw [shift_X]
      fin_cases i <;> simp [inputWire, X_mem_affine]
  · simp
  · intro x y _ _ hx hy
    simpa only [map_add] using (affine 8).add_mem hx hy
  · intro c x _ hx
    simpa only [map_smul] using (affine 8).smul_mem c hx

private theorem shift_zero_one (i : Fin 2) :
    shift (Mul 5 (Fin.castLE (by decide : 2 ≤ 9) i)) = 0 := by
  fin_cases i <;>
    simp [Mul, mulCoefficient, Fin.sum_univ_succ, aVar, bVar, shift_X, inputWire]

private def shiftIndex (i : Fin 7) : Fin 9 := ⟨i.val + 2, by omega⟩

private theorem shift_target (i : Fin 7) : shift (Mul 5 (shiftIndex i)) = Mul 4 i := by
  fin_cases i <;>
    simp [Mul, mulCoefficient, Fin.sum_univ_succ, aVar, bVar, shiftIndex, shift_X, inputWire]

/-- Reduction to the four-term lower bound. No part of the upstream N5 tight
ledger or N5 lower-bound chain is used. -/
theorem mul_five_ge_eleven_of_mul_four_ge_nine
    (hFour : ∀ k, HasCircuit (Mul 4) k → 9 ≤ k)
    {r : Nat} (hFive : HasCircuit (Mul 5) r) : 11 ≤ r := by
  rcases hFive with ⟨⟨C, hC⟩⟩
  let f : Fin 2 → Fin 9 := Fin.castLE (by decide)
  let L := Submodule.span F₂ (Set.range (Mul 5 ∘ f))
  let K := affine 10 ⊔ L
  have hL : L ≤ mulTarget 5 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Mul_mem_target 5 (f i)
  have hLi : LinearIndependent F₂ (Mul 5 ∘ f) :=
    N5.mulFive_linearIndependent.comp f (fun a b h => Fin.ext (congrArg (fun i : Fin 9 => i.val) h))
  have hLdim : Module.finrank F₂ L = 2 := by
    simpa [L] using finrank_span_eq_card hLi
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (affine 10) L
  have hdis : Disjoint (affine 10) L := affine_disjoint_target.mono_right hL
  rw [hdis.eq_bot, finrank_bot, add_zero, hLdim] at hdim
  have hK : ∀ p ∈ K, shift p ∈ affine 8 := by
    have hA : affine 10 ≤ (affine 8).comap shift.toLinearMap :=
      fun p hp => shift_affine p hp
    have hB : L ≤ (affine 8).comap shift.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change shift (Mul 5 (f i)) ∈ affine 8
      rw [show shift (Mul 5 (f i)) = 0 from shift_zero_one i]
      exact Submodule.zero_mem _
    exact fun p hp => sup_le hA hB hp
  have hlower : ∀ k, HasCircuit (fun i => shift (Mul 5 i)) k → 9 ≤ k := by
    rintro k ⟨⟨D, hD⟩⟩
    apply hFour k
    refine ⟨⟨D, fun i => ?_⟩⟩
    rw [← shift_target i]
    exact hD (shiftIndex i)
  have h := C.gate_bound_of_affine_restriction hC shift shift_affine K le_sup_left
    ((sup_le_sup le_rfl hL).trans (target_le_final hC)) hK hlower
  change Module.finrank F₂ K = Module.finrank F₂ (affine 10) + 2 at hdim
  change 9 + (Module.finrank F₂ K - Module.finrank F₂ (affine 10)) ≤ r at h
  omega

/-- The minimum-size circuit is nonredundant and has the three advertised
size alternatives. This uses only the four-term lower bound, not TightCircuit. -/
theorem tight_minimum_range_of_four
    (hFour : ∀ k, HasCircuit (Mul 4) k → 9 ≤ k) :
    ∃ r, ∃ C : Circuit 10 r, C.Computes (Mul 5) ∧
      (∀ i : Fin r, N4.NonredundantAt C i) ∧ (r = 11 ∨ r = 12 ∨ r = 13) ∧
      9 + quadraticExcess C.finalWire + highRank C.finalWire = r ∧ MC(Mul 5) = r := by
  obtain ⟨r, C, hC, hnr, hmin⟩ := exists_minimalCircuit_all_nonredundant N5.mul_five_upper
  have hlo := mul_five_ge_eleven_of_mul_four_ge_nine hFour ⟨⟨C, hC⟩⟩
  have hhi := hmin 13 N5.mul_five_upper
  exact ⟨r, C, hC, hnr, by omega, final_excess hC hnr,
    mc_eq_of_lower_upper ⟨⟨C, hC⟩⟩ hmin⟩

end

end UnrestrictedBooleanMul.LocalMul5

#print axioms UnrestrictedBooleanMul.LocalMul5.mul_five_ge_eleven_of_mul_four_ge_nine

#print axioms UnrestrictedBooleanMul.LocalMul5.tight_minimum_range_of_four
