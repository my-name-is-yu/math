import GapCircuitLower

namespace UnrestrictedBooleanMul.RankOneGapCertificate

open N4

noncomputable section

private abbrev x (i : Fin 6) : ANF 6 := X i

private def u₀ := x 0 * x 1
private def u₁ := x 2 * x 3
private def u₂ := (x 0 + x 3) * (x 1 + x 2)
private def p := u₀ + u₁ + x 4
private def q := u₁ + u₂ + x 5

private def sixLeft : Fin 6 → ANF 6 := ![x 0, x 2, x 0 + x 3, p, p + x 0, p + x 1]
private def sixRight : Fin 6 → ANF 6 := ![x 1, x 3, x 1 + x 2, q, q + x 3, q + x 2]
private def sixGate (i : Fin 6) := sixLeft i * sixRight i

private theorem x_mem {r j : Nat} (g : Fin r → ANF 6) (i : Fin 6) : x i ∈ wireSpace g j :=
  affine_le_wireSpace g (X_mem_affine i)

private theorem p_mem {j : Nat} (hj : 3 ≤ j) : p ∈ wireSpace sixGate j := by
  have h0 : u₀ ∈ wireSpace sixGate j := gate_mem_wireSpace sixGate (0 : Fin 6) (by omega)
  have h1 : u₁ ∈ wireSpace sixGate j := gate_mem_wireSpace sixGate (1 : Fin 6) (by omega)
  exact Submodule.add_mem _ (Submodule.add_mem _ h0 h1) (x_mem sixGate 4)

private theorem q_mem {j : Nat} (hj : 3 ≤ j) : q ∈ wireSpace sixGate j := by
  have h1 : u₁ ∈ wireSpace sixGate j := gate_mem_wireSpace sixGate (1 : Fin 6) (by omega)
  have h2 : u₂ ∈ wireSpace sixGate j := gate_mem_wireSpace sixGate (2 : Fin 6) (by omega)
  exact Submodule.add_mem _ (Submodule.add_mem _ h1 h2) (x_mem sixGate 5)

def sixCircuit : Circuit 6 6 where
  gate := sixGate
  left := sixLeft
  right := sixRight
  left_mem i := by
    fin_cases i
    · exact x_mem sixGate 0
    · exact x_mem sixGate 2
    · exact Submodule.add_mem _ (x_mem sixGate 0) (x_mem sixGate 3)
    · exact p_mem (by decide : 3 ≤ 3)
    · exact Submodule.add_mem _ (p_mem (by decide : 3 ≤ 4)) (x_mem sixGate 0)
    · exact Submodule.add_mem _ (p_mem (by decide : 3 ≤ 5)) (x_mem sixGate 1)
  right_mem i := by
    fin_cases i
    · exact x_mem sixGate 1
    · exact x_mem sixGate 3
    · exact Submodule.add_mem _ (x_mem sixGate 1) (x_mem sixGate 2)
    · exact q_mem (by decide : 3 ≤ 3)
    · exact Submodule.add_mem _ (q_mem (by decide : 3 ≤ 4)) (x_mem sixGate 3)
    · exact Submodule.add_mem _ (q_mem (by decide : 3 ≤ 5)) (x_mem sixGate 2)
  gate_eq _ := rfl

private def v := x 2 + x 3 + x 5

private def sevenLeft : Fin 7 → ANF 6 := ![x 0, x 2, x 0 + x 3, x 0, x 3, x 1, x 2]
private def sevenRight : Fin 7 → ANF 6 := ![x 1, x 3, x 1 + x 2, v, x 4, v, x 4]

private theorem sevenLeft_affine (i : Fin 7) : sevenLeft i ∈ affine 6 := by
  fin_cases i <;> first
  | exact X_mem_affine _
  | exact Submodule.add_mem _ (X_mem_affine _) (X_mem_affine _)

private theorem sevenRight_affine (i : Fin 7) : sevenRight i ∈ affine 6 := by
  have hv : v ∈ affine 6 :=
    Submodule.add_mem _ (Submodule.add_mem _ (X_mem_affine 2) (X_mem_affine 3)) (X_mem_affine 5)
  fin_cases i <;> first
  | exact X_mem_affine _
  | exact hv
  | exact Submodule.add_mem _ (X_mem_affine _) (X_mem_affine _)

def sevenCircuit : Circuit 6 7 :=
  Circuit.ofAffineProducts sevenLeft sevenRight sevenLeft_affine sevenRight_affine

private def outSix : Fin 5 → ANF 6 := ![sixGate 0, sixGate 1, sixGate 2,
  sixGate 3 + sixGate 4, sixGate 3 + sixGate 5]

private def outSeven : Fin 5 → ANF 6 := ![sevenCircuit.gate 0, sevenCircuit.gate 1, sevenCircuit.gate 2,
  sevenCircuit.gate 0 + sevenCircuit.gate 1 + sevenCircuit.gate 3 + sevenCircuit.gate 4,
  sevenCircuit.gate 0 + sevenCircuit.gate 1 + sevenCircuit.gate 5 + sevenCircuit.gate 6]

set_option maxHeartbeats 1200000 in
private theorem formula_six : gapTarget = outSix := by
  have h2 : (2 : ANF 6) = 0 := by rw [← one_add_one_eq_two, anf_add_self]
  have h3 : (3 : ANF 6) = 1 := by rw [show (3 : ANF 6) = 2 + 1 by norm_num, h2, zero_add]
  have h4 : (4 : ANF 6) = 0 := by rw [show (4 : ANF 6) = 2 + 2 by norm_num, h2, add_zero]
  have h5 : (5 : ANF 6) = 1 := by rw [show (5 : ANF 6) = 4 + 1 by norm_num, h4, zero_add]
  have h6 : (6 : ANF 6) = 0 := by rw [show (6 : ANF 6) = 4 + 2 by norm_num, h4, h2, add_zero]
  funext i
  fin_cases i <;> norm_num [gapTarget, targetMask, pairTable, BitVec.getLsbD,
    Nat.testBit_eq_decide_div_mod_eq, outSix, sixGate, sixLeft, sixRight, u₀, u₁, u₂, p, q,
    Fin.sum_univ_succ]
  all_goals
    ring_nf <;> simp only [pow_two, anf_mul_self] <;> ring_nf <;>
      simp only [h2, h3, h4, h5, h6, mul_zero, add_zero, mul_one]

set_option maxHeartbeats 1000000 in
private theorem formula_seven : gapTarget = outSeven := by
  funext i
  fin_cases i <;> norm_num [gapTarget, targetMask, pairTable, BitVec.getLsbD,
    Nat.testBit_eq_decide_div_mod_eq, outSeven, sevenCircuit, sevenLeft, sevenRight, v,
    Fin.sum_univ_succ] <;> ring_nf

theorem sixCircuit_computes : sixCircuit.Computes gapTarget := by
  rw [formula_six]
  intro i
  fin_cases i <;> first
  | exact gate_mem_finalWire sixCircuit _
  | exact Submodule.add_mem _ (gate_mem_finalWire sixCircuit _) (gate_mem_finalWire sixCircuit _)

theorem sevenCircuit_computes : sevenCircuit.Computes gapTarget := by
  rw [formula_seven]
  intro i
  fin_cases i <;> first
  | exact gate_mem_finalWire sevenCircuit _
  | exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (gate_mem_finalWire sevenCircuit _) (gate_mem_finalWire sevenCircuit _))
      (gate_mem_finalWire sevenCircuit _)) (gate_mem_finalWire sevenCircuit _)

theorem sevenCircuit_quadratic : sevenCircuit.finalWire ≤ quadraticANFSpace 6 := by
  rw [sevenCircuit.finalWire_eq]
  apply sup_le affine_le_quadraticANFSpace
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have hAff (a : ANF 6) (h : a ∈ affine 6) : DegreeLE 1 a :=
    fun t ht => affine_coeff_zero_of_two_le h t (by omega)
  exact (hAff _ (sevenLeft_affine i)).mul (hAff _ (sevenRight_affine i))

/-- Exact unrestricted gate count for the counterexample. -/
theorem mc_gapTarget : MC(gapTarget) = 6 := by
  apply mc_eq_of_lower_upper ⟨⟨sixCircuit, sixCircuit_computes⟩⟩
  rintro k ⟨⟨C, hC⟩⟩
  by_contra h
  exact no_five_unrestricted_circuit C (by omega) hC

/-- Seven ANDs are attainable and optimal with degree-two wire semantics. -/
theorem gapTarget_quadratic_exact :
    (∃ C : Circuit 6 7, C.Computes gapTarget ∧ C.finalWire ≤ quadraticANFSpace 6) ∧
    ∀ k, ∀ C : Circuit 6 k, C.Computes gapTarget → C.finalWire ≤ quadraticANFSpace 6 → 7 ≤ k := by
  refine ⟨⟨sevenCircuit, sevenCircuit_computes, sevenCircuit_quadratic⟩, ?_⟩
  intro k C hC hQ
  by_contra h
  exact no_six_quadratic_circuit C (by omega) hC hQ

end

end UnrestrictedBooleanMul.RankOneGapCertificate

#print axioms UnrestrictedBooleanMul.RankOneGapCertificate.mc_gapTarget
#print axioms UnrestrictedBooleanMul.RankOneGapCertificate.gapTarget_quadratic_exact
