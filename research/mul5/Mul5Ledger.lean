import UnrestrictedBooleanMul.N4.Target
import UnrestrictedBooleanMul.N4.Degree
import UnrestrictedBooleanMul.N5.Target

namespace UnrestrictedBooleanMul

noncomputable section

namespace LocalMul5

abbrev target : Submodule F₂ (ANF 10) := affine 10 ⊔ mulTarget 5
abbrev quad : Submodule F₂ (ANF 10) := N4.quadraticANFSpace 10

def quadraticExcess (V : Submodule F₂ (ANF 10)) : Nat :=
  Module.finrank F₂ ((V ⊓ quad).map target.mkQ)

def highRank (V : Submodule F₂ (ANF 10)) : Nat :=
  Module.finrank F₂ (V.map quad.mkQ)

theorem target_le_final {r : Nat} {C : Circuit 10 r} (h : C.Computes (Mul 5)) :
    target ≤ C.finalWire := by
  apply sup_le (affine_le_wireSpace C.gate)
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact h i

theorem affine_disjoint_target : Disjoint (affine 10) (mulTarget 5) := by
  rw [disjoint_iff_inf_le]
  intro p hp
  rcases (Submodule.mem_span_range_iff_exists_fun (R := F₂)
    (v := Mul 5) (x := p)).mp hp.2 with ⟨c, hc⟩
  have hzero : N5.fiveTargetProjection p = 0 :=
    N5.fiveTargetProjection_kills_affine hp.1
  have hproj : N5.fiveTargetProjection (∑ i, c i • Mul 5 i) = c := by
    funext j
    simp only [map_sum, map_smul, N5.fiveTargetProjection_Mul, Finset.sum_apply]
    rw [Fintype.sum_eq_single j]
    · simp [Pi.basisFun]
    · intro i hi
      simp [Pi.basisFun, hi]
  rw [hc, hzero] at hproj
  rw [← hc, ← hproj]
  simp

theorem target_finrank : Module.finrank F₂ target = Module.finrank F₂ (affine 10) + 9 := by
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (affine 10) (mulTarget 5)
  rw [affine_disjoint_target.eq_bot, finrank_bot, add_zero, N5.mulTarget_five_finrank] at hr
  exact hr

theorem target_le_quad : target ≤ quad := by
  apply sup_le N4.affine_le_quadraticANFSpace
  apply Submodule.span_le.mpr
  rintro _ ⟨s, rfl⟩
  unfold Mul mulCoefficient
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  split
  · exact (show N4.DegreeLE 1 (aVar 5 i) from fun t ht =>
        N4.affine_coeff_zero_of_two_le (aVar_mem_affine 5 i) t (by omega)).mul
      (show N4.DegreeLE 1 (bVar 5 j) from fun t ht =>
        N4.affine_coeff_zero_of_two_le (bVar_mem_affine 5 j) t (by omega))
  · exact Submodule.zero_mem _

private theorem rank_map_mkQ_add_inf (V U : Submodule F₂ (ANF 10)) :
    Module.finrank F₂ (V.map U.mkQ) + Module.finrank F₂ ↥(V ⊓ U) =
      Module.finrank F₂ V := by
  have h := (U.mkQ.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at h
  have heq := Submodule.finrank_map_subtype_eq V (U.comap V.subtype)
  rw [Submodule.map_comap_subtype] at heq
  omega

theorem prefix_ledger {r j : Nat} (C : Circuit 10 r) (hj : j ≤ r)
    (h : ∀ i : Fin r, i.val < j → N4.NonredundantAt C i) :
    let W := N4.circuitFlag C j
    N4.flagTargetRank W (mulTarget 5) + quadraticExcess W + highRank W = j := by
  let W := N4.circuitFlag C j
  have hW := N4.circuitFlag_finrank C hj h
  change Module.finrank F₂ W = Module.finrank F₂ (affine 10) + j at hW
  have h1 := rank_map_mkQ_add_inf W quad
  have h2 := rank_map_mkQ_add_inf (W ⊓ quad) target
  have hAff : affine 10 ≤ W ⊓ target := le_inf (affine_le_wireSpace C.gate) le_sup_left
  have hAffDim := Submodule.finrank_mono hAff
  rw [inf_assoc, inf_eq_right.mpr target_le_quad] at h2
  change N4.flagTargetRank W (mulTarget 5) + quadraticExcess W + highRank W = j
  unfold N4.flagTargetRank highRank quadraticExcess
  change Module.finrank F₂ ↥(W ⊓ target) - Module.finrank F₂ (affine 10) + _ + _ = j
  omega

theorem final_excess {r : Nat} {C : Circuit 10 r} (hC : C.Computes (Mul 5))
    (h : ∀ i : Fin r, N4.NonredundantAt C i) :
    9 + quadraticExcess C.finalWire + highRank C.finalWire = r := by
  have hledger := prefix_ledger C (j := r) le_rfl (fun i _ => h i)
  change N4.flagTargetRank C.finalWire (mulTarget 5) + _ + _ = _ at hledger
  unfold N4.flagTargetRank at hledger
  change Module.finrank F₂ ↥(C.finalWire ⊓ target) - Module.finrank F₂ (affine 10) + _ + _ = _ at hledger
  rw [inf_eq_right.mpr (target_le_final hC), target_finrank, Nat.add_sub_cancel_left] at hledger
  exact hledger

theorem eleven_after_quadratic_defect_one {C : Circuit 10 11} (hC : C.Computes (Mul 5))
    (hnr : ∀ i : Fin 11, N4.NonredundantAt C i)
    {j : Nat} (hj : j ≤ 11)
    (hdefect : 1 ≤ quadraticExcess (N4.circuitFlag C j))
    (hhigh : 1 ≤ highRank C.finalWire) :
    quadraticExcess C.finalWire = 1 ∧ highRank C.finalWire = 1 := by
  have hpre : N4.circuitFlag C j ≤ C.finalWire := N4.wireSpace_mono hj
  have hexcess : quadraticExcess (N4.circuitFlag C j) ≤ quadraticExcess C.finalWire :=
    Submodule.finrank_mono (Submodule.map_mono (inf_le_inf_right _ hpre))
  have htotal := final_excess hC hnr
  omega

end LocalMul5

end

end UnrestrictedBooleanMul

#print axioms UnrestrictedBooleanMul.LocalMul5.final_excess
#print axioms UnrestrictedBooleanMul.LocalMul5.eleven_after_quadratic_defect_one
