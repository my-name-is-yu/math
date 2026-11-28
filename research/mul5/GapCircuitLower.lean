import GapLowerCertificate
import RankOneTransfer
import UnrestrictedBooleanMul.Quadratic

namespace UnrestrictedBooleanMul.RankOneGapCertificate

open N4 LocalTransfer

noncomputable section

private def bit (a : F₂) : Bool := a == 1

private theorem bit_zero : bit 0 = false := by decide
private theorem bit_add (a b : F₂) : bit (a + b) = (bit a ^^ bit b) := by decide +revert
private theorem bit_mul (a b : F₂) : bit (a * b) = (bit a && bit b) := by decide +revert

private theorem pair_distinct (i : Fin 15) : (pairTable i).1 ≠ (pairTable i).2 := by
  revert i
  decide

private def pair : Fin 15 → QuadraticIndex 6 :=
  fun i => quadraticPair (pairTable i).1 (pairTable i).2 (pair_distinct i)

private theorem pair_injective : Function.Injective pair := by
  decide

/-- Boolean words encode the squarefree quadratic coefficients. -/
private def encode (q : QuadraticForm 6) : Form :=
  pack fun i => bit (q (pair i))

private def shadow (p : ANF 6) : Form :=
  encode (quadraticProjection 6 p)

private theorem encode_zero : encode 0 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (encode 0).getLsbD i = bit ((0 : QuadraticForm 6) (pair ⟨i, hi⟩)) from
    pack_bit _ ⟨i, hi⟩]
  simp [bit_zero]

private theorem shadow_add (p q : ANF 6) : shadow (p + q) = shadow p ^^^ shadow q := by
  unfold shadow
  rw [map_add]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hai : (fun x : Fin 15 => bit (((quadraticProjection 6) p + (quadraticProjection 6) q) (pair x))) ⟨i, hi⟩ =
      (bit ((quadraticProjection 6) p (pair ⟨i, hi⟩)) ^^
        bit ((quadraticProjection 6) q (pair ⟨i, hi⟩))) := bit_add _ _
  unfold encode
  rw [BitVec.getLsbD_xor, pack_bit _ ⟨i, hi⟩, pack_bit _ ⟨i, hi⟩, pack_bit _ ⟨i, hi⟩]
  exact hai

private theorem shadow_affine {p : ANF 6} (hp : p ∈ affine 6) : shadow p = 0 := by
  have he : quadraticProjection 6 p = 0 := quadraticProjection_kills_affine 6 hp
  rw [shadow, he, encode_zero]

private theorem encode_wedge (u v : Fin 6 → F₂) :
    encode (squarefreeWedge u v) = wedge (pack (bit ∘ u)) (pack (bit ∘ v)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j : Fin 15 := ⟨i, hi⟩
  have h : j.val = i := rfl
  change (encode (squarefreeWedge u v)).getLsbD j.val =
    (wedge (pack (bit ∘ u)) (pack (bit ∘ v))).getLsbD j.val
  simp only [encode, wedge, pack_bit, exteriorBit, pair, squarefreeWedge_pair, bit_add, bit_mul,
    Function.comp_apply]

def targetMask : Fin 5 → Form := ![1, 512, 579, 4631, 1889]

private theorem targetRows_eq : targetRows = List.ofFn targetMask := by decide

/-- The same five homogeneous Boolean quadratics as the coefficient table
in transfer-gap, presented as ANFs. -/
def gapTarget (i : Fin 5) : ANF 6 :=
  ∑ j : Fin 15, if (targetMask i).getLsbD j.val then
      X (pairTable j).1 * X (pairTable j).2 else 0

private theorem proj_prod_pair (j t : Fin 15) :
    quadraticProjection 6 (X (pairTable j).1 * X (pairTable j).2) (pair t) =
      if t = j then 1 else 0 := by
  rw [quadraticProjection_X_mul_X', pair, squarefreeWedge_pair]
  simp only [linearProjection_X]
  revert j t
  decide

private theorem target_coeff (i : Fin 5) (t : Fin 15) :
    quadraticProjection 6 (gapTarget i) (pair t) =
      if (targetMask i).getLsbD t.val then 1 else 0 := by
  unfold gapTarget
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single t]
  · split <;> simp [proj_prod_pair]
  · intro b _ hbt
    split <;> simp [proj_prod_pair, hbt.symm]
  · simp

private theorem shadow_target (i : Fin 5) : shadow (gapTarget i) = targetMask i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let t : Fin 15 := ⟨j, hj⟩
  change (encode (quadraticProjection 6 (gapTarget i))).getLsbD t.val = (targetMask i).getLsbD t.val
  rw [encode, pack_bit, target_coeff]
  cases (targetMask i).getLsbD t.val <;> rfl

private theorem target_projection_independent :
    LinearIndependent F₂ (fun i => quadraticProjection 6 (gapTarget i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h (j : Fin 15) : ∑ i, c i * (if (targetMask i).getLsbD j.val then 1 else 0) = 0 := by
    have hJ := congrArg (fun q : QuadraticForm 6 => q (pair j)) hc
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, target_coeff] using hJ
  have at12 := h (12 : Fin 15)
  have at10 := h (10 : Fin 15)
  have at1 := h (1 : Fin 15)
  have at9 := h (9 : Fin 15)
  have at0 := h (0 : Fin 15)
  norm_num [Fin.sum_univ_succ, targetMask, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    at at12 at10 at1 at9 at0
  have h3 : c 3 = 0 := at12
  have h4 : c 4 = 0 := at10
  have h2 : c 2 = 0 := by simpa [h3] using at1
  have h1 : c 1 = 0 := by simpa [h2, h3, h4] using at9
  have h0 : c 0 = 0 := by simpa [h2, h3, h4] using at0
  intro i
  fin_cases i <;> assumption

private theorem shadow_of_affine_product_circuit {k : Nat}
    (p q : Fin k → ANF 6) (hp : ∀ i, p i ∈ affine 6) (hq : ∀ i, q i ∈ affine 6) :
    ∃ factors : List (BitVec 6 × BitVec 6), factors.length = k ∧
      ∀ a ∈ (Circuit.ofAffineProducts p q hp hq).finalWire,
        shadow a ∈ xorSpan (factors.map fun f => wedge f.1 f.2) := by
  classical
  have he (i : Fin k) : ∃ u v, quadraticProjection 6 (p i * q i) = squarefreeWedge u v :=
    quadraticProjection_mul_of_affine (hp i) (hq i)
  choose u v huv using he
  let f (i : Fin k) : BitVec 6 × BitVec 6 := (pack (bit ∘ u i), pack (bit ∘ v i))
  let factors := List.ofFn f
  let rows := factors.map fun z => wedge z.1 z.2
  refine ⟨factors, List.length_ofFn, ?_⟩
  intro a ha
  rw [Circuit.finalWire_eq] at ha
  rcases Submodule.mem_sup.mp ha with ⟨l, hl, z, hz, rfl⟩
  rw [shadow_add, shadow_affine hl]
  change 0#15 ^^^ shadow z ∈ xorSpan rows
  rw [BitVec.zero_xor]
  refine Submodule.span_induction (p := fun z _ => shadow z ∈ xorSpan rows) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i, rfl⟩
    apply xorSpan_mem_of_mem
    apply List.mem_map.mpr
    refine ⟨f i, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
    change wedge (pack (bit ∘ u i)) (pack (bit ∘ v i)) = shadow (p i * q i)
    rw [shadow, huv i, encode_wedge]
  · have h0 := shadow_affine (p := (0 : ANF 6)) (Submodule.zero_mem _)
    rw [h0]
    exact xorSpan_zero _
  · intro a b _ _ ha hb
    rw [shadow_add]
    exact xorSpan_add _ _ _ ha hb
  · intro c a _ ha
    rcases f2_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul, shadow_affine (Submodule.zero_mem _)]
      exact xorSpan_zero _
    · simpa only [one_smul] using ha

set_option maxHeartbeats 1000000 in
/-- The five ANFs in the counterexample admit no semantic all-quadratic
circuit of at most six ANDs, including circuits with quadratic AND inputs. -/
theorem no_six_quadratic_circuit {k : Nat} (C : Circuit 6 k)
    (hk : k ≤ 6) (hCompute : C.Computes gapTarget)
    (hQ : C.finalWire ≤ quadraticANFSpace 6) : False := by
  obtain ⟨p, q, hp, hq, he⟩ := flatten_quadratic_circuit C hQ
  obtain ⟨fs, hlen, hshadow⟩ := shadow_of_affine_product_circuit p q hp hq
  have hlen' : fs.length ≤ 6 := by rwa [hlen]
  let S : Finset Form := xorSpan (fs.map fun f => wedge f.1 f.2)
  have hrows (z : Form) (hz : z ∈ targetRows) : z ∈ S := by
    rw [targetRows_eq] at hz
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hz
    have hm : gapTarget i ∈ (Circuit.ofAffineProducts p q hp hq).finalWire := by
      rw [← he]
      exact hCompute i
    have hs : shadow (gapTarget i) ∈ S := hshadow _ hm
    rw [shadow_target i, hi] at hs
    exact hs
  have hS : targetSpan ⊆ S := by
    intro z hz
    exact xorSpan_induction (P := (· ∈ S))
      (xorSpan_zero _) (fun a b ha hb => xorSpan_add _ a b ha hb)
      targetRows hrows z hz
  show False
  exact no_six_affine_products fs hlen' hS

/-- The same target cannot be computed by five unrestricted ANDs. Five
gate directions would all have to lie in the quadratic target space. -/
theorem no_five_unrestricted_circuit {k : Nat} (C : Circuit 6 k)
    (hk : k ≤ 5) (hC : C.Computes gapTarget) : False := by
  let T : Submodule F₂ (ANF 6) := affine 6 ⊔ Submodule.span F₂ (Set.range gapTarget)
  let P := quadraticProjection 6
  have hAT : affine 6 ≤ T := le_sup_left
  have hTW : T ≤ C.finalWire := by
    apply sup_le (affine_le_wireSpace _)
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hC i
  have hTQ : T ≤ quadraticANFSpace 6 := by
    apply sup_le affine_le_quadraticANFSpace
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    unfold gapTarget
    apply Submodule.sum_mem
    intro j _
    split
    · have hX (x : Fin 6) : DegreeLE 1 (X x) :=
        fun t ht => affine_coeff_zero_of_two_le (X_mem_affine x) t (by omega)
      exact (hX _).mul (hX _)
    · exact Submodule.zero_mem _
  have hz : (affine 6).map P = ⊥ := by
    apply le_bot_iff.mp
    rintro _ ⟨p, hp, rfl⟩
    rw [Submodule.mem_bot]
    exact quadraticProjection_kills_affine 6 hp
  have hP : 5 ≤ Module.finrank F₂ (T.map P) := by
    rw [show T = affine 6 ⊔ Submodule.span F₂ (Set.range gapTarget) from rfl,
      Submodule.map_sup, hz, bot_sup_eq, Submodule.map_span, ← Set.range_comp]
    change 5 ≤ Module.finrank F₂ (Submodule.span F₂
      (Set.range (fun i => quadraticProjection 6 (gapTarget i))))
    rw [finrank_span_eq_card target_projection_independent]
    simp
  let f := P.domRestrict T
  have hK : (affine 6).comap T.subtype ≤ LinearMap.ker f := by
    rw [LinearMap.ker_domRestrict]
    exact Submodule.comap_mono (quadraticProjection_kills_affine 6)
  have hA := Submodule.finrank_mono hK
  rw [(Submodule.comapSubtypeEquivOfLe hAT).finrank_eq] at hA
  have hT := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at hT
  have hW := finalWire_finrank_le_affine_add C
  have heq : T = C.finalWire := Submodule.eq_of_le_of_finrank_le hTW (by omega)
  apply no_six_quadratic_circuit C (by omega) hC
  rwa [← heq]

end

end UnrestrictedBooleanMul.RankOneGapCertificate

#print axioms UnrestrictedBooleanMul.RankOneGapCertificate.no_six_quadratic_circuit
#print axioms UnrestrictedBooleanMul.RankOneGapCertificate.no_five_unrestricted_circuit
