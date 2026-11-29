import MomentCertificate

open scoped BigOperators

namespace WTensor

variable {K : Type*} [Field K]

/-- A zero hinge kills its entire summand. Give such summands a zero first
    factor and replace the zero hinges by a fixed nonzero vector. -/
private noncomputable def WAtoms.correctHinges {S A B : Type*} [Fintype S] (D : WAtoms K S A B) :
    WAtoms K S A B := by
  classical
  exact
    { D with
      first := fun s a => if ∃ j, D.hinge s j false = 0 ∧ D.hinge s j true = 0
        then 0 else D.first s a
      hinge := fun s j => if D.hinge s j false = 0 ∧ D.hinge s j true = 0
        then fun b => if b then 0 else 1 else D.hinge s j }

private theorem WAtoms.correctHinges_nonzero {S A B : Type*} [Fintype S]
    (D : WAtoms K S A B) (s : A) (j : S) :
    D.correctHinges.hinge s j false ≠ 0 ∨ D.correctHinges.hinge s j true ≠ 0 := by
  by_cases h : D.hinge s j false = 0 ∧ D.hinge s j true = 0
  · simp [WAtoms.correctHinges, h]
  · simp only [WAtoms.correctHinges, if_neg h]
    exact not_and_or.mp h

private theorem WAtoms.correctHinges_moments {S A B : Type*} [Fintype S] [Fintype A]
    [DecidableEq B] (D : WAtoms K S A B) (hD : D.MomentEquations) :
    D.correctHinges.MomentEquations := by
  classical
  intro a b c
  rw [← hD a b c]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : ∃ j, D.hinge s j false = 0 ∧ D.hinge s j true = 0
  · obtain ⟨j,h0,h1⟩ := h
    have hn : D.node s j (c j) = 0 := by
      have hz : D.hinge s j (c j).2.2 = 0 := by cases (c j).2.2 <;> assumption
      simp [WAtoms.node, localCoordinate, hz]
    have hprod : (∏ k, D.node s k (c k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hn
    have hex : ∃ j, D.hinge s j false = 0 ∧ D.hinge s j true = 0 := ⟨j,h0,h1⟩
    simp [WAtoms.correctHinges, hex, hprod]
  · have h' (j : S) : ¬ (D.hinge s j false = 0 ∧ D.hinge s j true = 0) :=
      fun hj => h ⟨j,hj⟩
    simp [WAtoms.correctHinges, WAtoms.node, h, h']

/-- Splits the product over the original modes into the cubic blocks.
    This only reindexes coordinates of rank-one terms. -/
private theorem prod_wslots {m : ℕ} (f : WSlot m → K) :
    (∏ j, f j) = ∏ j : Fin m, f (j,0) * f (j,1) * f (j,2) := by
  rw [Fintype.prod_prod_type]
  simp only [Fin.prod_univ_three]

variable [Infinite K]

/-- If labels split only the left side of an atom, the Gram matrix still
    factors through the original atom index. This permits a left map depending
    on the first spectator coordinate. -/
theorem shared_right_atom_count {S A B Label : Type*} [Fintype S] [Fintype A]
    [Fintype B] [Fintype Label] [Nonempty Label] [DecidableEq S] [DecidableEq B]
    (D : WAtoms K S (A × Label) B) (hD : D.MomentEquations)
    (hs : ∀ s i j, D.second (s,i) = D.second (s,j))
    (hr : ∀ s i j, D.right (s,i) = D.right (s,j))
    (hh : ∀ s i j, D.hinge (s,i) = D.hinge (s,j)) :
    Fintype.card (GramIndex S B) ≤ Fintype.card A := by
  classical
  let E := D.correctHinges
  have hE : E.MomentEquations := D.correctHinges_moments hD
  obtain ⟨u,hu,hn,he⟩ := choose_gram_parameters E hE D.correctHinges_nonzero
  let label : Label := Classical.choice ‹Nonempty Label›
  have same (s : A) (i : Label) (j : GramIndex S B) :
      E.rightMatrix u (s,i) j = E.rightMatrix u (s,label) j := by
    simp only [E, WAtoms.rightMatrix, WAtoms.correctHinges, hs s i label,
      hr s i label, hh s i label]
  let L : Matrix (GramIndex S B) A K := fun i s => ∑ l, E.leftMatrix u i (s,l)
  let R : Matrix A (GramIndex S B) K := fun s j => E.rightMatrix u (s,label) j
  have factor : E.gram u = L * R := by
    ext i j
    simp only [WAtoms.gram, Matrix.mul_apply, Fintype.sum_prod_type, L, R, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun l _ => congrArg (_ * ·) (same s l j)
  exact card_le_of_matrix_factorization _ _ _ factor (gram_det E hE u hu hn he)

theorem separatedIW_rankAtLeast (k m : ℕ) :
    OrdinaryRankAtLeast (separatedIW (K := K) k m) (Fintype.card (GramIndex (Fin m) (Fin k))) := by
  intro r ⟨factor,hfactor⟩
  let D : WAtoms K (Fin m) (Fin r) (Fin k) :=
    { left := fun s j => factor s (.inr (j,0))
      right := fun s j => factor s (.inr (j,1))
      hinge := fun s j => factor s (.inr (j,2))
      first := fun s => factor s (.inl false)
      second := fun s => factor s (.inl true) }
  have hD : D.MomentEquations := by
    intro a b c
    let p : (j : StabilizedSlot m) → StabilizedIndex k m j
      | .inl false => a
      | .inl true => b
      | .inr (j,i) => if i = 0 then (c j).1 else if i = 1 then (c j).2.1 else (c j).2.2
    have h := (hfactor p).symm
    simp only [separatedIW, powersW, p, OfNat.ofNat_ne_zero, ite_false, ite_true,
      Fin.isValue, Fin.reduceEq, Fintype.prod_sum_type, Fintype.prod_bool, prod_wslots] at h
    simpa [D, WAtoms.node, localCoordinate, scalarIdentity, mul_comm] using h
  simpa using atom_count_lower _ (D.correctHinges_moments hD) D.correctHinges_nonzero

theorem powersW_rankAtLeast (m : ℕ) :
    OrdinaryRankAtLeast (powersW (K := K) m) (Fintype.card (GramIndex (Fin m) (Fin 1))) := by
  intro r ⟨factor,hfactor⟩
  let D : WAtoms K (Fin m) (Fin r) (Fin 1) :=
    { left := fun s j => factor s (j,0)
      right := fun s j => factor s (j,1)
      hinge := fun s j => factor s (j,2)
      first := fun _ _ => 1
      second := fun _ _ => 1 }
  have hD : D.MomentEquations := by
    intro a b c
    have hab : a = b := Subsingleton.elim _ _
    let p : WSlot m → Bool := fun (j,i) =>
      if i = 0 then (c j).1 else if i = 1 then (c j).2.1 else (c j).2.2
    have h := (hfactor p).symm
    simp only [powersW, p, OfNat.ofNat_ne_zero, ite_false, ite_true, Fin.isValue,
      Fin.reduceEq, prod_wslots] at h
    simpa [D, WAtoms.node, localCoordinate, scalarIdentity, hab] using h
  simpa using atom_count_lower _ (D.correctHinges_moments hD) D.correctHinges_nonzero

theorem rank_W_ge_3 : OrdinaryRankAtLeast (powersW (K := K) 1) 3 := by
  have h : Fintype.card (GramIndex (Fin 1) (Fin 1)) = 3 := by decide
  simpa only [h] using powersW_rankAtLeast (K := K) 1

theorem rank_I2W_ge_6 : OrdinaryRankAtLeast (separatedIW (K := K) 2 1) 6 := by
  have h : Fintype.card (GramIndex (Fin 1) (Fin 2)) = 6 := by decide
  simpa only [h] using separatedIW_rankAtLeast (K := K) 2 1

theorem rank_WW_ge_8 : OrdinaryRankAtLeast (powersW (K := K) 2) 8 := by
  have h : Fintype.card (GramIndex (Fin 2) (Fin 1)) = 8 := by decide
  simpa only [h] using powersW_rankAtLeast (K := K) 2

theorem rank_I2WW_ge_16 : OrdinaryRankAtLeast (separatedIW (K := K) 2 2) 16 := by
  have h : Fintype.card (GramIndex (Fin 2) (Fin 2)) = 16 := by decide
  simpa only [h] using separatedIW_rankAtLeast (K := K) 2 2

theorem rank_WWW_ge_20 : OrdinaryRankAtLeast (powersW (K := K) 3) 20 := by
  have h : Fintype.card (GramIndex (Fin 3) (Fin 1)) = 20 := by decide
  simpa only [h] using powersW_rankAtLeast (K := K) 3

#print axioms rank_W_ge_3
#print axioms rank_I2W_ge_6
#print axioms rank_WW_ge_8
#print axioms rank_I2WW_ge_16
#print axioms rank_WWW_ge_20

end WTensor
