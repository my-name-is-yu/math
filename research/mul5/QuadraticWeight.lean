import UnrestrictedBooleanMul.N4.ReedMuller

namespace UnrestrictedBooleanMul.N4

noncomputable section

private theorem one_add_one_zero : (1 : F₂) + 1 = 0 := by decide

private theorem f2_add_self_zero (v : F₂) : v + v = 0 :=
  CharTwo.add_self_eq_zero v

private theorem f2_one_add_mul_self (v : F₂) : (1 + v) * v = 0 := by
  rw [add_mul, one_mul, f2_mul_self, f2_add_self_zero]

private theorem truthWeight_ge_scaled {n : Nat} {q : QuadraticCode n}
    (h : ∃ x, q.eval x ≠ 0) : 2 ^ n ≤ 4 * truthWeight q.eval := by
  by_cases hn : 2 ≤ n
  · have he : n = n - 2 + 2 := by omega
    calc
      2 ^ n = 2 ^ (n - 2 + 2) := congrArg (fun i : Nat => 2 ^ i) he
      _ = 4 * 2 ^ (n - 2) := by rw [pow_add]; norm_num; ring
      _ ≤ 4 * truthWeight q.eval := Nat.mul_le_mul_left _ (QuadraticCode.minimum_weight hn h)
  · have hp := truthWeight_pos_of_exists h
    interval_cases n <;> simp_all <;> omega

private def maskedWeight {n : Nat} (a : AffineCode n) (f : (Fin n → F₂) → F₂) : Nat :=
  truthWeight (fun x => (1 + a.eval x) * f x)

private theorem maskedWeight_add {n : Nat} (a : AffineCode n) (p q : (Fin n → F₂) → F₂) :
    maskedWeight a q ≤ maskedWeight a p + maskedWeight a (fun x => p x + q x) := by
  unfold maskedWeight
  simp only [mul_add]
  exact truthWeight_pair_ge _ _

private theorem truthWeight_eq_zero_iff {X : Type*} [Fintype X] {f : X → F₂} :
    truthWeight f = 0 ↔ ∀ x, f x = 0 := by
  constructor
  · intro hw x
    by_contra hx
    have hp := truthWeight_pos_of_exists ⟨x, hx⟩
    omega
  · intro hz
    simp [truthWeight, hz, truthBit]

private theorem maskedWeight_affine_ge {n : Nat} (a c : AffineCode n)
    (h : 0 < maskedWeight a c.eval) : 2 ^ n ≤ 4 * maskedWeight a c.eval := by
  let q := QuadraticCode.mulAffine ((AffineCode.const n 1).add a) c
  have hq : truthWeight q.eval = maskedWeight a c.eval := by
    unfold maskedWeight
    congr 1
    funext x
    simp [q]
  rw [← hq] at h ⊢
  apply truthWeight_ge_scaled
  by_contra hn
  push Not at hn
  rw [truthWeight_eq_zero_iff.mpr hn] at h
  omega

private theorem mask_at_unique_point (u v w : F₂) :
    truthBit ((1 + w) * u) + truthBit ((1 + (w + 1)) * (u + v)) =
      truthBit (u + w * v) := by decide +revert

private theorem maskedWeight_of_head_one {n : Nat} (a : AffineCode n) (q : QuadraticCode n)
    (c : AffineCode n) :
    maskedWeight (AffineCode.cons a 1) (QuadraticCode.cons q c).eval =
      truthWeight (q.add (QuadraticCode.mulAffine a c)).eval := by
  unfold maskedWeight
  rw [truthWeight_assignment_split]
  simp only [AffineCode.eval_cons, QuadraticCode.eval_cons, zero_mul, one_mul,
    add_zero]
  unfold truthWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simpa only [QuadraticCode.eval_add, QuadraticCode.eval_mulAffine] using
    mask_at_unique_point (q.eval x) (c.eval x) (a.eval x)

private theorem maskedWeight_quad_ge {n : Nat} (a : AffineCode n) (q : QuadraticCode n)
    (h : 0 < maskedWeight a q.eval) : 2 ^ n ≤ 8 * maskedWeight a q.eval := by
  induction q with
  | nil c =>
    simp at ⊢
    omega
  | @cons n q c ih =>
    cases a with
    | cons a d =>
      rcases f2_eq_zero_or_one d with rfl | rfl
      · have hs : maskedWeight (AffineCode.cons a 0) (QuadraticCode.cons q c).eval =
            maskedWeight a q.eval + maskedWeight a (fun x => q.eval x + c.eval x) := by
          unfold maskedWeight
          rw [truthWeight_assignment_split]
          simp
        rw [hs, pow_succ] at ⊢
        by_cases hc : 0 < maskedWeight a c.eval
        · have hb := maskedWeight_affine_ge a c hc
          have hp := maskedWeight_add a q.eval c.eval
          omega
        · have hz := truthWeight_eq_zero_iff.mp (show maskedWeight a c.eval = 0 by omega)
          have he : maskedWeight a (fun x => q.eval x + c.eval x) = maskedWeight a q.eval := by
            unfold maskedWeight
            congr 1
            funext x
            simp only [mul_add, hz x, add_zero]
          rw [hs, he] at h
          have hb := ih a (by omega)
          omega
      · rw [maskedWeight_of_head_one] at h ⊢
        rw [pow_succ]
        -- The same dimension-scaled minimum-distance bound applies after
        -- substituting the unique permitted value of the first variable.
        have hq := truthWeight_ge_scaled (q := q.add (QuadraticCode.mulAffine a c)) (by
          by_contra hn
          push Not at hn
          rw [truthWeight_eq_zero_iff.mpr hn] at h
          omega)
        omega

/-- A quadratic Boolean function of relative weight strictly below 3/8
is the product of two affine forms. Zero is allowed. -/
theorem QuadraticCode.factor_of_weight_lt_three_eighths {n : Nat} (q : QuadraticCode n)
    (h : 8 * truthWeight q.eval < 3 * 2 ^ n) :
    ∃ a b : AffineCode n, ∀ x, q.eval x = a.eval x * b.eval x := by
  induction q with
  | nil c =>
    refine ⟨.nil c, .nil 1, ?_⟩
    simp
  | @cons n q a ih =>
    have hsplit : truthWeight (QuadraticCode.cons q a).eval =
        truthWeight q.eval + truthWeight (fun x => q.eval x + a.eval x) := by
      rw [truthWeight_assignment_split]
      simp
    rw [hsplit, pow_succ] at h
    by_cases ha : a.Nonconstant
    · have hn : 0 < n := by
        by_contra hz
        have hz' : n = 0 := by omega
        subst n
        simpa [AffineCode.Nonconstant] using ha
      have hhalf : 2 * truthWeight a.eval = 2 ^ n := by
        rw [a.weight_nonconstant ha]
        calc
          2 * 2 ^ (n - 1) = 2 ^ (n - 1 + 1) := by rw [pow_succ]; omega
          _ = 2 ^ n := by congr 1; omega
      have hmask : maskedWeight a q.eval = ∑ x, if a.eval x = 0 then truthBit (q.eval x) else 0 := by
        unfold maskedWeight truthWeight
        apply Finset.sum_congr rfl
        intro x _
        rcases f2_eq_zero_or_one (a.eval x) with hx | hx <;> simp [hx, one_add_one_zero, truthBit]
      have hp := truthWeight_pair_identity q.eval a.eval
      rw [← hmask] at hp
      have hz : maskedWeight a q.eval = 0 := by
        by_contra hpos
        have hm := maskedWeight_quad_ge a q (by omega)
        omega
      have hv := truthWeight_eq_zero_iff.mp hz
      have hvanish (x : Fin n → F₂) (hx : a.eval x = 0) : q.eval x = 0 := by
        simpa [hx] using hv x
      obtain ⟨b, hb⟩ := q.factor_of_vanishes ha hvanish
      refine ⟨.cons a 0, .cons b 1, ?_⟩
      intro x
      rw [show x = assignmentCons (x 0) (assignmentTail x) by
        exact ((assignmentEquiv n).symm_apply_apply x).symm]
      simp only [QuadraticCode.eval_cons, AffineCode.eval_cons, mul_zero, add_zero, mul_one, hb]
      ring
    · let x : Fin n → F₂ := fun _ => 0
      rcases f2_eq_zero_or_one (a.eval x) with h0 | h1
      · have ha0 (t : Fin n → F₂) : a.eval t = 0 :=
          (a.eval_eq_of_not_nonconstant ha t x).trans h0
        have hzero : (fun x => q.eval x + a.eval x) = q.eval := by funext x; simp [ha0]
        rw [hzero] at h
        obtain ⟨b, c, hb⟩ := ih (by omega)
        refine ⟨.cons b 0, .cons c 0, ?_⟩
        intro x
        rw [show x = assignmentCons (x 0) (assignmentTail x) by
          exact ((assignmentEquiv n).symm_apply_apply x).symm]
        simp [ha0, hb]
      · have ha1 (t : Fin n → F₂) : a.eval t = 1 :=
          (a.eval_eq_of_not_nonconstant ha t x).trans h1
        have hp := truthWeight_pair_identity q.eval a.eval
        have hfull : truthWeight a.eval = 2 ^ n := by
          simp [truthWeight, ha1, truthBit, Fintype.card_pi, ZMod.card]
        rw [hfull] at hp
        exact False.elim (by omega)

end

end UnrestrictedBooleanMul.N4

#print axioms UnrestrictedBooleanMul.N4.QuadraticCode.factor_of_weight_lt_three_eighths
