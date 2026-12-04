import Core.QLineRootFilter
import Core.QLineLeaf

/-! Subdivide every original edge once, then add independent leaf spins for the
two interpolation indices. All oracle boards have support degree at most two. -/
namespace QLineOtherRoots
open Finset QLineRootFilter
open Classical
noncomputable section
variable {V : Type} [Fintype V] {m : ℕ}
abbrev SpinV (V : Type) (m : ℕ) := V ⊕ Fin m
abbrev Ends (m : ℕ) := Fin m ⊕ Fin m
abbrev Pins (m j l : ℕ) := (Ends m × Fin j) ⊕ (Fin m × Fin l)
private def leftAux (u v : Fin m → V) : Ends m → SpinV V m :=
  Sum.elim (fun e => .inl (u e)) (fun e => .inl (v e))
private def rightAux : Ends m → SpinV V m := Sum.elim Sum.inr Sum.inr

def left (u v : Fin m → V) := leftAux u v ∘ (Fintype.equivFin (Ends m)).symm
def right (V : Type) (m : ℕ) := rightAux (V:=V) ∘ (Fintype.equivFin (Ends m)).symm

private def pinAux (u v : Fin m → V) (j l : ℕ) : Pins m j l → SpinV V m :=
  Sum.elim (fun ei => leftAux u v ei.1) (fun ei => .inr ei.1)
def pins (u v : Fin m → V) (j l : ℕ) := pinAux u v j l ∘ (Fintype.equivFin (Pins m j l)).symm

theorem pin_count (j l : ℕ) : Fintype.card (Pins m j l) = (2*m)*j+m*l := by
  simp [Pins,Ends,two_mul]

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 6000 in
theorem normalized (u v : Fin m → V) (j l : ℕ) (q : ℂ) (hq : q ≠ 0) :
    QLineLeaf.normalized (left u v) (right V m) (pins u v j l) q =
      Z u v (q^2) (QLineLeaf.activity q ^ j) (QLineLeaf.activity q ^ l) := by
  classical
  rw [QLineLeaf.normalized_eq _ _ _ _ hq]
  let enc := Equiv.sumArrowEquivProdArrow V (Fin m) Bool
  let F (x : SpinV V m → Bool) :=
    (q^2) ^ QLineReduction.violations (left u v) (right V m) x *
      QLineLeaf.activity q ^ (∑ i, (x (pins u v j l i)).toNat)
  trans ∑ pair : (V → Bool) × (Fin m → Bool), F (enc.symm pair)
  · apply Finset.sum_equiv enc
    · intro _; simp
    · intro x _; simp [F]
  rw [Fintype.sum_prod_type]
  unfold Z
  apply Finset.sum_congr (Finset.ext (fun _ => by simp)); intro x _
  apply Finset.sum_congr (Finset.ext (fun _ => by simp)); intro z _
  have vi : QLineReduction.violations (left u v) (right V m) (Sum.elim x z) = joined u v x z := by
    simp only [QLineReduction.violations,card_eq_sum_ones,sum_filter]
    rw [←(Fintype.equivFin (Ends m)).sum_comp]
    simp only [left,right,Function.comp_apply,Equiv.symm_apply_apply,Fintype.sum_sum_type,
      leftAux,rightAux,Sum.elim_inl,Sum.elim_inr,joined,ends,←sum_add_distrib]
    apply Fintype.sum_congr; intro e
    have b (a b c : Bool) : ((if a && c then 1 else 0) + (if b && c then 1 else 0)) =
        (a.toNat+b.toNat)*c.toNat := by cases a <;> cases b <;> cases c <;> decide
    exact b _ _ _
  have pi : (∑ i, ((Sum.elim x z) (pins u v j l i)).toNat) =
      oldCount u v x*j+midCount z*l := by
    rw [←(Fintype.equivFin (Pins m j l)).sum_comp]
    simp only [pins,Function.comp_apply,Equiv.symm_apply_apply,Fintype.sum_sum_type,
      pinAux,Sum.elim_inl,Sum.elim_inr,Fintype.sum_prod_type,leftAux,
      Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,oldCount,midCount,ends,
      sum_add_distrib,sum_mul]
    simp only [←Finset.mul_sum,←Finset.sum_mul]
    simp only [Nat.cast_id,Nat.mul_comm]
    ring
  change (q^2)^(QLineReduction.violations _ _ (Sum.elim x z)) *
    QLineLeaf.activity q^(∑ i, ((Sum.elim x z) (pins u v j l i)).toNat) = _
  rw [vi,pi,pow_add]
  simp [←pow_mul,Nat.mul_comm,mul_assoc]

theorem distinct_activity (q : ℂ) {d : ℕ} (hd : d ≠ 0) (hq : q^d=1)
    (hplus : q^2 ≠ 1) (hminus : q^2 ≠ -1) :
    Function.Injective (fun j : ℕ => QLineLeaf.activity q^j) := by
  let w := q^2
  have hw : Complex.normSq w = 1 := by
    apply (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg _) hd).mp
    rw [←map_pow]
    have e : w^d=1 := by dsimp [w]; rw [←pow_mul,Nat.mul_comm,pow_mul,hq,one_pow]
    rw [e,map_one]
  have re : w.re < 1 := by
    by_contra! h
    rw [Complex.normSq_apply] at hw
    have hr : w.re=1 := by nlinarith [sq_nonneg w.im,sq_nonneg (w.re-1)]
    have him : w.im=0 := by nlinarith [sq_nonneg w.im]
    exact hplus (Complex.ext (by simpa using hr) (by simpa using him))
  have pos : 0 < Complex.normSq (QLineLeaf.activity q) := by
    apply Complex.normSq_pos.mpr
    dsimp [QLineLeaf.activity]
    intro he
    have h : 1+q^2 = 0 := (div_eq_zero_iff.mp he).resolve_right (by norm_num)
    exact hminus (by linear_combination h)
  have lt : Complex.normSq (QLineLeaf.activity q)<1 := by
    change Complex.normSq ((1+w)/2)<1
    rw [map_div₀]
    norm_num [Complex.normSq_apply] at hw ⊢
    nlinarith
  intro a b e
  apply (pow_right_strictAnti₀ pos lt).injective
  simpa using congrArg Complex.normSq e

theorem oracle_recovery (u v : Fin m → V) (q : ℂ) {d : ℕ}
    (hd : d≠0) (hqd : q^d=1) (hq : q≠0) (hplus : q^2≠1) (hminus : q^2≠-1) :
    (Lagrange.interpolate univ (fun j : Fin (2*Fintype.card (Fin m)+1) => QLineLeaf.activity q ^ j.val)
      (fun j => (Lagrange.interpolate univ (fun l : Fin (Fintype.card (Fin m)+1) => QLineLeaf.activity q ^ l.val)
        (fun l => QLineLeaf.normalized (left u v) (right V m) (pins u v j.val l.val) q)).eval
        (midTarget (q^2)))).eval (oldTarget (q^2)) =
      factor (q^2)^m * QLineFourier.independentCount u v := by
  simpa only [Fintype.card_fin] using recover_grid u v (q^2) (pow_ne_zero _ hq) hplus
    (QLineLeaf.activity q) (distinct_activity q hd hqd hplus hminus)
    (fun j l => QLineLeaf.normalized (left u v) (right V m) (pins u v j.val l.val) q)
    (fun j l => normalized u v j.val l.val q hq)
end
end QLineOtherRoots
