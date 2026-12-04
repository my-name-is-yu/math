import Core.QLineInterpolation

/-! Summing a subdividing spin gives a two-variable independent-set filter.
Neither regularity nor a drawing of the graph is required. -/
namespace QLineRootFilter
open Finset Polynomial QLineFourier QLineReduction
open Classical
noncomputable section
variable {V E K : Type*} [Fintype V] [Fintype E] [Field K]
variable (u v : E → V)

def ends (x : V → Bool) (e : E) := (x (u e)).toNat + (x (v e)).toNat
def oldCount (x : V → Bool) := ∑ e, ends u v x e
def midCount (z : E → Bool) := ∑ e, (z e).toNat
def joined (x : V → Bool) (z : E → Bool) := ∑ e, ends u v x e * (z e).toNat

def Z (w a b : K) :=
  ∑ x : V → Bool, ∑ z : E → Bool,
    w^(joined u v x z) * a^(oldCount u v x) * b^(midCount z)

def oldPoly (w b : K) : K[X] :=
  ∑ x : V → Bool, ∑ z : E → Bool,
    C (w^(joined u v x z) * b^(midCount z)) * X^(oldCount u v x)

def midPoly (w a : K) : K[X] :=
  ∑ x : V → Bool, ∑ z : E → Bool,
    C (w^(joined u v x z) * a^(oldCount u v x)) * X^(midCount z)

theorem old_eval (w a b : K) : (oldPoly u v w b).eval a = Z u v w a b := by
  simp only [oldPoly,Z,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,mul_right_comm]

theorem mid_eval (w a b : K) : (midPoly u v w a).eval b = Z u v w a b := by
  simp only [midPoly,Z,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

theorem old_degree (w b : K) : (oldPoly u v w b).natDegree ≤ 2*Fintype.card E := by
  apply natDegree_sum_le_of_forall_le; intro x _
  apply natDegree_sum_le_of_forall_le; intro z _
  apply (natDegree_C_mul_X_pow_le _ _).trans
  calc
    _ ≤ ∑ _e : E, 2 := sum_le_sum fun e _ => by
      dsimp [ends]; cases x (u e) <;> cases x (v e) <;> decide
    _ = _ := by simp [Nat.mul_comm]

theorem mid_degree (w a : K) : (midPoly u v w a).natDegree ≤ Fintype.card E := by
  apply natDegree_sum_le_of_forall_le; intro x _
  apply natDegree_sum_le_of_forall_le; intro z _
  apply (natDegree_C_mul_X_pow_le _ _).trans
  calc
    _ ≤ ∑ _e : E, 1 := sum_le_sum fun e _ => by cases z e <;> decide
    _ = _ := by simp

theorem local_sum (w a b : K) (h : ℕ) :
    (∑ z : Bool, w^(h*z.toNat) * a^h * b^z.toNat) = a^h*(1+b*w^h) := by
  simp [Fintype.sum_bool]; ring

theorem Z_factor (w a b : K) :
    Z u v w a b = ∑ x : V → Bool, ∏ e, a^(ends u v x e)*(1+b*w^(ends u v x e)) := by
  unfold Z joined oldCount midCount
  simp only [←prod_pow_eq_pow_sum, ←prod_mul_distrib]
  apply sum_congr rfl; intro x _
  rw [←Fintype.prod_sum (fun e (z : Bool) => w^(ends u v x e*z.toNat)*a^(ends u v x e)*b^z.toNat)]
  simp_rw [local_sum]

def factor (w : K) := 1 - (w^2)⁻¹
def oldTarget (w : K) := factor w / (1-w⁻¹)
def midTarget (w : K) := -(w^2)⁻¹

theorem local_filter (w : K) (hw : w ≠ 0) (h1 : w ≠ 1) (x y : Bool) :
    oldTarget w ^ (x.toNat+y.toNat) * (1 + midTarget w*w^(x.toNat+y.toNat)) =
      if x && y then 0 else factor w := by
  have hn : 1-w⁻¹ ≠ 0 := by
    intro h
    have he : w⁻¹ = 1 := (sub_eq_zero.mp h).symm
    exact h1 (inv_eq_one.mp he)
  cases x <;> cases y <;> simp [oldTarget,midTarget,factor] <;> field_simp <;> ring_nf <;> grind

theorem filter_recovery (w : K) (hw : w ≠ 0) (h1 : w ≠ 1) :
    Z u v w (oldTarget w) (midTarget w) = (factor w)^Fintype.card E * independentCount u v := by
  rw [Z_factor]
  simp only [ends, local_filter w hw h1]
  have each (x : V → Bool) :
      (∏ e, (if x (u e) && x (v e) then (0:K) else factor w)) =
        if (∀ e, !(x (u e) && x (v e))=true) then (factor w)^Fintype.card E else 0 := by
    split_ifs with all
    · have h (e : E) : (x (u e) && x (v e)) = false := by
        have ae := all e
        cases hh : (x (u e) && x (v e)) <;> simp_all
      simp [h]
    · push Not at all
      obtain ⟨e,he⟩ := all
      apply prod_eq_zero (mem_univ e)
      cases hh : (x (u e) && x (v e)) <;> simp_all
  simp_rw [each]
  rw [←sum_filter]
  simp [independentCount,mul_comm]

theorem recover_grid (w : K) (hw : w ≠ 0) (h1 : w ≠ 1) (α : K)
    (distinct : Function.Injective (fun j : ℕ => α^j))
    (samples : Fin (2*Fintype.card E+1) → Fin (Fintype.card E+1) → K)
    (ok : ∀ j l, samples j l = Z u v w (α^j.val) (α^l.val)) :
    (Lagrange.interpolate univ (fun j : Fin (2*Fintype.card E+1) => α^j.val)
      (fun j => (Lagrange.interpolate univ (fun l : Fin (Fintype.card E+1) => α^l.val)
        (samples j)).eval (midTarget w))).eval (oldTarget w) =
      (factor w)^Fintype.card E * independentCount u v := by
  have hi {d : ℕ} : Function.Injective (fun j : Fin d => α^j.val) := fun _ _ h => Fin.ext (distinct h)
  rw [recover (oldPoly u v w (midTarget w)) (old_degree ..) _ _ hi]
  · rw [old_eval,filter_recovery u v w hw h1]
  · intro i
    rw [recover (midPoly u v w (α^i.val)) (mid_degree ..) _ _ hi,old_eval,mid_eval]
    intro j; rw [mid_eval,ok]
end
end QLineRootFilter
