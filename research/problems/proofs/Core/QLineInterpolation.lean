import Core.QLineFourier
import Core.Cumulant

namespace QLineReduction
open Finset Polynomial QLineFourier
open Classical
noncomputable section
variable {V E : Type*} [Fintype V] [Fintype E]

def violations (u v : E → V) (x : V → Bool) :=
  (univ.filter (fun e => x (u e) && x (v e))).card

theorem violations_zero (u v : E → V) (x : V → Bool) :
    violations u v x=0 ↔ ∀ e, !(x (u e) && x (v e))=true := by
  simp only [violations, card_eq_zero, filter_eq_empty_iff, mem_univ, forall_const]
  apply forall_congr'; intro e
  cases x (u e) <;> cases x (v e) <;> decide

def badPoly (R : Type*) [CommRing R] (u v : E → V) : R[X] :=
  ∑ x : V → Bool, X^(violations u v x)

theorem badPoly_degree {R : Type*} [CommRing R] (u v : E → V) :
    (badPoly R u v).natDegree ≤ Fintype.card E := by
  apply natDegree_sum_le_of_forall_le
  intro x _
  exact (natDegree_X_pow_le _).trans (card_le_univ _)

theorem badPoly_zero {R : Type*} [CommRing R] (u v : E → V) :
    (badPoly R u v).eval 0 = (independentCount u v : R) := by
  simp only [badPoly,eval_finsetSum,eval_pow,eval_X,zero_pow_eq,violations_zero]
  simp [independentCount,sum_boole]

theorem badPoly_eval {R : Type*} [CommRing R] (u v : E → V) (q : R) (j : ℕ) :
    (badPoly R u v).eval (q^(2*j)) = ∑ x : V → Bool, q^(2*j*violations u v x) := by
  simp only [badPoly,eval_finsetSum,eval_pow,eval_X,pow_mul]

/-- Lagrange recovery at an arbitrary target with exactly D+1 field evaluations. -/
theorem recover {K : Type*} [Field K] {D : ℕ} (p : K[X]) (cap : p.natDegree ≤ D)
    (nodes samples : Fin (D+1) → K) (inj : Function.Injective nodes)
    (values : ∀ j, p.eval (nodes j)=samples j) (t : K) :
    (Lagrange.interpolate univ nodes samples).eval t = p.eval t := by
  have degree : p.degree < ↑(univ : Finset (Fin (D+1))).card :=
    lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (by simpa using Nat.lt_succ_of_le cap))
  rw [← Lagrange.eq_interpolate_of_eval_eq samples inj.injOn degree (fun j _ => values j)]

theorem nonroot_recovery {K : Type*} [Field K] (u v : E → V) (q : K)
    (powers : Function.Injective (fun t : ℕ => q^t))
    (samples : Fin (Fintype.card E+1) → K)
    (values : ∀ j, samples j = ∑ x : V → Bool, q^(2*j.val*violations u v x)) :
    (Lagrange.interpolate univ (fun j : Fin (Fintype.card E+1) => q^(2*j.val)) samples).eval 0 =
      (independentCount u v : K) := by
  rw [recover (badPoly K u v) (badPoly_degree u v) _ samples
    (fun a b h => Fin.ext (by have := powers h; omega))
    (fun j => (badPoly_eval u v q j).trans (values j).symm),badPoly_zero]

theorem nodes_I : Function.Injective (fun j : ℕ => (1+Complex.I)^j) := by
  intro a b eq
  have h := congrArg Complex.normSq eq
  have base : Complex.normSq (1+Complex.I)=2 := by norm_num [Complex.normSq_apply]
  simp only [map_pow,base] at h
  exact (pow_right_strictMono₀ (show (1:ℝ)<2 by norm_num)).injective h

theorem fourth_root_recovery (u v : E → V) (t : ℂ) (ht : t^4= -1)
    (samples : Fin (25*Fintype.card E+1) → ℂ)
    (values : ∀ j, (spinPoly u v).eval ((1+Complex.I)^j.val)=samples j) :
    (Lagrange.interpolate univ (fun j : Fin (25*Fintype.card E+1) => (1+Complex.I)^j.val) samples).eval t =
      32^Fintype.card E * (independentCount u v : ℂ) := by
  exact (recover (spinPoly u v) (spinPoly_degree u v) _ samples (fun a b h => Fin.ext (nodes_I h)) values t).trans (spinPoly_recovery u v t ht)

end
end QLineReduction
