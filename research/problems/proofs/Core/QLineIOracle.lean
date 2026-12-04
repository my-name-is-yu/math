import Core.QLineSpinSample
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Recovery at one fixed oracle point, I. All queries have binary entries.
The 8th root in the interpolation is postprocessing and is never an oracle point. -/
namespace QLineIOracle
open Finset QLineFourier QLineReduction QLineSpinSample
open Classical
noncomputable section
variable {V : Type} [Fintype V] {m : ℕ}
variable (u v : Fin m → V)

def order (j : ℕ) := (104*m+3)*(Fintype.card V+9*m)+100*m*j

private theorem witness (j : ℕ) :
    ∃ B : Matrix (Fin (order (V:=V) (m:=m) j)) (Fin (order (V:=V) (m:=m) j)) ℂ,
      SparseBinary _ B ∧ Cumulant.D Complex.I (QLineNonroot.precedence _) B =
        Complex.I ^ offset u v * (spinPoly u v).eval ((1+Complex.I)^j) := by
  obtain ⟨N,B,hs,hb,he⟩ := sample u v j
  subst N
  exact ⟨B,hb,he⟩

def board (j : ℕ) := (witness u v j).choose

theorem board_sparse (j : ℕ) : SparseBinary _ (board u v j) :=
  (witness u v j).choose_spec.1

theorem board_eval (j : ℕ) : Cumulant.D Complex.I (QLineNonroot.precedence _) (board u v j) =
    Complex.I ^ offset u v * (spinPoly u v).eval ((1+Complex.I)^j) :=
  (witness u v j).choose_spec.2

def target : ℂ := (IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (n:=4) (by decide)).choose
theorem target_four : target ^ 4 = -1 :=
  (IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (n:=4) (by decide)).choose_spec

theorem oracle_recovery (oracle : (N : ℕ) → Matrix (Fin N) (Fin N) ℂ → ℂ)
    (correct : ∀ j : Fin (25*m+1), oracle _ (board u v j.val) =
      Cumulant.D Complex.I (QLineNonroot.precedence _) (board u v j.val)) :
    (Lagrange.interpolate univ (fun j : Fin (25*m+1) => (1+Complex.I)^j.val)
      (fun j => oracle _ (board u v j.val) / Complex.I^(offset u v))).eval target =
      (32:ℂ)^m * independentCount u v := by
  have h (j : Fin (25*m+1)) :
      (spinPoly u v).eval ((1+Complex.I)^j.val) =
        oracle _ (board u v j.val) / Complex.I^(offset u v) := by
    rw [correct j, board_eval, mul_div_cancel_left₀ _ (pow_ne_zero _ Complex.I_ne_zero)]
  have cap : (spinPoly (R:=ℂ) u v).natDegree ≤ 25*m := by
    simpa only [Fintype.card_fin] using spinPoly_degree (R:=ℂ) u v
  rw [recover (spinPoly u v) cap _ _ (fun _ _ eq => Fin.ext (nodes_I eq)) h]
  simpa only [Fintype.card_fin] using spinPoly_recovery u v target target_four
end
end QLineIOracle
