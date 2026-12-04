import PermanentExecution

noncomputable section
namespace PermanentMod.Program
open WeightedCSP WeightedCSP.Input Groundwork Layout Scalar Jobs Finset

theorem finish_correct {N : ℕ} (A : Square N ℤ) (k : ℕ) :
    finish (source A k, ∑ b ∈ range (num (source A k)),weight (source A k,b)*valueAt A k b) = output k A := by
  dsimp only [finish,output]
  rw [n_source,prec_source]
  rcases N with _|N
  · simp [Matrix.permanent]
    apply congrArg (toWord k)
    exact congrArg Int.toNat (Int.natCast_emod 1 (2^k))
  rcases N with _|N
  · simp only [if_neg (by decide : (1:ℕ)≠0)]
    have inp := read_input A k (0:Fin 1) (0:Fin 1)
    simpa [Matrix.permanent] using congrArg (Groundwork.toWord k) inp
  · have H := sum_correct A k (by omega)
    have eq := (ZMod.intCast_eq_intCast_iff' ..).mp H
    simp only [if_neg (by omega : N+2≠0),if_neg (by omega : N+2≠1)]
    rw [m_source]
    apply congrArg (Groundwork.toWord k)
    rw [←residue_per A k,←decode (residues A k) k]
    rw [←eq,←umod_eq _ (modulus_pos _ _)]
    rw [←Int.natCast_ediv,Int.toNat_natCast]

end PermanentMod.Program
