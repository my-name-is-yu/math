import PermanentFinish
import PermanentBudget

noncomputable section
namespace PermanentMod.Program
open WeightedCSP Groundwork Turing Layout Finset
variable {N : ℕ}
def bounded (A : Square N ℤ) (k : ℕ) : Square N (Fin (2^k)) :=
  Matrix.of fun i j => ⟨((A i j)%(2:ℤ)^k).toNat, (Int.toNat_lt (Int.emod_nonneg _ (by positivity))).2
    (by exact_mod_cast Int.emod_lt_of_pos (A i j) (by positivity : (0:ℤ)<2^k))⟩
def integer {k : ℕ} (X : Square N (Fin (2^k))) : Square N ℤ := X.map (fun j => (j.val:ℤ))
theorem canonical (A : Square N ℤ) (k : ℕ) : integer (bounded A k)=residues A k := rfl

theorem same_input (A : Square N ℤ) (k : ℕ) : input k (residues A k)=input k A := by
  unfold input
  congr 2
  apply congrArg List.ofFn
  funext p
  simp [Encode.paired,residues,Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity : (2:ℤ)^k≠0))]
theorem same_output (A : Square N ℤ) (k : ℕ) : output k (residues A k)=output k A := by
  rw [output,output,residue_per]
/-- Finite maximum over residue matrices, even when the input matrix has arbitrary integer lifts. -/
theorem small_budget (k : ℕ) (M : TM2ComputableAux Bool Bool)
    (run : ∀ {N} (A : Square N ℤ), ∃ t,Wrap.Outputs M (input k A) (output k A) t) :
    ∃ f : ℕ, ∀ {N} (A : Square N ℤ), N<threshold k → ∃ t≤f,Wrap.Outputs M (input k A) (output k A) t := by
  classical
  let I := (n : Fin (threshold k)) × Square n.val (Fin (2^k))
  let T (p : I) := (run (integer p.2)).choose
  refine ⟨∑ p : I,T p,?_⟩
  intro N A hn
  let p : I := ⟨⟨N,hn⟩,bounded A k⟩
  refine ⟨T p,single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ p),?_⟩
  have r := (run (integer (bounded A k))).choose_spec
  change Wrap.Outputs M _ _ (T p) at r
  rwa [canonical,same_input,same_output] at r
end PermanentMod.Program
