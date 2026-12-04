import Blocks
import CountedInstance.Main
import CountedToPadded.Pick
import ExplicitCost.GroupingLemma
import ExplicitCost.GroupingPoly

namespace WeightedCSP
namespace Counted

open Groundwork Groundwork.Prog Eight.SecNetworks Printed QueryMachines ExplicitCost

abbrev Solver := QueryMachine TableQuery ℤ CliqueInput ℤ
abbrev Counter := QueryMachine NetQuery ℤ GroupingInput ℤ

/-- Return the index of K when K is on the counted recursion's schedule. -/
def indexArg (pick : List Unit → List Unit) (i : CliqueInput) : CliqueInput := (pick i.1, i.2)

theorem index_reader {K : ℕ → ℕ} {e : ℕ → ℝ} {C₀ : ℕ} {kf}
    (hL : CliqueLevels.Levels K e C₀) (hk : CliqueLevels.ComputesLevels K kf) :
    ∃ pick : List Unit → List Unit, PolyT pick ∧ ∀ l, pick (unary (K l)) = unary l := by
  let sel := Bridge.pickOf kf (K 0)
  obtain ⟨hp, hs⟩ := Bridge.pickOfFacts K e C₀ kf hL hk
  refine ⟨fun b => (sel b).1, ?_, ?_⟩
  · change PolyT fun b => (Bridge.pickOf kf (K 0) b).1
    fun_prop
  · intro l
    let b := unary (K l)
    have hb : b.length = K l := List.length_replicate
    have hm : StrictMono K := strictMono_nat_of_lt_succ hL.K_lt
    obtain ⟨_, lo, hi⟩ := hs b
    rw [hb] at lo hi
    have le₁ := hm.le_iff_le.mp (lo (hm.monotone (Nat.zero_le l)))
    have lt₂ := hm.lt_iff_lt.mp hi
    have eq : (sel b).1.length = l := by dsimp [sel]; omega
    exact (Bridge.Proof.eq_unary _).trans (congrArg unary eq)

noncomputable def width (K g P U : ℕ) := AppRunningTime.Lof K g (((1:ℕ):ℝ) / ((2*K : ℕ) : ℝ)) P U
def bits := AppRunningTime.B'of
noncomputable def budget (e : ℝ) (K C₀ g P B U : ℕ) : ℕ :=
  ⌊CliqueLevels.bound e K C₀ (width K g P U) (bits K g P B)⌋₊

/-- The same machine and the same constants for every level and every network. -/
def RunsAt (M : Counter) (K : ℕ) (e : ℝ) (C₀ C₁ : ℕ)
    {g : ℕ} (N : Net g) (P B τ : ℕ) (value : ℤ) : Prop :=
  let H := budget e K C₀ g P B N.U
  ∃ T : ℕ, M.Within (netOracle N) (fun _ => τ) (groupingInput 1 (2*K) K N P B) T
    (H + (g*(P+B) + size ((1 : ℕ),2*K))^C₁) value ∧
    (T : ℝ) ≤ ((K:ℝ)^g + H * (2:ℝ)^(2*(g:ℝ)*P/K) * τ) * ((g:ℝ)*(P+B))^C₁

theorem compose {K : ℕ → ℕ} {e : ℕ → ℝ} {C₀ : ℕ} {E : Solver} {pick}
    (hE : E.PolyTimeSteps) (sol : CliqueLevels.Solves E K e C₀)
    (hK : ∀ l, 2 ≤ K l) (hp : PolyT pick) (hread : ∀ l, pick (unary (K l)) = unary l) :
    ∃ C₁ : ℕ, (groupingData E (indexArg pick)).PolyTimeSteps ∧
      ∀ (l g : ℕ) (N : Net g) (P B τ : ℕ), g = 3*(K l)^8 → N.Is P B → 1 ≤ τ →
      RunsAt (groupingData E (indexArg pick)) (K l) (e l) C₀ C₁ N P B τ N.value := by
  obtain ⟨C₁, hc⟩ := groupingExplicit
  refine ⟨C₁, groupingPoly.2 _ E _ hE (by unfold indexArg; fun_prop), ?_⟩
  intro l g N P B τ hg hN hτ
  have hk₂ := hK l
  have hk₀ : 0 < K l := by omega
  have hg₂ : 2 ≤ g := by rw [hg]; have := Nat.one_le_pow 8 _ hk₀; omega
  have twoK : 1 ≤ 2*K l := by omega
  have hcases : AppRunningTime.Cases (K l) g (((1:ℕ):ℝ)/(↑(2*K l : ℕ):ℝ)) P N.c :=
    Or.inl ⟨hg, by push_cast; rfl⟩
  let L := width (K l) g P N.U
  let B' := bits (K l) g P B
  let H := budget (e l) (K l) C₀ g P B N.U
  have hL : 1 ≤ L := by
    have hp₀ := hN.P_pos
    change 0 < ⌈_⌉₊
    apply Nat.ceil_pos.mpr
    have : (0:ℝ) < g := by exact_mod_cast (by omega : 0 < g)
    have : (0:ℝ) < P := by exact_mod_cast hp₀
    positivity
  have hB : 1 ≤ B' := by
    change 1 ≤ _ + g^2*B
    have := Nat.mul_pos (pow_pos (by omega : 0 < g) 2) hN.B_pos
    exact Nat.le_trans this (Nat.le_add_left _ _)
  apply hc _ E (indexArg pick) 1 (2*K l) (K l) g N P B τ H H hk₂ hg₂ (by decide) twoK hN hτ hcases
  intro W hW
  obtain ⟨t,s,run,ht,hs⟩ := sol l L B' W hL hB hW
  change E.Within _ _ (pick (unary (K l)), unary L, unary B') H H _
  rw [hread]
  exact run.mono (Nat.le_floor ht) (Nat.le_floor hs)

end Counted
end WeightedCSP
