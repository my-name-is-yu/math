import Core.Av321Reduction
namespace Av321Compiler
open Finset Equiv AvoidanceClasses
variable {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)

private def Op.inSet (S : Set R) : Op R → Prop
  | .two _ a b c d => a∈S ∧ b∈S ∧ c∈S ∧ d∈S
  | .diag f => ∀ j, f j∈S

private theorem entry_mem {S : Set R} (h0 : 0∈S) (h1 : 1∈S) (g : Op R)
    (hg : g.inSet S) (i j : ℕ) : g.entry i j∈S := by
  cases g with
  | diag f => simp only [Op.entry]; split <;> first | exact hg i | exact h0
  | two s a b c d =>
    obtain ⟨ha,hb,hc,hd⟩ := hg
    simp only [Op.entry]; split_ifs <;> assumption

/-- No arithmetic on input weights is required to populate the unsigned board. -/
theorem board_mem (S : Set R) (h0 : 0∈S) (h1 : 1∈S) (hn : -1∈S)
    (hA : ∀ i j,A i j∈S) (i j : Index A) : board A i j∈S := by
  have basic (k : ℕ) (g : Op R) (hg : g∈adjacent k) : g.inSet S := by
    simp only [adjacent,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl <;> simp [Op.inSet,h0,h1,hn]
  have gate (g : Op R) (hg : g∈program A) : g.inSet S := by
    simp only [program,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_reverse,List.mem_singleton] at hg
    rcases hg with ((⟨k,_,rfl⟩|rfl)|⟨xy,_,hg⟩)|⟨k,_,rfl⟩
    · simp [Op.inSet,h0,h1]
    · intro s; dsimp only; split <;> first | apply hA | exact h0
    · simp only [exclude,List.mem_append,List.mem_flatMap,List.mem_cons,List.mem_reverse,List.not_mem_nil,or_false] at hg
      rcases hg with (⟨k,_,hk⟩|rfl|rfl)|⟨k,_,hk⟩
      · exact basic k g hk
      · simp [Op.inSet,h0,h1]
      · simp [Op.inSet,h0,h1]
      · exact basic k g hk
    · simp [Op.inSet,h0,h1]
  change keyedEntry _ _ (rk A i) (ck A j) ∈ S
  unfold keyedEntry
  split_ifs with h k
  · exact h1
  · generalize eq : (program A)[ck A j/(n*n+1)]?=opt
    cases opt with
    | none => exact h0
    | some g =>
      have hg := List.mem_of_getElem? eq
      exact entry_mem h0 h1 g (gate g hg) _ _
  · exact h0

/-- Both single-call oracle inputs are ternary on a zero-one source. -/
theorem ternary_targets (bits : ∀ i j, A i j=0 ∨ A i j=1) (i j : Index A) :
    board A i j∈({0,1,-1} : Set R) ∧ twist (board A) i j∈({0,1,-1} : Set R) := by
  have h : board A i j∈({0,1,-1} : Set R) :=
    board_mem A _ (by simp) (by simp) (by simp) (fun i j => by rcases bits i j with h|h <;> simp [h]) _ _
  refine ⟨h,?_⟩
  change (-1:R)^(j.val-i.val)*board A i j∈_
  rcases neg_one_pow_eq_or R (j.val-i.val) with p|p <;> rw [p]
  · simpa using h
  · simp only [neg_one_mul]; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at *
    rcases h with h|h|h <;> simp [h]
/-- An exact, input-independent dimension from the lengths of the physical routes. -/
theorem boardSize_formula :
    boardSize A = (holes n).length +
      (2*(preparation n).length+1+
        ((pairs n).map fun xy => 8*(xy.2-xy.1-1)+2).sum)*(n*n+1) := by
  have routeLen (xs : List ℕ) : (xs.flatMap (adjacent (R:=R))).length=4*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons,adjacent,ih,Nat.mul_succ]
  have exc (x y : ℕ) : (exclude (R:=R) x y).length=8*(y-x-1)+2 := by
    simp only [exclude,List.length_append,routeLen,List.length_reverse,route,List.length_map,
      List.length_range,List.length_cons,List.length_nil]
    omega
  have exs (xs : List (ℕ×ℕ)) :
      (xs.flatMap (fun xy => exclude (R:=R) xy.1 xy.2)).length=
      (xs.map fun xy => 8*(xy.2-xy.1-1)+2).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons,exc,ih]
  simp only [boardSize,program,List.length_append,List.length_map,List.length_reverse,exs,List.length_cons,
    List.length_nil]
  ring
end Av321Compiler
