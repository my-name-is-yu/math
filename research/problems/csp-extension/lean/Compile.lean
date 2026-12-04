import Correct
import Counted
import Printed.GroupingEntry
import CountedRecursion.SolverRoom
import CountKSat.Host
import ToTuring.Poly.Basic
import ToTuring.Poly.IsPoly

namespace WeightedCSP.Compile

open Groundwork Groundwork.Prog Input Access Reader Eight.SecNetworks Printed QueryMachines

/-- Bound the size of the four kinds of query and their machine answers,
only where the paper's partial oracle is defined. -/
theorem query_room {g P B : ℕ} {N : Net g} (hN : N.Is P B)
    {q : NetQuery} {a : ℤ} (h : netOracle N q = some a) :
    size q ≤ 10*(g+P+B+1) ∧ size a ≤ B+3 := by
  have len {i : Fin g} {z : Word} (h : z ∈ N.S i) : z.length ≤ P := (hN.len_S _ _ h).le.trans (hN.len_le _)
  rcases q with ⟨i,z⟩ | ⟨i,z⟩ | ⟨⟨i,j⟩,z,t⟩ | ⟨⟨i,j⟩,z,t⟩
  all_goals
    simp only [netOracle] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i hi hm
    obtain rfl := (Option.some.inj h).symm
  · constructor
    · have hl := hm.le.trans (hN.len_le _)
      simp only [size_inl,size_prod,size_bools]
      have := size_nat_le i
      omega
    · split <;> norm_num [size_int]
  · constructor
    · have hl := len hm
      simp only [size_inl,size_inr,size_prod,size_bools]
      have := size_nat_le i
      omega
    · exact (ExplicitCost.size_of_abs_lt (hN.ii_W _ _ hm)).trans (by omega)
  · constructor
    · have hl := len hm.2.1
      have ht := len hm.2.2
      simp only [size_inl,size_inr,size_prod,size_bools]
      have := size_nat_le i
      have := size_nat_le j
      obtain ⟨_,_⟩ := hi
      omega
    · exact (ExplicitCost.size_of_abs_lt (hN.ii_Ψ _ _ (fun e => hm.1 (congrArg Fin.val e)) _ hm.2.1 _ hm.2.2)).trans (by omega)
  · have hn : (⟨i,hi.1⟩ : Fin g) ≠ ⟨j,hi.2⟩ := fun e => hm.1 (congrArg Fin.val e)
    constructor
    · have hl := len hm.2.1
      have ht := (mem_words.mp hm.2.2).le.trans (Printed.c_le hN hn)
      simp only [size_inr,size_prod,size_bools]
      have := size_nat_le i
      have := size_nat_le j
      obtain ⟨_,_⟩ := hi
      omega
    · exact (ExplicitCost.size_of_abs_lt (hN.ii_f _ _ hn _ hm.2.1 _ hm.2.2)).trans (by omega)

def reader := Stepped.ofFun (fun p : (Word × ℕ) × NetQuery => answer p.1.1 p.1.2 p.2)

@[instance_reducible] noncomputable def reader_poly : IsPolyT reader := IsPolyT.ofFun answer_poly

/-- Signed binary output, sign followed by the magnitude in little-endian bits. -/
def output (z : ℤ) : Word := decide (z<0) :: z.natAbs.bits

theorem output_poly : PolyT output := by unfold output; fun_prop

def host (M : Counted.Counter) (prep : Word → (Word × ℕ) × ExplicitCost.GroupingInput) :
    Stepped Word Word := Stepped.mapOut (Stepped.mapIn prep (M.plug reader)) output

theorem host_poly {M : Counted.Counter} (hM : M.PolyTimeSteps)
    {prep : Word → (Word × ℕ) × ExplicitCost.GroupingInput} (hp : PolyT prep) :
    Nonempty (IsPolyT (host M prep)) := by
  obtain ⟨inst⟩ := hM
  let _ := inst
  let _ := reader_poly
  let _ := QueryMachine.plug_isPolyT M reader
  let _ := IsPolyT.mapIn (M := M.plug reader) hp
  exact ⟨IsPolyT.mapOut output_poly⟩

theorem remove_oracle {x : Word} [NeZero (domain x)] {g P B T S : ℕ} (hg : 0<g) (hN : (net x hg).Is P B)
    {M : Counted.Counter} {prep} {inp : ExplicitCost.GroupingInput} {value : ℤ}
    (hi : prep x = ((x,g),inp))
    (hr : M.Within (netOracle (net x hg)) (fun _ => 1) inp T S value) :
    (host M prep).Runs x (3*T) (2*size (x,g) + S + 10*(g+P+B+1)+2) (output value) := by
  obtain ⟨own,L,run,hcost⟩ := hr
  let R := size (x,g) + 10*(g+P+B+1)+1
  have hread (q) (_ : q ∈ L) (a) (h : netOracle (net x hg) q = some a) :
      reader.Runs ((x,g),q) 1 R a := by
    have eq := answers x hg h
    obtain ⟨hq,ha⟩ := query_room hN h
    have rr := Stepped.ofFun_runs (fun p : (Word × ℕ) × NetQuery => answer p.1.1 p.1.2 p.2) ((x,g),q)
    simp only [eq,size_prod] at rr
    exact rr.mono le_rfl (by dsimp only [R]; simp only [size_prod]; omega)
  have r := stPlug _ _ _ _ _ M reader _ (x,g) _ _ S R _ _ (fun _ => 1) run hread
  have clen (L' : List NetQuery) (k : ℕ) : (L'.map (fun _ => k)).sum = L'.length*k := by
    induction L' with
    | nil => simp
    | cons z zs ih => simp [Nat.succ_mul]; omega
  rw [clen] at hcost r
  have rr : (M.plug reader).Runs (prep x) (3*T) (2*size (x,g) + S + 10*(g+P+B+1)+2) value := by
    rw [hi]
    exact r.mono (by omega) (by dsimp only [R]; omega)
  exact Stepped.mapOut_runs (Stepped.mapIn_runs rr)

end WeightedCSP.Compile
