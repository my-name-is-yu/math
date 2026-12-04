import UniformWire
import Mathlib.Data.Finset.Sort

namespace PermanentMod.Uniform.Ports
open Finset Wire

theorem first_is (n z : ℕ) (p : ℕ→Bool) (hz : z<n) (yes : p z=true)
    (minimal : ∀ i<z,p i=false) : first n p=z := by
  unfold first
  rw [List.headD_eq_head?_getD,List.head?_filter]
  have found : (List.range n).find? p=some z := by
    rw [List.find?_eq_some_iff_getElem]; refine ⟨yes,z,by simpa,by simp,?_⟩
    intro i hi
    simpa using minimal i hi
  rw [found]; rfl

theorem first_miss (n : ℕ) (p : ℕ→Bool) (miss : ∀ i<n,p i=false) : first n p=n := by
  simp [first,List.find?_eq_none.mpr (by simpa using miss : ∀ i ∈ List.range n,¬p i)]

variable {O : Type} [DecidableEq O] {d : ℕ}
def fibre (o : Fin d → O) (v : O) := univ.filter (fun p => o p=v)
def atRank (o : Fin d→O) (v : O) := (fibre o v).orderIsoOfFin rfl
def port (o : Fin d→O) (v : O) (r : Fin (fibre o v).card) : Fin d := (atRank o v r).val
theorem port_owner (o : Fin d→O) (v : O) (r : Fin (fibre o v).card) : o (port o v r)=v :=
  (mem_filter.mp (atRank o v r).property).2
theorem supplies (o : Fin d→O) (v : O) (p : Fin d) (h : o p=v) :
    ∃ i,port o v i=p := by
  obtain ⟨i,eq⟩ := (atRank o v).surjective ⟨p,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact ⟨i,congrArg Subtype.val eq⟩
theorem port_lt (o : Fin d→O) (v : O) (i j : Fin (fibre o v).card) :
    port o v i<port o v j ↔ i<j := (atRank o v).lt_iff_lt

end PermanentMod.Uniform.Ports
