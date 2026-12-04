import Core.Av321Circuit
namespace Av321Compiler
open Finset
open Classical
noncomputable section
variable {R : Type*} [CommRing R]

def Op.adj : Op R → Op R
  | .two i a b c d => .two i a c b d
  | .diag e => .diag e

def delta (x y : Mask) : R := if x=y then 1 else 0

theorem delta_symm (x y : Mask) : delta (R:=R) x y = delta y x := by simp [delta,eq_comm]

theorem Op.pull_add (g : Op R) (f h : Mask → R) :
    g.pull (fun x => f x+h x) = fun x => g.pull f x+g.pull h x := by
  funext s
  cases g with
  | diag => simp [Op.pull,mul_add]
  | two i => by_cases a : i∈s <;> by_cases b : i+1∈s <;> simp [Op.pull,a,b] <;> ring

theorem Op.pull_scale (g : Op R) (a : R) (f : Mask → R) :
    g.pull (fun x => a*f x) = fun x => a*g.pull f x := by
  funext s
  cases g with
  | diag => simp [Op.pull]; ring
  | two i => by_cases p : i∈s <;> by_cases q : i+1∈s <;> simp [Op.pull,p,q] <;> ring

theorem run_add (p : List (Op R)) (f h : Mask → R) :
    run p (fun x => f x+h x) = fun x => run p f x + run p h x := by
  induction p with
  | nil => rfl
  | cons g gs ih => simp only [run,ih,Op.pull_add]

theorem run_scale (p : List (Op R)) (a : R) (f : Mask → R) :
    run p (fun x => a*f x) = fun x => a*run p f x := by
  induction p with
  | nil => rfl
  | cons g gs ih => simp only [run,ih,Op.pull_scale]

theorem Op.adj_entry (g : Op R) (x y : Mask) :
    g.adj.pull (delta x) y = g.pull (delta y) x := by
  cases g with
  | diag e =>
    by_cases h : x=y <;> simp_all [Op.adj,Op.pull,delta,eq_comm]
  | two i a b c d =>
    by_cases eq : x=y
    · subst y; by_cases h : i∈x <;> by_cases k : i+1∈x
      all_goals simp [Op.adj,Op.pull,delta,h,k]
      all_goals have ne : x ≠ flip i x := by
                  intro hh; have hi := Finset.ext_iff.mp hh i; simpa only [mem_flip,Equiv.swap_apply_left,h,k,iff_false,iff_true,not_true_eq_false] using hi
      all_goals simp [ne]
    by_cases sw : x=flip i y
    · subst x
      have ne : y≠flip i y := Ne.symm eq
      by_cases h : i∈y <;> by_cases k : i+1∈y <;> simp [Op.adj,Op.pull,delta,h,k,eq,ne]
    · have ns : y ≠ flip i x := by
             intro h; apply sw; rw [h,flip_flip]
      by_cases h : i∈y <;> by_cases k : i+1∈y <;>
        by_cases u : i∈x <;> by_cases v : i+1∈x <;>
          simp [Op.adj,Op.pull,delta,h,k,u,v,eq,Ne.symm eq,sw,ns]

theorem move_entry (p : List (Op R)) (g : Op R) (x y : Mask) :
    run p (fun v => g.pull (delta v) x) y = g.pull (fun u => run p (delta u) y) x := by
  have hδ (u : Mask) : (fun v => delta (R:=R) v u) = delta u := funext fun v => delta_symm v u
  cases g with
  | diag e => simp only [Op.pull,run_scale,hδ]
  | two i a b c d =>
    by_cases h : i∈x <;> by_cases k : i+1∈x <;>
      simp only [Op.pull,h,k,if_true,if_false,run_add,run_scale,hδ]

theorem reverse_entry (p : List (Op R)) (x y : Mask) :
    run (p.reverse.map Op.adj) (delta x) y = run p (delta y) x := by
  induction p generalizing x y with
  | nil => exact delta_symm x y
  | cons g gs ih =>
    simp only [List.reverse_cons,List.map_append,List.map_singleton,run_append]
    change run _ (g.adj.pull (delta x)) y = _
    rw [show g.adj.pull (delta x) = fun v => g.pull (delta v) x by funext v; exact g.adj_entry x v,
      move_entry]
    simp_rw [ih]
    rfl
end
end Av321Compiler
