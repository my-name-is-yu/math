import Core.Av321Compiler

namespace Av321Compiler
open Finset Equiv
open Classical
noncomputable section
variable {R : Type*} [CommRing R]
abbrev Mask := Finset ℕ

def flip (i : ℕ) (s : Mask) := s.map (swap i (i+1)).toEmbedding

@[simp] theorem mem_flip (i j : ℕ) (s : Mask) :
    j ∈ flip i s ↔ swap i (i+1) j ∈ s := by
  simp [flip, Finset.mem_map_equiv]

@[simp] theorem flip_flip (i : ℕ) (s : Mask) : flip i (flip i s) = s := by
  ext; simp

theorem flip_same (i : ℕ) (s : Mask) (h : i ∈ s ↔ i+1 ∈ s) : flip i s = s := by
  ext j; rw [mem_flip]
  by_cases a : j=i
  · subst j; simpa using h.symm
  by_cases b : j=i+1
  · subst j; simpa using h
  rw [swap_apply_of_ne_of_ne a b]

def Op.pull (g : Op R) (f : Mask → R) (s : Mask) : R :=
  match g with
  | .diag e => (∏ j ∈ s, e j) * f s
  | .two i a b c d =>
    if i ∈ s then
      if i+1 ∈ s then a*d*f s else a*f s + c*f (flip i s)
    else if i+1 ∈ s then d*f s + b*f (flip i s) else f s

def run : List (Op R) → (Mask → R) → Mask → R
  | [], f => f
  | g::gs, f => g.pull (run gs f)

theorem run_append (p q : List (Op R)) (f : Mask → R) :
    run (p++q) f = run p (run q f) := by induction p <;> simp_all [run]

def phase (i : ℕ) (s : Mask) : R := if i∈s ∧ i+1∈s then -1 else 1

theorem adjacent_action (i : ℕ) (f : Mask → R) (s : Mask) :
    run (adjacent i) f s = phase i s * f (flip i s) := by
  by_cases a : i∈s <;> by_cases b : i+1∈s
  · have h := flip_same i s (iff_of_true a b)
    simp [adjacent,run,Op.pull,phase,a,b,h]
  · simp [adjacent,run,Op.pull,phase,a,b]
  · simp [adjacent,run,Op.pull,phase,a,b]
  · have h := flip_same i s (iff_of_false a b)
    simp [adjacent,run,Op.pull,phase,a,b,h]

theorem block_action (i : ℕ) (f : Mask → R) (s : Mask) :
    run [.two i 0 1 1 0,.two i 0 1 1 0] f s =
      if i∈s ∧ i+1∈s then 0 else f s := by
  by_cases a : i∈s <;> by_cases b : i+1∈s <;> simp [run,Op.pull,a,b]

def travel : List ℕ → Mask → Mask
  | [],s => s
  | i::is,s => travel is (flip i s)

theorem routed_diagonal (is : List ℕ) (f d : Mask → R) (s : Mask) :
    run (is.flatMap adjacent) (fun v => d v * run (is.reverse.flatMap adjacent) f v) s =
      d (travel is s) * f s := by
  induction is generalizing s f with
  | nil => simp [travel,run]
  | cons i is ih =>
    simp only [List.flatMap_cons,List.reverse_cons,List.flatMap_append,
      run_append, adjacent_action, travel]
    rw [ih]
    change phase i s * (d (travel is (flip i s)) * run (adjacent i) f (flip i s)) = _
    rw [adjacent_action,flip_flip]
    by_cases a : i∈s <;> by_cases b : i+1∈s <;> simp [phase,a,b]

theorem travel_take (x l : ℕ) (s : Mask) :
    (x ∈ travel (((List.range l).map (fun j => x+1+j)).reverse) s ↔ x∈s) ∧
    (x+1 ∈ travel (((List.range l).map (fun j => x+1+j)).reverse) s ↔ x+1+l∈s) := by
  induction l generalizing s with
  | zero => simp [travel]
  | succ l ih =>
    simp only [List.range_succ,List.map_append,List.map_singleton,List.reverse_append,
      List.reverse_singleton,List.singleton_append,travel]
    rw [(ih _).1,(ih _).2]
    simp only [mem_flip,swap_apply_left,swap_apply_of_ne_of_ne (show x≠x+1+l by omega) (show x≠x+1+l+1 by omega)]
    simp [Nat.add_assoc]

theorem exclude_action (x y : ℕ) (hxy : x<y) (f : Mask → R) (s : Mask) :
    run (exclude x y) f s = if x∈s ∧ y∈s then 0 else f s := by
  let is := route x y
  let d : Mask → R := fun v => if x∈v ∧ x+1∈v then 0 else 1
  change run ((_ ++ [_,_]) ++ _) _ _ = _
  simp only [List.append_assoc,run_append]
  have hmid (v : Mask) : run [.two x 0 1 1 0,.two x 0 1 1 0]
      (run (is.reverse.flatMap adjacent) f) v = d v * run (is.reverse.flatMap adjacent) f v := by
    rw [block_action]; simp only [d]; split <;> simp
  rw [funext hmid, routed_diagonal]
  simp only [d,route,(travel_take x _ s).1,(travel_take x _ s).2,
    show x+1+(y-x-1)=y by omega]
  split <;> simp

end
end Av321Compiler
