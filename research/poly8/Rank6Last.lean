import Init

namespace Rank6Last

def left : List Nat := [1, 2, 11, 13, 14, 21, 28, 29, 32, 36, 39, 46, 48, 52, 55, 63]
def other : List Nat := [1, 3, 9, 11, 14, 16, 28, 29, 32, 42, 44, 46, 52, 57, 59, 63]

def active (form argument : Nat) : Bool :=
  (List.range 6).foldl (fun parity i => parity ^^ (form.testBit i && argument.testBit i)) false

def productMask (a b : Nat) : Nat :=
  (List.range 6).foldl (fun p i => if b.testBit i then p ^^^ (a <<< i) else p) 0

def tightSpaces (profile : List Nat) : List (Nat × List Nat) :=
  ((List.range 63).map (· + 1) |>.filter
    (fun a => (profile.filter (fun u => active u a)).length == 6)).map
      (fun a => (a, (List.range 63).map (fun b => productMask a (b+1))))

def allowed (tight : List (Nat × List Nat)) (form : Nat) : List Nat :=
  match tight.filter (fun entry => active form entry.1) with
  | [] => (List.range 2047).map (· + 1)
  | entry :: rest => entry.2.filter (fun w => rest.all (fun e => e.2.contains w))

def noContribution (p q : List Nat) : Bool :=
  let xForms := (p.filter (fun u => u.testBit 1)).map (allowed (tightSpaces p))
  let constantForms := (q.filter (fun v => v.testBit 0)).map (allowed (tightSpaces q))
  xForms.all fun fromLeft =>
    constantForms.all fun fromRight =>
      fromLeft.all (fun w => !(w.testBit 1 && fromRight.contains w))

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem orientation0_checked : noContribution left left = true := by decide
theorem orientation1_checked : noContribution left other = true := by decide

theorem no_coefficient (p q : List Nat) (check : noContribution p q = true)
    {u v w : Nat} (hu : u ∈ p) (hv : v ∈ q)
    (hx : u.testBit 1 = true) (hconstant : v.testBit 0 = true)
    (hwleft : w ∈ allowed (tightSpaces p) u) (hwright : w ∈ allowed (tightSpaces q) v) :
    w.testBit 1 = false := by
  unfold noContribution at check
  have uFound : allowed (tightSpaces p) u ∈
      (p.filter (fun u => u.testBit 1)).map (allowed (tightSpaces p)) :=
    List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, hx⟩, rfl⟩
  have vFound : allowed (tightSpaces q) v ∈
      (q.filter (fun v => v.testBit 0)).map (allowed (tightSpaces q)) :=
    List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, hconstant⟩, rfl⟩
  have right := List.all_eq_true.mp (List.all_eq_true.mp check _ uFound) _ vFound
  have hw := List.all_eq_true.mp right _ hwleft
  simpa [hwright] using hw

theorem allowed_of_tight (tight : List (Nat × List Nat)) (u w : Nat)
    (positive : 0 < w) (within : w ≤ 2047)
    (all_spaces : ∀ e ∈ tight, active u e.1 = true → w ∈ e.2) :
    w ∈ allowed tight u := by
  unfold allowed
  cases h : tight.filter (fun e => active u e.1) with
  | nil =>
    apply List.mem_map.mpr
    exact ⟨w-1, List.mem_range.mpr (by omega), by omega⟩
  | cons head tail =>
    have present (e : Nat × List Nat) (mem : e ∈ head :: tail) : w ∈ e.2 := by
      have in_filter : e ∈ tight.filter (fun e => active u e.1) := by
        rwa [h]
      have good := List.mem_filter.mp in_filter
      exact all_spaces e good.1 good.2
    exact List.mem_filter.mpr ⟨present head (by simp), List.all_eq_true.mpr (fun e he =>
      List.contains_iff_mem.mpr (present e (List.mem_cons_of_mem head he)))⟩

end Rank6Last

#print axioms Rank6Last.orientation0_checked
#print axioms Rank6Last.orientation1_checked
#print axioms Rank6Last.no_coefficient
#print axioms Rank6Last.allowed_of_tight
