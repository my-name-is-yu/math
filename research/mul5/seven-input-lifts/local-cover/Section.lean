import Flatten

namespace SevenInputLifts.Semantic

def lift {n} (f : Fn n) : Fn (n+1) := fun x => f x.2
def coordinate {n : Nat} : Fn (n+1) := fun x => x.1

private theorem affine_lift {n} {f : Fn n} (h : Affine f) : Affine (lift f) := by
  rintro ⟨_,u⟩ ⟨_,x⟩; exact h u x

private theorem affine_coordinate {n} : Affine (@coordinate n) := by
  rintro ⟨u,_⟩ ⟨x,_⟩
  change ((x ^^ u) ^^ x) = ((false ^^ u) ^^ false)
  cases u <;> cases x <;> rfl

private theorem wire_lift {n} {gs : List (Fn n)} {f} (h : Available gs f) :
    Available (gs.map lift) (lift f) := by
  induction h with
  | affine a => exact .affine (affine_lift a)
  | gate hm => exact .gate (List.mem_map_of_mem hm)
  | add _ _ ih jh => exact .add ih jh

private theorem circuit_lift {n} {gs : List (Fn n)} (h : Circuit true gs) :
    Circuit true (gs.map lift) := by
  induction h with
  | empty => exact .empty
  | step _ hp hq aff ih =>
    exact .step ih (wire_lift hp) (wire_lift hq) (fun _ => ⟨affine_lift (aff rfl).1,affine_lift (aff rfl).2⟩)

private theorem weaken {n} {gs : List (Fn n)} {f} (h : Available gs f) (g) :
    Available (g :: gs) f := by
  induction h with
  | affine a => exact .affine a
  | gate m => exact .gate (List.mem_cons_of_mem _ m)
  | add _ _ ih jh => exact .add ih jh

private theorem affine_selected {n} (b : Bool) : Affine (fun x : Cube (n+1) => b && coordinate x) := by
  cases b
  · intro u x; simp [delta]
  · simpa using (@affine_coordinate n)

private theorem combine (on off slope column constantBit : Bool)
    (h : (on ^^ off) = ((column && slope) ^^ constantBit)) (z : Bool) :
    (if z then on else off) = ((off ^^ (column && (z && slope))) ^^ (constantBit && z)) := by
  decide +revert

/-- If all directional slopes are multiples of a single affine function up to
constants, any flat realization on the section extends using one more AND. -/
theorem extend_rank_one {n} {I : Type} (target : I → Fn (n+1)) (l : Fn n) (hl : Affine l)
    (col offset : I → Bool)
    (slope : ∀ i x, (target i (true,x) ^^ target i (false,x)) = ((col i && l x) ^^ offset i))
    (gs : List (Fn n)) (built : Circuit true gs)
    (slice : ∀ i, Available gs (fun x => target i (false,x))) :
    ∃ hs, Circuit true hs ∧ hs.length = gs.length + 1 ∧ ∀ i, Available hs (target i) := by
  let gate := prod coordinate (lift l)
  let hs := gate :: gs.map lift
  refine ⟨hs,.step (circuit_lift built) (.affine affine_coordinate) (.affine (affine_lift hl))
    (fun _ => ⟨affine_coordinate,affine_lift hl⟩),by simp [hs],?_⟩
  intro i
  have first := weaken (wire_lift (slice i)) gate
  have selected : Available hs (fun x => col i && gate x) := by
    cases h : col i
    · apply Available.affine; intro u x; simp [delta]
    · simpa using (Available.gate (gates := hs) (f := gate) List.mem_cons_self)
  have final := Available.add (Available.add first selected) (Available.affine (affine_selected (n := n) (offset i)))
  apply Eq.mp (congrArg (Available hs) ?_) final
  funext ⟨z,x⟩
  have h := combine _ _ _ _ _ (slope i x) z
  cases z <;> exact h.symm

/-- In an output basis whose first two forms have this transverse vector in
their polar radicals, only the third difference can depend on the slice input. -/
theorem extend_two_radicals {n} (target : Fin 3 → Fn (n+1)) (gs : List (Fn n))
    (built : Circuit true gs) (slice : ∀ i, Available gs (fun x => target i (false,x)))
    (radicals : ∀ i : Fin 3, i ≠ 2 → ∀ x,
      (target i (true,x) ^^ target i (false,x)) =
        (target i (true,origin n) ^^ target i (false,origin n)))
    (affineDifference : Affine (fun x => target 2 (true,x) ^^ target 2 (false,x))) :
    ∃ hs, Circuit true hs ∧ hs.length = gs.length + 1 ∧ ∀ i, Available hs (target i) := by
  let col (i : Fin 3) := decide (i = 2)
  let offset (i : Fin 3) := if i = 2 then false else
    (target i (true,origin n) ^^ target i (false,origin n))
  apply extend_rank_one target _ affineDifference col offset _ gs built slice
  intro i x
  by_cases h : i = 2
  · subst i; simp [col,offset]
  · simpa [col,offset,h] using radicals i h x

#print axioms extend_rank_one
#print axioms extend_two_radicals
end SevenInputLifts.Semantic
