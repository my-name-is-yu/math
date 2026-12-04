import Core.ForestSchedule
namespace ForestGrid
open Finset CyclicGrid.HostMarks
variable {a b : ℕ}

/-- Enumerate sign assignments on the listed strips; unused strips default to false. -/
def assignments {V : Type} [DecidableEq V] : List V → List (V → Bool)
  | [] => [fun _=>false]
  | v::vs => (assignments vs).flatMap fun f=>[Function.update f v false,Function.update f v true]

theorem assignments_cover {V : Type} [DecidableEq V] (vs : List V) (s : V → Bool) :
    ∃ f∈assignments vs,∀ v∈vs,f v=s v := by
  induction vs with
  | nil => exact ⟨fun _=>false,by simp [assignments],by simp⟩
  | cons v vs ih =>
    obtain ⟨f,mem,ok⟩:=ih
    refine ⟨Function.update f v (s v),List.mem_flatMap.mpr ⟨f,mem,?_⟩,?_⟩
    · cases s v <;> simp
    · intro u hu
      by_cases e:u=v
      · simp [e]
      · rw [Function.update_of_ne e];exact ok u ((List.mem_cons.mp hu).resolve_left e)

def strips (a b : ℕ) : List (Vertex a b) :=
  (List.finRange a).map Sum.inl ++ (List.finRange b).map Sum.inr
theorem strips_mem (v : Vertex a b) : v∈strips a b := by
  cases v <;> simp [strips]

def fitsDirection (M : Fin a → Fin b → Option Bool) (s : Vertex a b → Bool) : Bool :=
  decide (∀ i j,M i j=none ∨ M i j=some (s (.inl i) ^^ s (.inr j)))
theorem fitsDirection_iff (M : Fin a → Fin b → Option Bool) (s : Vertex a b → Bool) :
    fitsDirection M s=true ↔ Direction M s := by
  unfold fitsDirection;rw [decide_eq_true_eq];constructor
  · intro ok i j d hd;rcases ok i j with h|h <;> simp_all
  · intro ok i j;cases h:M i j with
    | none => simp
    | some d => simp [ok i j d h]
/-- For a fixed grid the orientation can be found once, before reading n or any matrix. -/
def directionFor (M : Fin a → Fin b → Option Bool) : Vertex a b → Bool :=
  ((assignments (strips a b)).find? (fitsDirection M)).getD (fun _=>false)

theorem directionFor_ok (M : Fin a → Fin b → Option Bool)
    (tree : Peel (incidence M) univ) : Direction M (directionFor M) := by
  obtain ⟨s,h⟩:=orientation (incidence_sym (M:=M)) (fun v=>by cases v <;> rfl) tree
  have d:Direction M s:=fun i j e he=>h (.inl i) (mem_univ _) (.inr j) (mem_univ _) e he
  obtain ⟨t,mem,eq⟩:=assignments_cover (strips a b) s
  have e:t=s:=funext (fun v=>eq v (strips_mem v))
  subst t
  cases z:(assignments (strips a b)).find? (fitsDirection M) with
  | none =>
    have := List.find?_eq_none.mp z s mem
    simp [(fitsDirection_iff M s).mpr d] at this
  | some t =>
    have valid:=List.find?_some z
    exact (fitsDirection_iff ..).mp (by simpa [directionFor,z] using valid)
end ForestGrid
