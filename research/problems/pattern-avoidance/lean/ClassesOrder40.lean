import ClassesRails40
import Mathlib.Data.Finset.Sort
namespace PermanentMod.Event40.Schedule

variable {v m : ℕ} (s : Schedule v m)
def axis : Bool → ℕ → ℕ | true => rowAxis | false => colAxis
abbrev zeroBit : Fin v → Bool := fun _ => false

private theorem axis_toggle (r : Bool) (a : Fin v) (i : Fin (s.len a)) :
    let j := if r then rm i else cm (s.len a) i
    axis r (8*s.first a+j)=axis r (8*s.first a+i.val) := by
  have hi := i.isLt; have le := s.span a
  unfold len at *; cases r <;> dsimp [axis,rowAxis,colAxis,rm,cm] <;> split_ifs <;> omega

private theorem bit_toggle (r : Bool) (x : Fin v → Bool) (a : Fin v) (i : Fin (s.len a))
    (hx : x a=true) :
    let j := if r then rm i else cm (s.len a) i
    let ax := axis r (8*s.first a+i.val)
    s.wire zeroBit a (8*s.first a+j) ax = s.wire x a (8*s.first a+i.val) ax := by
  have hi := i.isLt; have le := s.span a
  unfold len at *
  cases r <;> dsimp [axis,rowAxis,colAxis,rm,cm,wire,digit,zeroBit,hx] <;>
    split_ifs <;> simp_all
  all_goals by_cases z : (8*s.first a+i.val)%2=1 <;> simp [z] <;>
    have bound := i.isLt <;> omega

theorem coord_shift (r : Bool) (x : Fin v → Bool) (p : s.Slot) :
    s.coord zeroBit (axis r) (s.shift r x p) = s.coord x (axis r) p := by
  rcases p with ⟨a,i⟩|t
  · cases hx : x a with
    | false =>
      cases r <;> simp [shift,move,hx,coord,time,off,wire,digit,zeroBit]
    | true =>
      have h1 := s.axis_toggle r a i
      have h2 := s.bit_toggle r x a i hx
      cases r <;> simp only [Bool.true_eq_false,Bool.false_eq_true,if_false,if_true] at h1 h2 ⊢ <;>
        simp only [shift,Equiv.coe_fn_mk,move,hx,if_true,Bool.false_eq_true,if_false,coord,time,off,
          Fin.val_mk,h1,h2]
  · rfl

private theorem rail_injective (ev : Option (Fin v × Fin v)) {a b : Fin v} {u w : Bool}
    (eq : rail ev a u = rail ev b w) : a=b ∧ u=w := by
  cases ev with
  | none =>
    cases u <;> cases w <;> simp [rail] at eq ⊢ <;> first | exact Fin.ext (by omega) | omega
  | some z =>
    obtain ⟨l,h⟩ := z
    cases u <;> cases w <;> simp [rail] at eq ⊢ <;> ((first | split_ifs at eq | skip) <;> first | exact Fin.ext (by omega) | simp_all)
    all_goals omega

private theorem same_axis_wire {a : Fin v} (r : Bool) (i j : Fin (s.len a))
    (eq : axis r (8*s.first a+i)=axis r (8*s.first a+j))
    (bit : s.wire zeroBit a (8*s.first a+i) (axis r (8*s.first a+i)) =
      s.wire zeroBit a (8*s.first a+j) (axis r (8*s.first a+j))) : i=j := by
  apply Fin.ext
  have ii := i.isLt; have jj := j.isLt; have le := s.span a
  unfold len at ii jj
  cases r <;> dsimp [axis,rowAxis,colAxis,wire,digit,zeroBit] at eq bit <;>
    split_ifs at bit <;> simp_all
  all_goals
    have i2 := i.isLt
    have j2 := j.isLt
    unfold len at i2 j2
    omega

theorem coord_injective (r : Bool) : Function.Injective (s.coord zeroBit (axis r)) := by
  intro p q eq
  have same : axis r (s.time p)=axis r (s.time q) := by
    rcases lt_trichotomy (axis r (s.time p)) (axis r (s.time q)) with h|h|h
    · exact False.elim ((ne_of_lt (s.coord_before zeroBit _ _ _ h)) eq)
    · exact h
    · exact False.elim ((ne_of_gt (s.coord_before zeroBit _ _ _ h)) eq)
  unfold coord at eq
  have offeq : s.off zeroBit (axis r (s.time p)) p = s.off zeroBit (axis r (s.time q)) q := by
    simpa only [same,Nat.add_right_inj] using eq
  rcases p with ⟨a,i⟩|g <;> rcases q with ⟨b,j⟩|k
  · simp only [off,time] at offeq same
    have e := offeq
    rw [same] at e
    obtain ⟨ab,bit⟩ := rail_injective _ e
    subst b
    rw [←same] at bit
    have := s.same_axis_wire r i j same (by simpa only [←same] using bit)
    subst j; rfl
  · have hh := @rail_lt v (s.swapAt (axis r (s.time (.inl ⟨a,i⟩)))) a
      (s.wire zeroBit a (8*s.first a+i) (axis r (s.time (.inl ⟨a,i⟩))))
    simp only [off] at offeq; omega
  · have hh := @rail_lt v (s.swapAt (axis r (s.time (.inl ⟨b,j⟩)))) b
      (s.wire zeroBit b (8*s.first b+j) (axis r (s.time (.inl ⟨b,j⟩))))
    simp only [off] at offeq; omega
  · have hl : g.val=k.val := by
      simp only [off,time] at offeq same
      cases r <;> dsimp [axis,rowAxis,colAxis] at same <;> omega
    exact congrArg Sum.inr (Fin.ext hl)

#print axioms coord_shift
#print axioms coord_injective
end PermanentMod.Event40.Schedule
