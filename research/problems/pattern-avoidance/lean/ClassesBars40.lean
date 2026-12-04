import ClassesCount40
namespace PermanentMod.Event40

/-- Heights are labelled in order. The horizontal coordinates are ranks of distinct
coordinates (ties retain the same rank). Edge identifiers may repeat their endpoints. -/
structure Bars (v e w : ℕ) where
  left : Fin v → Fin w
  right : Fin v → Fin w
  span : ∀ a, left a ≤ right a
  x : Fin e → Fin w
  lo : Fin e → Fin v
  hi : Fin e → Fin v
  ordered : ∀ i, lo i < hi i
  touches : ∀ i a, a=lo i ∨ a=hi i → left a ≤ x i ∧ x i ≤ right a
  clear : ∀ i a, lo i < a → a < hi i → ¬(left a ≤ x i ∧ x i ≤ right a)

namespace Bars
noncomputable section
open scoped Classical
variable {v e w : ℕ} (b : Bars v e w)

def independent (z : Fin v → Bool) :=
  ∀ i, ¬(z (b.lo i)=true ∧ z (b.hi i)=true)

def count := Fintype.card {z : Fin v → Bool // b.independent z}

def eventTime (i : Fin e) := (b.x i).val*(e+1)+i.val
def first (a : Fin v) := (b.left a).val*(e+1)
def last (a : Fin v) := (b.right a).val*(e+1)+e

private theorem time_mod (i : Fin e) : b.eventTime i % (e+1) = i.val := by
  simp [eventTime,Nat.add_mod,Nat.mod_eq_of_lt (by omega : i.val<e+1)]

private theorem time_inj : Function.Injective b.eventTime := by
  intro i j eq; apply Fin.ext
  simpa [b.time_mod] using congrArg (fun t => t%(e+1)) eq

def edge (j : ℕ) : Option (Fin v × Fin v) :=
  if h : ∃ i, b.eventTime i=j then some (b.lo h.choose,b.hi h.choose) else none

private theorem edge_iff (j : ℕ) (a d : Fin v) :
    b.edge j=some (a,d) ↔ ∃ i, b.eventTime i=j ∧ b.lo i=a ∧ b.hi i=d := by
  unfold edge
  split_ifs with h
  · constructor
    · intro eq; obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      exact ⟨h.choose,h.choose_spec,rfl,rfl⟩
    · rintro ⟨i,ti,rfl,rfl⟩; rw [b.time_inj (h.choose_spec.trans ti.symm)]
  · simp only [reduceCtorEq,false_iff]; rintro ⟨i,hi,_⟩; exact h ⟨i,hi⟩

private theorem live (a : Fin v) (i : Fin e) :
    b.first a ≤ b.eventTime i ∧ b.eventTime i ≤ b.last a ↔
    b.left a ≤ b.x i ∧ b.x i ≤ b.right a := by
  have p : 0<e+1 := by omega
  have z : i.val<e+1 := by omega
  change _ ↔ (b.left a).val ≤ (b.x i).val ∧ (b.x i).val ≤ (b.right a).val
  unfold first last eventTime
  constructor
  · rintro ⟨h,j⟩
    constructor
    · by_contra! f
      have g := Nat.mul_le_mul_right (e+1) (show (b.x i).val+1≤(b.left a).val by omega)
      rw [Nat.add_mul] at g; omega
    · by_contra! f
      have g := Nat.mul_le_mul_right (e+1) (show (b.right a).val+1≤(b.x i).val by omega)
      rw [Nat.add_mul] at g; omega
  · rintro ⟨h,j⟩
    have := Nat.mul_le_mul_right (e+1) h
    have := Nat.mul_le_mul_right (e+1) j
    omega

def schedule : Schedule v (w*(e+1)) where
  first := b.first
  last := b.last
  span a := by
    have := Nat.mul_le_mul_right (e+1) (show (b.left a).val ≤ (b.right a).val from b.span a)
    unfold first last; omega
  bounded a := by
    have h := Nat.mul_le_mul_right (e+1) (show (b.right a).val+1≤w from (b.right a).isLt)
    rw [Nat.add_mul] at h; unfold last; omega
  edge := b.edge
  valid j a d h := by
    obtain ⟨i,rfl,rfl,rfl⟩ := (b.edge_iff ..).mp h
    exact ⟨b.ordered i,((b.live _ _).mpr (b.touches _ _ (Or.inl rfl))).1,
      ((b.live _ _).mpr (b.touches _ _ (Or.inl rfl))).2,
      (b.live _ _).mpr (b.touches _ _ (Or.inr rfl))⟩
  visible j a d u h au ud l := by
    obtain ⟨i,rfl,rfl,rfl⟩ := (b.edge_iff ..).mp h
    exact b.clear i u au ud ((b.live u i).mp l)

theorem independent_iff (z : Fin v → Bool) : b.schedule.independent z ↔ b.independent z := by
  constructor
  · intro h i
    exact h (b.eventTime i) _ _ ((b.edge_iff ..).mpr ⟨i,rfl,rfl,rfl⟩)
  · intro h j a d k
    obtain ⟨i,_,rfl,rfl⟩ := (b.edge_iff ..).mp k
    exact h i

theorem count_eq : b.schedule.count=b.count := by
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight b.independent_iff

theorem reduction321 :
    b.schedule.nonnegativeBinary ∧ b.schedule.rowBound ∧ b.schedule.colBound ∧
    b.schedule.per321 b.schedule.matrix=(b.count : ℤ) ∧
    Order38.av321 b.schedule.matrix=(b.count : ℤ) := by
  simpa only [b.count_eq] using b.schedule.reduction321

#print axioms reduction321
end
end Bars
end PermanentMod.Event40
