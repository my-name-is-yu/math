import ClassesSize40
namespace PermanentMod.Event40
open Equiv Finset
noncomputable section
open scoped Classical

/-- Visible closed bars in height order, with horizontal coordinates in any
linear order. Edge identifiers distinguish parallel edges and tied abscissas. -/
structure Drawing (X : Type*) [LinearOrder X] (v e : ℕ) where
  left : Fin v → X
  right : Fin v → X
  span : ∀ a, left a ≤ right a
  x : Fin e → X
  lo : Fin e → Fin v
  hi : Fin e → Fin v
  ordered : ∀ i, lo i < hi i
  touches : ∀ i a, a=lo i ∨ a=hi i → left a ≤ x i ∧ x i ≤ right a
  clear : ∀ i a, lo i < a → a < hi i → ¬(left a ≤ x i ∧ x i ≤ right a)

namespace Drawing
variable {X : Type*} [LinearOrder X] {v e : ℕ} (d : Drawing X v e)

def coords := (univ.image d.left ∪ univ.image d.right) ∪ univ.image d.x
private theorem ml (a) : d.left a∈d.coords := by simp [coords]
private theorem mr (a) : d.right a∈d.coords := by simp [coords]
private theorem mx (i) : d.x i∈d.coords := by simp [coords]

theorem coordinate_count : d.coords.card ≤ 2*v+e := by
  have h := card_union_le (univ.image d.left ∪ univ.image d.right) (univ.image d.x)
  have j := card_union_le (univ.image d.left) (univ.image d.right)
  have a := card_image_le (s:=univ) (f:=d.left)
  have b := card_image_le (s:=univ) (f:=d.right)
  have c := card_image_le (s:=univ) (f:=d.x)
  simp only [card_univ,Fintype.card_fin] at a b c
  unfold coords; omega

private def rank (x : X) (h : x∈d.coords) := (d.coords.orderIsoOfFin rfl).symm ⟨x,h⟩
private theorem rank_le (x y : X) (hx hy) : d.rank x hx ≤ d.rank y hy ↔ x≤y :=
  (d.coords.orderIsoOfFin rfl).symm.le_iff_le

def compressed : Bars v e d.coords.card where
  left a := d.rank _ (d.ml a)
  right a := d.rank _ (d.mr a)
  span a := (d.rank_le ..).2 (d.span a)
  x i := d.rank _ (d.mx i)
  lo := d.lo
  hi := d.hi
  ordered := d.ordered
  touches i a h := ⟨(d.rank_le ..).2 (d.touches i a h).1,(d.rank_le ..).2 (d.touches i a h).2⟩
  clear i a lo hi := fun ⟨u,w⟩ => d.clear i a lo hi ⟨(d.rank_le ..).1 u,(d.rank_le ..).1 w⟩

def count := Fintype.card {z : Fin v → Bool // ∀ i, ¬(z (d.lo i)=true ∧ z (d.hi i)=true)}

private theorem count_eq : d.compressed.count=d.count := by
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight (fun _ => Iff.rfl)

theorem reduction321 :
    d.compressed.schedule.nonnegativeBinary ∧ d.compressed.schedule.rowBound ∧
    d.compressed.schedule.colBound ∧
    d.compressed.schedule.per321 d.compressed.schedule.matrix=(d.count:ℤ) ∧
    Order38.av321 d.compressed.schedule.matrix=(d.count:ℤ) :=
  by simpa only [d.count_eq] using d.compressed.reduction321

theorem reduction2143 :
    SparseBinary d.compressed.schedule.matrix2143 ∧
    perAvoid Schedule.avoids2143 d.compressed.schedule.matrix2143=(d.count:ℤ) ∧
    detAvoid Schedule.avoids2143 d.compressed.schedule.matrix2143=(d.count:ℤ) :=
  by simpa only [d.count_eq] using d.compressed.reduction2143

theorem reduction1234 :
    SparseBinary d.compressed.schedule.matrix1234 ∧
    perAvoid Pad.avoids1234 d.compressed.schedule.matrix1234=(d.count:ℤ) ∧
    detAvoid Pad.avoids1234 d.compressed.schedule.matrix1234=(d.count:ℤ) :=
  by simpa only [d.count_eq] using d.compressed.reduction1234

theorem dimension : d.compressed.schedule.N+2 ≤
    v*(8*((2*v+e)*(e+1))+7)+8*((2*v+e)*(e+1))+4 := by
  have z := d.compressed.schedule.polynomial_size
  have le := Nat.mul_le_mul_right (e+1) d.coordinate_count
  have a := Nat.mul_le_mul_left 8 le
  have b := Nat.mul_le_mul_left v (Nat.add_le_add_right a 7)
  omega

#print axioms coordinate_count
#print axioms reduction321
#print axioms reduction2143
#print axioms reduction1234
#print axioms dimension
end Drawing
end
end PermanentMod.Event40
