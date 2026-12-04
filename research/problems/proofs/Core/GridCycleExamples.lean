import Core.GridFrameReduction
import Core.GridPinsHexPlus
import Core.GridPinsHexTwist
import Core.GridPinsFullEven
import Core.GridPinsFullOdd
import Core.GridPinsFullPlus

namespace CyclicGrid.Examples
open Equiv Pins
universe u

def four (M : Fin 2 → Fin 3 → Option Bool) (full : ∀ i j,(M i j).isSome) : Cycle M where
  k := 2
  two := by decide
  rows := Function.Embedding.refl _
  cols := ⟨fun i => i.castLE (by decide : 2≤3),fun _ _ h => Fin.ext (congrArg (fun z : Fin 3 => z.val) h)⟩
  cell := fun _ => full _ _
  nextCell := fun _ => full _ _
private def six (M : Fin 3 → Fin 3 → Option Bool) (e : ∀ i,(M i i).isSome)
    (f : ∀ i,(M (finRotate 3 i) i).isSome) : Cycle M where
  k := 3
  two := by decide
  rows := Function.Embedding.refl _
  cols := Function.Embedding.refl _
  cell := e
  nextCell := f

theorem twelve {a b : ℕ} {M : Fin a → Fin b → Option Bool}
    (C : Cycle M) (F : Frame M 12) (n : ℕ) : Target.{u} M n := by
  apply target_of_frame C F n (by decide)
  have sz := base_size (inputVars n)
  have one : 1≤(n+1)^7 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h := Nat.mul_le_mul_left ((n+1)^7) one
  simp only [mul_one,←pow_add] at h
  norm_num at h
  calc
    _ ≤ 5000*(n+1)^14 := by omega
    _ ≤ 5000*(a+b+1)*(n+1)^14 := by gcongr; omega

theorem full_plus (n : ℕ) : Target.{u} FullPlus.mask n :=
  twelve (four _ (by decide)) FullPlus.frame n
theorem full_even (n : ℕ) : Target.{u} FullEven.mask n :=
  twelve (four _ (by decide)) FullEven.frame n
theorem full_odd (n : ℕ) : Target.{u} FullOdd.mask n :=
  twelve (four _ (by decide)) FullOdd.frame n
theorem hex_plus (n : ℕ) : Target.{u} HexPlus.mask n :=
  twelve (six _ (by decide) (by decide)) HexPlus.frame n
theorem hex_twist (n : ℕ) : Target.{u} HexTwist.mask n :=
  twelve (six _ (by decide) (by decide)) HexTwist.frame n

end CyclicGrid.Examples
