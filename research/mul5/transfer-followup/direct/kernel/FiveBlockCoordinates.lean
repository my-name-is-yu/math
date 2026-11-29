import FiveBlockModel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Pi

/-! Six-bit coordinates for vectors and linear functionals on the concrete block. -/
namespace FiveBlockCoordinates
open BooleanShadows FiveBlock
abbrev V := BitVec 6

def fieldBit (b : Bool) : F := if b then 1 else 0

def point (w : V) : B := fun i => fieldBit (w.getLsbD i.val)

private def packBits (a b c d e f : Bool) : V :=
  BitVec.ofBool f ++ BitVec.ofBool e ++ BitVec.ofBool d ++
  BitVec.ofBool c ++ BitVec.ofBool b ++ BitVec.ofBool a

def pack (v : B) : V :=
  packBits (decide (v 0 = 1)) (decide (v 1 = 1)) (decide (v 2 = 1))
    (decide (v 3 = 1)) (decide (v 4 = 1)) (decide (v 5 = 1))

private theorem bit_table : ∀ a b c d e f : Bool, point (packBits a b c d e f) =
    ![fieldBit a,fieldBit b,fieldBit c,fieldBit d,fieldBit e,fieldBit f] := by decide

private theorem fieldBit_decide : ∀ t : F, fieldBit (decide (t = 1)) = t := by decide

private theorem point_pack (v : B) : point (pack v) = v := by
  rw [pack, bit_table]
  simp only [fieldBit_decide]
  funext i
  fin_cases i <;> rfl

private def coefficient (i : Fin 6) : B →ₗ[F] F := LinearMap.proj i

def dual (w : V) : B →ₗ[F] F :=
  ∑ i : Fin 6, point w i • coefficient i

def code (l : B →ₗ[F] F) : V := pack (fun i => l (Pi.single i 1))

theorem dual_eval (w : V) (b : B) : dual w b = ∑ i, point w i * b i := by
  simp [dual, coefficient, LinearMap.sum_apply, smul_eq_mul]

theorem dual_code (l : B →ₗ[F] F) : dual (code l) = l := by
  ext i
  change dual (code l) (Pi.single i 1) = l (Pi.single i 1)
  simp [dual_eval, code, point_pack, Pi.single_apply, mul_ite]

theorem dual_zero : dual 0 = 0 := by
  ext x
  simp [dual_eval, point, fieldBit]

private theorem bit_add : ∀ x y : Bool, fieldBit (x ^^ y) = fieldBit x + fieldBit y := by decide

private theorem point_xor (x y : V) : point (x ^^^ y) = point x + point y := by
  funext i
  simp [point, bit_add]

theorem dual_xor (x y : V) : dual (x ^^^ y) = dual x + dual y := by
  ext b
  simp [dual_eval, point_xor, Pi.add_apply, add_mul, Finset.sum_add_distrib]

end FiveBlockCoordinates
