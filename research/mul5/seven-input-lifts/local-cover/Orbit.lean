import Exceptional

namespace SevenInputLifts.Orbit
open Radical

private def choose {w} (b : Bool) (v : BitVec w) := if b then v else 0

private theorem choose_xor {w} (a b : Bool) (v : BitVec w) :
    choose (a ^^ b) v = choose a v ^^^ choose b v := by
  cases a <;> cases b <;> simp [choose]

private def columns {w} (x : V) (a b c d e f g : BitVec w) :=
  choose x[0] a ^^^ choose x[1] b ^^^ choose x[2] c ^^^ choose x[3] d ^^^
    choose x[4] e ^^^ choose x[5] f ^^^ choose x[6] g

private theorem columns_linear {w} (x y : V) (a b c d e f g : BitVec w) :
    columns (x ^^^ y) a b c d e f g =
      columns x a b c d e f g ^^^ columns y a b c d e f g := by
  simp only [columns,BitVec.getElem_xor,choose_xor]
  ac_rfl

def change (k : Fin 8) (x : V) : V :=
  match k.val with
  | 0 => columns x 1 2 4 8 16 32 64
  | 1 => columns x 30 41 47 14 9 18 64
  | 2 => columns x 44 29 27 35 22 57 64
  | 3 => columns x 51 54 48 37 15 11 64
  | 4 => columns x 42 4 2 17 34 20 64
  | 5 => columns x 53 47 41 23 59 38 64
  | 6 => columns x 7 27 29 58 36 13 64
  | _ => columns x 24 48 54 60 61 63 64

def inverse (k : Fin 8) (x : V) : V :=
  match k.val with
  | 0 => columns x 1 2 4 8 16 32 64
  | 1 => columns x 30 41 47 14 9 18 64
  | 2 => columns x 44 29 27 35 22 57 64
  | 3 => columns x 51 54 48 37 15 11 64
  | 4 => columns x 42 4 2 17 34 20 64
  | 5 => columns x 53 47 41 23 59 38 64
  | 6 => columns x 7 27 29 58 36 13 64
  | _ => columns x 24 48 54 60 61 63 64

def offset (k : Fin 8) (x : V) : Tag :=
  match k.val with
  | 0 => columns x 0 0 0 0 0 0 0
  | 1 => columns x 3 4 4 5 6 2 0
  | 2 => columns x 3 5 5 7 4 1 0
  | 3 => columns x 0 1 1 2 2 3 0
  | 4 => columns x 0 0 0 4 4 4 0
  | 5 => columns x 3 4 4 1 2 6 0
  | 6 => columns x 3 5 5 3 0 5 0
  | _ => columns x 0 1 1 6 6 7 0

private theorem parameter_linear (k : Fin 8) (x y : V) :
    change k (x ^^^ y) = change k x ^^^ change k y ∧
    offset k (x ^^^ y) = offset k x ^^^ offset k y := by
  unfold change offset
  split <;> exact ⟨columns_linear ..,columns_linear ..⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem pointwise : ∀ (k : Fin 8) (x : Fin 128),
    inverse k (change k (.ofFin x)) = .ofFin x ∧
    change k (inverse k (.ofFin x)) = .ofFin x ∧
    Exceptional.target k (change k (.ofFin x)) = Exceptional.target 0 (.ofFin x) ^^^ offset k (.ofFin x) := by decide

/-- The eight exceptional shear representatives are one linear input orbit
modulo free linear output terms. Even the output basis is fixed. -/
theorem exceptional_one_orbit (k : Fin 8) :
    (∀ x y, change k (x ^^^ y) = change k x ^^^ change k y) ∧
    (∀ x y, offset k (x ^^^ y) = offset k x ^^^ offset k y) ∧
    (∀ x, inverse k (change k x) = x ∧ change k (inverse k x) = x ∧
      Exceptional.target k (change k x) = Exceptional.target 0 x ^^^ offset k x) :=
  ⟨fun x y => (parameter_linear k x y).1, fun x y => (parameter_linear k x y).2,
    fun x => pointwise k x.toFin⟩

#print axioms exceptional_one_orbit
end SevenInputLifts.Orbit
