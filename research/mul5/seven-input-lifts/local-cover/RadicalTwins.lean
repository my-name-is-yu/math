import Exceptional

namespace SevenInputLifts.RadicalTwins
open Radical

abbrev Form := BitVec 21
abbrev Triple := Form × Form × Form

def locallyLight : Triple := (3073, 4112, 33474)
def locallyHeavy : Triple := (3073, 4112, 33282)
def sixProduct : Triple := (330793, 313700, 301640)
def sevenProduct : Triple := (920609, 18772, 4748)

/-- The bits of the square-free degree-two monomials in lexicographic pair order. -/
def monomials (x : V) : Form :=
  (if x[5] then x.extractLsb' 6 1 else 0) ++
  (if x[4] then x.extractLsb' 5 2 else 0) ++
  (if x[3] then x.extractLsb' 4 3 else 0) ++
  (if x[2] then x.extractLsb' 3 4 else 0) ++
  (if x[1] then x.extractLsb' 2 5 else 0) ++
  (if x[0] then x.extractLsb' 1 6 else 0)

def value (q : Form) (x : V) : Bool := (q &&& monomials x).cpop.getLsbD 0

def word (t : Triple) (i : Tag) : Form :=
  (if i[0] then t.1 else 0) ^^^ (if i[1] then t.2.1 else 0) ^^^
    (if i[2] then t.2.2 else 0)

/-- A homogeneous quadratic vanishes at zero. Its polar in direction d
is zero exactly when its derivative is constantly its value at d. -/
def inRadical (q : Form) (d : V) : Prop :=
  ∀ x : Fin 128, value q (.ofFin x ^^^ d) = (value q (.ofFin x) ^^ value q d)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def member (global second : Bool) : Triple :=
  if global then (if second then sevenProduct else sixProduct)
  else (if second then locallyHeavy else locallyLight)

/-- Common radical directions for each nonzero output mask in increasing order. -/
private def roots (global : Bool) (i : Fin 7) : List V :=
  if global then [0, ([103,104,87,64,127,112,79] : List V)[i.val]!]
  else match i.val with
    | 0 => [0,16,32,48,65,81,97,113]
    | 1 => [0,2,8,10,64,66,72,74]
    | 2 => [0,24]
    | 3 => [0,64]
    | 4 => [0,96]
    | 5 => [0,64]
    | _ => [0,124]

private def row (g b : Bool) (i : Fin 7) :=
  word (member g b) (BitVec.ofNat 3 (i.val+1))

-- Tabulate the four explicit polynomials once, then reuse the verified
-- 128-bit words in the translations. Bit x is the value at input x.
private def tables : Bool → Bool → BitVec 128 × BitVec 128 × BitVec 128
  | false, false => (0xb444b444b444b4447888788878887888, 0x5a5aaaaaf0f000005a5aaaaaf0f00000, 0x9fac60ac5360ac609fac60ac5360ac60)
  | false, true => (0xb444b444b444b4447888788878887888, 0x5a5aaaaaf0f000005a5aaaaaf0f00000, 0x936c6c6c5fa0a0a0936c6c6c5fa0a0a0)
  | true, false => (0xb4bbe1eeb4441eeed2dd8788d2227888, 0xca9c09af356c09a56f39ac0a90c9ac0, 0xa6a9fc0c959a30c0a6a9fc0c959a30c0)
  | true, true => (0xe1eee1ee1e11e1ee8777788878887888, 0xc56c09aa6fc6a30fca6306a560c9ac0, 0xf096aacc3c5a6600f096aacc3c5a6600)

private def point (g b : Bool) (i : Fin 7) (x : V) : Bool :=
  let t := tables g b
  let m := BitVec.ofNat 3 (i.val+1)
  let w := (if m[0] then t.1 else 0) ^^^ (if m[1] then t.2.1 else 0) ^^^
    (if m[2] then t.2.2 else 0)
  w.getLsbD x.toNat

private theorem lookup : ∀ (g b : Bool) (i : Fin 7) (x : Fin 128),
    value (row g b i) (.ofFin x) = point g b i (.ofFin x) := by decide +kernel

-- Check all translations on the listed directions. For every other direction
-- exhibit a unit vector where the derivative differs from its value at zero.
private theorem positive_table : ∀ (g b : Bool) (i : Fin 7) (d : Fin 128),
    BitVec.ofFin d ∈ roots g i → ∀ x : Fin 128,
      point g b i (.ofFin x ^^^ .ofFin d) =
        (point g b i (.ofFin x) ^^ point g b i (.ofFin d)) := by decide +kernel

private theorem outside_table : ∀ (g b : Bool) (i : Fin 7) (d : Fin 128),
    BitVec.ofFin d ∈ roots g i ∨ ([1,2,4,8,16,32,64] : List V).any
      (fun x => point g b i (x ^^^ .ofFin d) !=
        (point g b i x ^^ point g b i (.ofFin d))) = true := by decide +kernel

private theorem lookupV (g b : Bool) (i : Fin 7) (x : V) :
    value (row g b i) x = point g b i x := lookup g b i x.toFin

private theorem characterize (g b : Bool) (i : Fin 7) (d : V) :
    inRadical (row g b i) d ↔ d ∈ roots g i := by
  unfold inRadical
  simp only [lookupV]
  constructor
  · intro h
    rcases outside_table g b i d.toFin with good | bad
    · exact good
    · obtain ⟨x, _, hx⟩ := List.any_eq_true.mp bad
      have law (v : V) : point g b i (v ^^^ d) = (point g b i v ^^ point g b i d) := h v.toFin
      change (point g b i (x ^^^ d) != (point g b i x ^^ point g b i d)) = true at hx
      rw [law x] at hx
      simp at hx
  · intro h
    exact positive_table g b i d.toFin h

theorem same_radicals (i : Tag) (d : V) (hi : i ≠ 0) :
    (inRadical (word locallyLight i) d ↔ inRadical (word locallyHeavy i) d) ∧
    (inRadical (word sixProduct i) d ↔ inRadical (word sevenProduct i) d) := by
  have hn : i.toNat ≠ 0 := fun h => hi (BitVec.eq_of_toNat_eq h)
  have bound := i.isLt
  have h : i.toNat - 1 < 7 := by omega
  have key : BitVec.ofNat 3 (i.toNat - 1 + 1) = i := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i.toNat), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  let j : Fin 7 := ⟨i.toNat-1,h⟩
  have pairs (g : Bool) := (characterize g false j d).trans (characterize g true j d).symm
  simpa only [row, member, j, key, Bool.false_eq_true, ↓reduceIte] using And.intro (pairs false) (pairs true)

theorem seven_is_exception : ∀ x : Fin 128,
    (BitVec.ofBool (value sevenProduct.2.2 (.ofFin x)) ++
     BitVec.ofBool (value sevenProduct.2.1 (.ofFin x)) ++
     BitVec.ofBool (value sevenProduct.1 (.ofFin x))) = Exceptional.target 0 (.ofFin x) := by decide

#print axioms same_radicals
#print axioms seven_is_exception
end SevenInputLifts.RadicalTwins
