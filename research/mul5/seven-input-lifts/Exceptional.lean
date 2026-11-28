import Radical

namespace SevenInputLifts.Exceptional
open Radical

-- The coefficients are packed in the same order as exceptions.jsonl.
def slopes (k : Fin 8) : V × V :=
  match k.val with
  | 0 => (27, 4)
  | 1 => (5, 13)
  | 2 => (35, 19)
  | 3 => (61, 26)
  | 4 => (52, 34)
  | 5 => (42, 43)
  | 6 => (12, 53)
  | _ => (18, 60)

def target (k : Fin 8) (x : V) : Tag :=
  let base := targetVector (x &&& 63)
  let ab := slopes k
  let first := ((ab.1 &&& x).cpop).getLsbD 0
  let second := ((ab.2 &&& x).cpop).getLsbD 0
  if x[6] then base ^^^ ((0#1 ++ BitVec.ofBool second) ++ BitVec.ofBool first) else base

-- Field i, starting at bit 7*i, is the proposed radical of output word i.
-- Each field is checked against the polar evaluations below.
private def radWord (k : Fin 8) : BitVec 56 :=
  match k.val with
  | 0 => 0x9fc3fc0afa3380
  | 1 => 0xad6e6c0a372500
  | 2 => 0x93bf340f96a980
  | 3 => 0xa112a40f5bbf00
  | 4 => 0xfbda5c09d17c00
  | 5 => 0xc977cc091c6a80
  | 6 => 0xf7a6940cbde600
  | _ => 0xc50b040c70f080

private def rad (k : Fin 8) (v : Tag) : V := (radWord k).extractLsb' (7 * v.toNat) 7

set_option maxRecDepth 8192
set_option maxHeartbeats 0

-- A nonzero four-point evaluation at one of the seven unit vectors rules
-- out every proposed radical except the single recorded vector.
private theorem radical_table : ∀ (k : Fin 8) (v : Fin 8) (d : Fin 128),
    v.val = 0 ∨ d.val = 0 ∨ BitVec.ofFin d = rad k (.ofFin v) ∨
    [1,2,4,8,16,32,64].any (vectorPolar (target k) (.ofFin v) (.ofFin d)) = true := by decide

private def data (k : Fin 8) : PolarData where
  form := vectorPolar (target k)
  rad := rad k
  unique := by
    intro v hv d hd kernel
    rcases radical_table k v.toFin d.toFin with h | h | h | h
    · exact False.elim (hv (BitVec.eq_of_toNat_eq h))
    · exact False.elim (hd (BitVec.eq_of_toNat_eq h))
    · exact h
    · simp [kernel] at h
  nonzero := by
    have h : ∀ (k v : Fin 8), v.val ≠ 0 → rad k (.ofFin v) ≠ 0 := by decide
    intro v hv
    exact h k v.toFin (fun z => hv (BitVec.eq_of_toNat_eq z))

private theorem all_stars : ∀ (k : Fin 8) (i : Fin 7), let s := star i
    rad k s.a ^^^ rad k s.b ^^^ rad k s.c = rad k s.d ∧
    vectorPolar (target k) s.a (rad k s.b) (rad k s.c) = true := by decide

theorem first_is_witness : ∀ x : Fin 128, target 0 (.ofFin x) = targetVector (.ofFin x) := by decide

/-- Kernel-checked lower bound for all eight exceptional affine slope classes'
representatives. Arbitrary constants on both factors of every gate and free affine output readouts are allowed. -/
theorem no_six_flat (k : Fin 8) (a b c u v : Sig) (l r : V → Sig)
    (ll : Linear l) (lr : Linear r) (offset : V → Tag)
    (affine : ∀ x y, offset x ^^^ offset y ^^^ offset (x ^^^ y) ^^^ offset 0 = 0)
    (computes : ∀ x, target k x = readout a b c ((l x ^^^ u) &&& (r x ^^^ v)) ^^^ offset x) : False :=
  flat_lower_of_radicals (data k) (target k) (fun _ _ _ => rfl) (all_stars k)
    a b c u v l r ll lr offset affine computes

#print axioms first_is_witness
#print axioms no_six_flat
end SevenInputLifts.Exceptional
