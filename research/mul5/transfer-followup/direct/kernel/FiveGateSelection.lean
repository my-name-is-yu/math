import Std

/-! Two different nonzero product classes must occur in any affine-product
realization of the five-output transfer-gap example. All operands and XORs below
are actual 64-point truth tables. Table bit x is the value on input x. -/
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace FiveGateSelection

abbrev Table := BitVec 64
abbrev Label := BitVec 10
abbrev Tests := BitVec 6

-- label consists of ten linear parities of quadratic coefficients. Each
-- coefficient is the XOR of the table at 0, e_i, e_j, e_i + e_j.
def collect {n} (x : Table) : List (Nat × BitVec n) → BitVec n
  | [] => 0#n
  | (j,v) :: rest => (if x.getLsbD j then v else 0#n) ^^^ collect x rest

private theorem regroup {n} (a b c d : BitVec n) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  ac_rfl

private theorem collect_add {n} (a b : Table) (cols : List (Nat × BitVec n)) :
    collect (a ^^^ b) cols = collect a cols ^^^ collect b cols := by
  induction cols with
  | nil => simp [collect]
  | cons head tail ih =>
    obtain ⟨j,v⟩ := head
    simp only [collect,BitVec.getLsbD_xor,ih]
    rw [regroup]
    cases a.getLsbD j <;> cases b.getLsbD j <;> simp

def label (x : Table) : Label := collect x [
  (0, 932), (1, 15), (2, 113), (4, 192), (5, 1), (6, 16), (8, 264), (9, 2), (10, 1), (16, 638), (17, 4), (18, 32), (20, 81), (24, 11), (32, 968), (33, 8), (34, 64), (36, 128), (40, 256), (48, 512)]

def tests (x : Table) : Tests := collect x [
  (0, 2), (1, 7), (2, 12), (4, 1), (5, 20), (6, 20), (8, 42), (9, 54), (10, 20), (16, 32), (17, 57), (18, 16), (20, 1), (24, 8), (33, 28), (34, 28)]

-- Each separating parity vanishes on the target-space products and on all
-- products of its assigned label. Failing to span an output then follows by XOR.
def color (k : Label) : Fin 6 :=
  if (0xafbff5fefafd5f7f993cffffffff663cf5fe5f7ffafdafbfffff693cffff963c5fdffafdfafd5fdf96ccffffffff96ccfafdafeffafdafefffff66ccffff66ccfffffffff9fff6fff0fff0ffffffffffff0fff0fffffffffffffffffffffff0ffffffffffffcfffcfffcfffcffffffff90fc60fcf9fcf6fc0f9f0f6fffff0f0f : Nat).testBit k.toNat then 0 else
  if (0xa000500000006000000000009000a000000050000000000060000000900a00005000500a00069000000000069000500500005005000000099000000990000000000000000000c000c000000000000c000c00000000000000000000000c0000000000003000300030003000000000c030c0300030003c020c01000000030 : Nat).testBit k.toNat then 1 else
  if (0x500000000000a00000c30000000000c30000a00000000000000000c000000003000000000000000000300000000000030000000000000000000000330000003300000000060009000100020000000000002000100000000000000000000000200000000000000000000000000000000062009100060009002040108000000080 : Nat).testBit k.toNat then 2 else
  if (0x4000010002008000000000000000000001008000020040000000000000000000200002000200200000000000000000000200100002001000000000000000000000000000000000020001000000000000100020000000000000000000000000000000000000000000000000000000000000000000000000100020000000f000 : Nat).testBit k.toNat then 3 else
  if (0x500000000003000000c0000000000000000000030000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000001000200000000000000000000000040 : Nat).testBit k.toNat then 4 else
  5

def lin (r : BitVec 6) : Table :=
  (if r[0] then (0xaaaaaaaaaaaaaaaa : Table) else 0) ^^^
  (if r[1] then (0xcccccccccccccccc : Table) else 0) ^^^
  (if r[2] then (0xf0f0f0f0f0f0f0f0 : Table) else 0) ^^^
  (if r[3] then (0xff00ff00ff00ff00 : Table) else 0) ^^^
  (if r[4] then (0xffff0000ffff0000 : Table) else 0) ^^^
  (if r[5] then (0xffffffff00000000 : Table) else 0)


def aff (r : BitVec 6) (c : Bool) : Table := if c then ~~~lin r else lin r

def target : Fin 5 → Table
  | 0 => 0x8888888888888888
  | 1 => 0xf000f000f000f000
  | 2 => 0x1428142814281428
  | 3 => 0x2782d8828d287228
  | _ => 0x4874b88484b87448

structure Gate where
  left : BitVec 6
  right : BitVec 6
  leftConst : Bool
  rightConst : Bool

def Gate.table (p : Gate) := aff p.left p.leftConst &&& aff p.right p.rightConst

def parity (k : Label) (x : Table) := (tests x).getLsbD (color k).val

theorem label_add (a b : Table) : label (a ^^^ b) = label a ^^^ label b := by
  exact collect_add ..

theorem tests_add (a b : Table) : tests (a ^^^ b) = tests a ^^^ tests b := by
  exact collect_add ..

theorem parity_add (k : Label) (a b : Table) : parity k (a ^^^ b) = (parity k a ^^ parity k b) := by
  simp [parity,tests_add]

theorem aff_zero (r : BitVec 6) (c : Bool) : label (aff r c) = 0 ∧ tests (aff r c) = 0 := by
  have cert : ∀ j : Fin 64, ∀ b : Bool, label (aff (.ofFin j) b) = 0 ∧ tests (aff (.ofFin j) b) = 0 := by decide
  exact cert r.toFin c

theorem target_zero (i : Fin 5) : label (target i) = 0 := by
  revert i; decide

theorem separated_target (k : Label) : ∃ i, parity k (target i) = true := by
  let witness (j : Fin 6) : Fin 5 := if j = 0 ∨ j = 3 then 4 else 3
  have eq : ∀ j : Fin 6, (tests (target (witness j))).getLsbD j.val = true := by decide
  exact ⟨_,eq (color k)⟩

private theorem factor_toggles (A B : Table) (c d : Bool) :
    ((if c then ~~~A else A) &&& (if d then ~~~B else B)) =
      ((A &&& B) ^^^ (if c then B else 0#64) ^^^ (if d then A else 0#64) ^^^
        (if c && d then ~~~0#64 else 0#64)) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have ones : (18446744073709551615#64)[i] = true := by
    have all : ∀ j : Fin 64, (18446744073709551615#64)[j.val] = true := by decide
    exact all ⟨i,hi⟩
  cases c <;> cases d <;> simp [ones] <;> cases A[i] <;> cases B[i] <;> decide

theorem normalize_consts (a b : BitVec 6) (c d : Bool) :
    label (aff a c &&& aff b d) = label (aff a false &&& aff b false) ∧
    tests (aff a c &&& aff b d) = tests (aff a false &&& aff b false) := by
  obtain ⟨al,at'⟩ := aff_zero a false
  obtain ⟨bl,bt⟩ := aff_zero b false
  change label (lin a) = 0#10 at al
  change tests (lin a) = 0#6 at at'
  change label (lin b) = 0#10 at bl
  change tests (lin b) = 0#6 at bt
  have z : label 0#64 = 0#10 ∧ tests 0#64 = 0#6 := by decide
  have o : label 18446744073709551615#64 = 0#10 ∧ tests 18446744073709551615#64 = 0#6 := by decide
  unfold aff
  rw [factor_toggles (lin a) (lin b) c d]
  cases c <;> cases d <;> simp [label_add,tests_add,al,at',bl,bt,z.1,z.2,o.1,o.2]

-- This finite proof includes all 4096 ordered linear-factor pairs. The
-- preceding normalization allows both affine constants independently.

private structure Col (w : Nat) where
  c0 : BitVec w
  c1 : BitVec w
  c2 : BitVec w
  c3 : BitVec w
  c4 : BitVec w
  c5 : BitVec w
  deriving DecidableEq

private def readCol {w} (r : BitVec 6) (c : Col w) : BitVec w :=
  (if r[0] then c.c0 else 0) ^^^ (if r[1] then c.c1 else 0) ^^^ (if r[2] then c.c2 else 0) ^^^ (if r[3] then c.c3 else 0) ^^^ (if r[4] then c.c4 else 0) ^^^ (if r[5] then c.c5 else 0)

private def makeCol {w} (f : Table → BitVec w) (a : Table) : Col w :=
  ⟨f (a &&& 12297829382473034410),f (a &&& 14757395258967641292),f (a &&& 17361641481138401520),f (a &&& 18374966859414961920),f (a &&& 18446462603027742720),f (a &&& 18446744069414584320)⟩


private theorem mul_xor (a b c : Table) : a &&& (b ^^^ c) = (a &&& b) ^^^ (a &&& c) := by
  ext i hi
  simp only [BitVec.getElem_and,BitVec.getElem_xor]
  cases a[i] <;> simp

private theorem linear_read {w} (f : Table → BitVec w) (add : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (zero : f 0 = 0) (a : Table) (r : BitVec 6) : f (a &&& lin r) = readCol r (makeCol f a) := by
  have sel (b : Bool) (x : Table) : f (a &&& (if b then x else 0)) = (if b then f (a &&& x) else 0) := by
    cases b with
    | false =>
      change f (a &&& 0#64) = 0#w
      rw [BitVec.and_zero]
      exact zero
    | true => rfl
  simp only [lin,mul_xor,add,readCol,makeCol,sel]

private def rowOK (cs : Col 10) (ds : Col 6) (b : Fin 64) : Prop :=
  let k := readCol (.ofFin b) cs
  let t := readCol (.ofFin b) ds
  t.getLsbD (color k).val = false ∧ (k = 0 → t = 0)

private instance (cs : Col 10) (ds : Col 6) (b : Fin 64) : Decidable (rowOK cs ds b) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def acceptable (a : Fin 64) : Prop := ∀ b : Fin 64,
  let y := aff (.ofFin a) false &&& aff (.ofFin b) false
  parity (label y) y = false ∧ (label y = 0 → tests y = 0)

private theorem via_columns (a : Fin 64) (cs : Col 10) (ds : Col 6)
   (hl : makeCol label (lin (.ofFin a)) = cs) (ht : makeCol tests (lin (.ofFin a)) = ds)
   (good : ∀ b, rowOK cs ds b) : acceptable a := by
  have l0 : label 0 = 0 := by decide
  have t0 : tests 0 = 0 := by decide
  intro b
  simpa only [aff, Bool.false_eq_true, if_false, parity, linear_read label label_add l0,
    linear_read tests tests_add t0, hl,ht] using good b

private theorem row0 : acceptable 0 :=
  via_columns _ ⟨0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row1 : acceptable 1 :=
  via_columns _ ⟨0,0,1,2,4,8⟩ ⟨0,0,20,54,57,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row2 : acceptable 2 :=
  via_columns _ ⟨0,0,16,1,32,64⟩ ⟨0,0,20,20,16,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row3 : acceptable 3 :=
  via_columns _ ⟨0,0,17,3,36,72⟩ ⟨0,0,0,34,41,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row4 : acceptable 4 :=
  via_columns _ ⟨1,16,0,0,81,128⟩ ⟨20,20,0,0,1,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row5 : acceptable 5 :=
  via_columns _ ⟨1,16,1,2,85,136⟩ ⟨20,20,20,54,56,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row6 : acceptable 6 :=
  via_columns _ ⟨1,16,16,1,113,192⟩ ⟨20,20,20,20,17,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row7 : acceptable 7 :=
  via_columns _ ⟨1,16,17,3,117,200⟩ ⟨20,20,0,34,40,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row8 : acceptable 8 :=
  via_columns _ ⟨2,1,0,0,11,256⟩ ⟨54,20,0,0,8,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row9 : acceptable 9 :=
  via_columns _ ⟨2,1,1,2,15,264⟩ ⟨54,20,20,54,49,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row10 : acceptable 10 :=
  via_columns _ ⟨2,1,16,1,43,320⟩ ⟨54,20,20,20,24,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row11 : acceptable 11 :=
  via_columns _ ⟨2,1,17,3,47,328⟩ ⟨54,20,0,34,33,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row12 : acceptable 12 :=
  via_columns _ ⟨3,17,0,0,90,384⟩ ⟨34,0,0,0,9,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row13 : acceptable 13 :=
  via_columns _ ⟨3,17,1,2,94,392⟩ ⟨34,0,20,54,48,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row14 : acceptable 14 :=
  via_columns _ ⟨3,17,16,1,122,448⟩ ⟨34,0,20,20,25,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row15 : acceptable 15 :=
  via_columns _ ⟨3,17,17,3,126,456⟩ ⟨34,0,0,34,32,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row16 : acceptable 16 :=
  via_columns _ ⟨4,32,81,11,0,512⟩ ⟨57,16,1,8,0,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row17 : acceptable 17 :=
  via_columns _ ⟨4,32,80,9,4,520⟩ ⟨57,16,21,62,57,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row18 : acceptable 18 :=
  via_columns _ ⟨4,32,65,10,32,576⟩ ⟨57,16,21,28,16,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row19 : acceptable 19 :=
  via_columns _ ⟨4,32,64,8,36,584⟩ ⟨57,16,1,42,41,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row20 : acceptable 20 :=
  via_columns _ ⟨5,48,81,11,81,640⟩ ⟨45,4,1,8,1,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row21 : acceptable 21 :=
  via_columns _ ⟨5,48,80,9,85,648⟩ ⟨45,4,21,62,56,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row22 : acceptable 22 :=
  via_columns _ ⟨5,48,65,10,113,704⟩ ⟨45,4,21,28,17,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row23 : acceptable 23 :=
  via_columns _ ⟨5,48,64,8,117,712⟩ ⟨45,4,1,42,40,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row24 : acceptable 24 :=
  via_columns _ ⟨6,33,81,11,11,768⟩ ⟨15,4,1,8,8,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row25 : acceptable 25 :=
  via_columns _ ⟨6,33,80,9,15,776⟩ ⟨15,4,21,62,49,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row26 : acceptable 26 :=
  via_columns _ ⟨6,33,65,10,43,832⟩ ⟨15,4,21,28,24,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row27 : acceptable 27 :=
  via_columns _ ⟨6,33,64,8,47,840⟩ ⟨15,4,1,42,33,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row28 : acceptable 28 :=
  via_columns _ ⟨7,49,81,11,90,896⟩ ⟨27,16,1,8,9,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row29 : acceptable 29 :=
  via_columns _ ⟨7,49,80,9,94,904⟩ ⟨27,16,21,62,48,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row30 : acceptable 30 :=
  via_columns _ ⟨7,49,65,10,122,960⟩ ⟨27,16,21,28,25,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row31 : acceptable 31 :=
  via_columns _ ⟨7,49,64,8,126,968⟩ ⟨27,16,1,42,32,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row32 : acceptable 32 :=
  via_columns _ ⟨8,64,128,256,512,0⟩ ⟨28,28,0,0,0,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row33 : acceptable 33 :=
  via_columns _ ⟨8,64,129,258,516,8⟩ ⟨28,28,20,54,57,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row34 : acceptable 34 :=
  via_columns _ ⟨8,64,144,257,544,64⟩ ⟨28,28,20,20,16,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row35 : acceptable 35 :=
  via_columns _ ⟨8,64,145,259,548,72⟩ ⟨28,28,0,34,41,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row36 : acceptable 36 :=
  via_columns _ ⟨9,80,128,256,593,128⟩ ⟨8,8,0,0,1,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row37 : acceptable 37 :=
  via_columns _ ⟨9,80,129,258,597,136⟩ ⟨8,8,20,54,56,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row38 : acceptable 38 :=
  via_columns _ ⟨9,80,144,257,625,192⟩ ⟨8,8,20,20,17,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row39 : acceptable 39 :=
  via_columns _ ⟨9,80,145,259,629,200⟩ ⟨8,8,0,34,40,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row40 : acceptable 40 :=
  via_columns _ ⟨10,65,128,256,523,256⟩ ⟨42,8,0,0,8,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row41 : acceptable 41 :=
  via_columns _ ⟨10,65,129,258,527,264⟩ ⟨42,8,20,54,49,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row42 : acceptable 42 :=
  via_columns _ ⟨10,65,144,257,555,320⟩ ⟨42,8,20,20,24,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row43 : acceptable 43 :=
  via_columns _ ⟨10,65,145,259,559,328⟩ ⟨42,8,0,34,33,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row44 : acceptable 44 :=
  via_columns _ ⟨11,81,128,256,602,384⟩ ⟨62,28,0,0,9,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row45 : acceptable 45 :=
  via_columns _ ⟨11,81,129,258,606,392⟩ ⟨62,28,20,54,48,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row46 : acceptable 46 :=
  via_columns _ ⟨11,81,144,257,634,448⟩ ⟨62,28,20,20,25,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row47 : acceptable 47 :=
  via_columns _ ⟨11,81,145,259,638,456⟩ ⟨62,28,0,34,32,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row48 : acceptable 48 :=
  via_columns _ ⟨12,96,209,267,512,512⟩ ⟨37,12,1,8,0,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row49 : acceptable 49 :=
  via_columns _ ⟨12,96,208,265,516,520⟩ ⟨37,12,21,62,57,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row50 : acceptable 50 :=
  via_columns _ ⟨12,96,193,266,544,576⟩ ⟨37,12,21,28,16,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row51 : acceptable 51 :=
  via_columns _ ⟨12,96,192,264,548,584⟩ ⟨37,12,1,42,41,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row52 : acceptable 52 :=
  via_columns _ ⟨13,112,209,267,593,640⟩ ⟨49,24,1,8,1,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row53 : acceptable 53 :=
  via_columns _ ⟨13,112,208,265,597,648⟩ ⟨49,24,21,62,56,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row54 : acceptable 54 :=
  via_columns _ ⟨13,112,193,266,625,704⟩ ⟨49,24,21,28,17,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row55 : acceptable 55 :=
  via_columns _ ⟨13,112,192,264,629,712⟩ ⟨49,24,1,42,40,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row56 : acceptable 56 :=
  via_columns _ ⟨14,97,209,267,523,768⟩ ⟨19,24,1,8,8,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row57 : acceptable 57 :=
  via_columns _ ⟨14,97,208,265,527,776⟩ ⟨19,24,21,62,49,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row58 : acceptable 58 :=
  via_columns _ ⟨14,97,193,266,555,832⟩ ⟨19,24,21,28,24,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row59 : acceptable 59 :=
  via_columns _ ⟨14,97,192,264,559,840⟩ ⟨19,24,1,42,33,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row60 : acceptable 60 :=
  via_columns _ ⟨15,113,209,267,602,896⟩ ⟨7,12,1,8,9,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row61 : acceptable 61 :=
  via_columns _ ⟨15,113,208,265,606,904⟩ ⟨7,12,21,62,48,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row62 : acceptable 62 :=
  via_columns _ ⟨15,113,193,266,634,960⟩ ⟨7,12,21,28,25,28⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row63 : acceptable 63 :=
  via_columns _ ⟨15,113,192,264,638,968⟩ ⟨7,12,1,42,32,0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem table_check : (a : Fin 64) → acceptable a
 | 0 => row0
 | 1 => row1
 | 2 => row2
 | 3 => row3
 | 4 => row4
 | 5 => row5
 | 6 => row6
 | 7 => row7
 | 8 => row8
 | 9 => row9
 | 10 => row10
 | 11 => row11
 | 12 => row12
 | 13 => row13
 | 14 => row14
 | 15 => row15
 | 16 => row16
 | 17 => row17
 | 18 => row18
 | 19 => row19
 | 20 => row20
 | 21 => row21
 | 22 => row22
 | 23 => row23
 | 24 => row24
 | 25 => row25
 | 26 => row26
 | 27 => row27
 | 28 => row28
 | 29 => row29
 | 30 => row30
 | 31 => row31
 | 32 => row32
 | 33 => row33
 | 34 => row34
 | 35 => row35
 | 36 => row36
 | 37 => row37
 | 38 => row38
 | 39 => row39
 | 40 => row40
 | 41 => row41
 | 42 => row42
 | 43 => row43
 | 44 => row44
 | 45 => row45
 | 46 => row46
 | 47 => row47
 | 48 => row48
 | 49 => row49
 | 50 => row50
 | 51 => row51
 | 52 => row52
 | 53 => row53
 | 54 => row54
 | 55 => row55
 | 56 => row56
 | 57 => row57
 | 58 => row58
 | 59 => row59
 | 60 => row60
 | 61 => row61
 | 62 => row62
 | 63 => row63
 | ⟨n+64,h⟩ => by omega
theorem vanish (p : Gate) (k : Label) (h : label p.table = 0 ∨ label p.table = k) :
    parity k p.table = false := by
  obtain ⟨l,t⟩ := normalize_consts p.left p.right p.leftConst p.rightConst
  obtain ⟨q,z⟩ := table_check p.left.toFin p.right.toFin
  change label p.table = _ at l
  change tests p.table = _ at t
  rcases h with h | rfl
  · have hz : ∀ j : Fin 6, (0 : Tests).getLsbD j.val = false := by decide
    exact (show parity k p.table = _ from congrArg (fun u : Tests => u.getLsbD (color k).val) (t.trans (z (l.symm.trans h)))).trans (hz _)
  · simpa only [parity,t,l] using q

inductive Readout (gates : List Gate) : Table → Prop where
  | affine (r : BitVec 6) (c : Bool) : Readout gates (aff r c)
  | gate {p : Gate} (h : p ∈ gates) : Readout gates p.table
  | add {a b : Table} : Readout gates a → Readout gates b → Readout gates (a ^^^ b)

private theorem missing (gs : List Gate) (k : Label)
    (noneOther : ∀ p ∈ gs, label p.table = 0 ∨ label p.table = k)
    {v : Table} (h : Readout gs v) : parity k v = false := by
  induction h with
  | affine r c => simp [parity,(aff_zero r c).2]
  | gate hp => exact vanish _ k (noneOther _ hp)
  | add _ _ ih jh => simp [parity_add,ih,jh]

/-- Any list of six-input affine products spanning the five actual truth
tables contains two products with different nonzero quotient labels. -/
theorem select_two (gs : List Gate) (spans : ∀ i, Readout gs (target i)) :
    ∃ p ∈ gs, ∃ q ∈ gs,
      label p.table ≠ 0 ∧ label q.table ≠ 0 ∧ label p.table ≠ label q.table := by
  classical
  have other (k : Label) : ∃ p ∈ gs, label p.table ≠ 0 ∧ label p.table ≠ k := by
    apply Classical.byContradiction
    intro single
    have h (p) (hp : p ∈ gs) : label p.table = 0 ∨ label p.table = k := by
      by_cases hz : label p.table = 0
      · exact Or.inl hz
      · exact Or.inr (Classical.byContradiction (fun ne => single ⟨p,hp,hz,ne⟩))
    obtain ⟨i,hi⟩ := separated_target k
    exact Bool.noConfusion ((missing gs k h (spans i)).symm.trans hi)
  obtain ⟨p,hp,z,_⟩ := other 0
  obtain ⟨q,hq,w,ne⟩ := other (label p.table)
  exact ⟨p,hp,q,hq,z,w,Ne.symm ne⟩

def targetSum (r : BitVec 5) : Table :=
  (if r[0] then target 0 else 0) ^^^ (if r[1] then target 1 else 0) ^^^
  (if r[2] then target 2 else 0) ^^^ (if r[3] then target 3 else 0) ^^^
  (if r[4] then target 4 else 0)

theorem sum_zero (r : BitVec 5) : label (targetSum r) = 0 := by
  have finite : ∀ j : Fin 32, label (targetSum (.ofFin j)) = 0 := by decide
  exact finite r.toFin

theorem sum_aff_only (r : BitVec 5) (a : BitVec 6) (c : Bool) :
    targetSum r = aff a c → r = 0 := by
  have eq : ∀ m : Fin 32, ∀ v : Fin 64, ∀ b : Bool,
      targetSum (.ofFin m) = aff (.ofFin v) b → (BitVec.ofFin m : BitVec 5) = 0 := by decide
  exact eq r.toFin a.toFin c

/-- There is no affine relation between five target readouts and the two
selected products, with even the coefficients of both products quantified. -/
theorem relation_zero {p q : Gate} (hp : label p.table ≠ 0)
    (hq : label q.table ≠ 0) (hd : label p.table ≠ label q.table)
    (r : BitVec 5) (g h : Bool) (a : BitVec 6) (c : Bool)
    (rel : (targetSum r ^^^ (if g then p.table else 0) ^^^ (if h then q.table else 0)) = aff a c) :
    r = 0 ∧ g = false ∧ h = false := by
  have z := congrArg label rel
  have l0 : label 0 = 0 := by decide
  have t0 (x : Table) : x ^^^ 0 = x  := @BitVec.xor_zero _ x
  have a0 (x : Label) : x ^^^ 0 = x  := @BitVec.xor_zero _ x
  have b0 (x : Label) : (0 : Label) ^^^ x = x := @BitVec.zero_xor _ x
  have nz (x y : Label) (e : x ^^^ y = 0) : x = y := by
    have h := congrArg (fun z => z ^^^ y) e
    simpa only [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero,b0] using h
  cases g <;> cases h
  · exact ⟨sum_aff_only _ _ _ (by simpa only [Bool.false_eq_true,ite_false,t0] using rel),rfl,rfl⟩
  · apply False.elim; apply hq
    simpa only [Bool.false_eq_true,ite_false,ite_true,label_add,sum_zero,l0,aff_zero,a0,b0] using z
  · apply False.elim; apply hp
    simpa only [Bool.false_eq_true,ite_false,ite_true,label_add,sum_zero,l0,aff_zero,a0,b0] using z
  · apply False.elim; apply hd; apply nz
    simpa only [ite_true,label_add,sum_zero,aff_zero,b0] using z

#print axioms select_two
#print axioms relation_zero
end FiveGateSelection
