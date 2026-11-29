import Radical

namespace SevenInputLifts.RadicalFrame
open Radical

/-- A three-bit linear family of alternating forms on an arbitrary Boolean cube. -/
structure Pencil (n : Nat) where
  B : Tag → BitVec n → BitVec n → Bool
  indexAdd : ∀ a b x y, B (a ^^^ b) x y = (B a x y ^^ B b x y)
  leftAdd : ∀ a x y z, B a (x ^^^ y) z = (B a x z ^^ B a y z)
  symmetric : ∀ a x y, B a x y = B a y x
  alternating : ∀ a x, B a x x = false

/-- An affine choice of radical vector u + L(i) for each nonzero component. -/
structure Frame (n : Nat) extends Pencil n where
  u : BitVec n
  L : Tag → BitVec n
  linear : ∀ a b, L (a ^^^ b) = L a ^^^ L b
  kernel : ∀ a, a ≠ 0 → ∀ y, B a (u ^^^ L a) y = false

def Frame.vector (f : Frame n) (a : Tag) := f.u ^^^ f.L a

private theorem bool_cancel (p q : Bool) : (p ^^ q) = false → p = q := by decide +revert
private theorem bool_cross (p q r s : Bool) :
    (p ^^ s) = ((p ^^ q) ^^ (r ^^ s)) → q = r := by decide +revert

private theorem same (f : Frame n) (a : Tag) (x : BitVec n) : f.B a f.u x = f.B a (f.L a) x := by
  by_cases h : a = 0
  · subst a
    have zero (y : BitVec n) : f.B 0 y x = false := by
      have eqn := f.indexAdd 0 0 y x
      simpa using eqn
    rw [zero, zero]
  · exact bool_cancel _ _ ((f.leftAdd a f.u (f.L a) x).symm.trans (f.kernel a h x))

private theorem cross (f : Frame n) (a b : Tag) (x : BitVec n) :
    f.B a (f.L b) x = f.B b (f.L a) x := by
  have h := same f (a ^^^ b) x
  rw [f.linear, f.indexAdd, f.indexAdd, f.leftAdd, f.leftAdd, same f a, same f b] at h
  exact bool_cross _ _ _ _ h

private theorem zeroOnFrame (f : Frame n) (i j : Tag) : f.B i f.u (f.L j) = false := by
  rw [same, f.symmetric, cross, f.alternating]

private def T (f : Frame n) (a b c : Tag) := f.B a (f.L b) (f.L c)

private theorem eval_frame (f : Frame n) (i b c : Tag) :
    f.B i (f.vector b) (f.vector c) = T f i b c := by
  unfold Frame.vector T
  rw [f.leftAdd, f.symmetric i f.u, f.leftAdd, f.alternating, f.symmetric i (f.L c),
      zeroOnFrame, f.symmetric i (f.L b), f.leftAdd, zeroOnFrame, f.symmetric i (f.L c)]
  simp

private theorem t12 (f : Frame n) (a b c : Tag) : T f a b c = T f b a c := cross ..
private theorem t23 (f : Frame n) (a b c : Tag) : T f a b c = T f a c b := f.symmetric ..
private theorem sum2 (f : Frame n) (a b c d : Tag) :
    T f a (b ^^^ c) d = (T f a b d ^^ T f a c d) := by unfold T; rw [f.linear, f.leftAdd]
private theorem sum3 (f : Frame n) (a b c d : Tag) :
    T f a b (c ^^^ d) = (T f a b c ^^ T f a b d) := by rw [t23, sum2, t23 f a c, t23 f a d]
private theorem zero23 (f : Frame n) (a b : Tag) : T f a b b = false := f.alternating ..
private theorem zero12 (f : Frame n) (a b : Tag) : T f a a b = false := by
  rw [t23, t12, zero23]
private theorem zero13 (f : Frame n) (a b : Tag) : T f a b a = false := by rw [t12, zero23]

private theorem stars (f : Frame n) (i : Fin 7) :
    T f (star i).a (star i).b (star i).c = T f 1 2 4 := by
  have rows : T f 1 3 5 = T f 1 2 4 ∧ T f 2 3 6 = T f 1 2 4 ∧
      T f 1 2 5 = T f 1 2 4 ∧ T f 4 5 6 = T f 1 2 4 ∧
      T f 1 3 4 = T f 1 2 4 ∧ T f 2 3 4 = T f 1 2 4 := by
    have even' : T f 4 1 2 = T f 1 2 4 := (t12 ..).trans (t23 ..)
    have odd : T f 2 1 4 = T f 1 2 4 := t12 ..
    have e3 : (3 : Tag) = 1 ^^^ 2 := rfl
    have e5 : (5 : Tag) = 1 ^^^ 4 := rfl
    have e6 : (6 : Tag) = 2 ^^^ 4 := rfl
    simp only [e3,e5,e6,sum2,sum3,zero12,zero13,even',odd,
      Bool.false_xor,Bool.xor_false,and_self]
  have all : ∀ j : Fin 7, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by decide
  rcases all i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows.1
  · exact rows.2.1
  · exact rows.2.2.1
  · exact rows.2.2.2.1
  · exact rows.2.2.2.2.1
  · exact rows.2.2.2.2.2
  · rfl

/-- All seven polar evaluations in the four-radical obstruction agree.
The affine radical choice need not be unique or span four dimensions. -/
theorem star_values_agree (f : Frame n) (i : Fin 7) :
    f.B (star i).a (f.vector (star i).b) (f.vector (star i).c) =
      f.B 1 (f.vector 2) (f.vector 4) :=
  (eval_frame ..).trans ((stars ..).trans (eval_frame ..).symm)

private def choose (b : Bool) (x : BitVec n) := if b then x else 0#n

private theorem choose_xor (a b : Bool) (x : BitVec n) :
    choose (a ^^ b) x = choose a x ^^^ choose b x := by cases a <;> cases b <;> simp [choose]

private def origin (r : Tag → BitVec n) := r 1 ^^^ r 2 ^^^ r 3

private def slopes (r : Tag → BitVec n) (v : Tag) :=
  choose v[0] (origin r ^^^ r 1) ^^^ choose v[1] (origin r ^^^ r 2) ^^^
    choose v[2] (origin r ^^^ r 4)

private theorem slopes_add (r : Tag → BitVec n) (a b : Tag) :
    slopes r (a ^^^ b) = slopes r a ^^^ slopes r b := by
  simp only [slopes,BitVec.getElem_xor,choose_xor]
  ac_rfl

private theorem xor_formula (a b c d : BitVec n) :
    let u := a ^^^ b ^^^ c
    (u ^^^ (u ^^^ a) = a) ∧ (u ^^^ (u ^^^ b) = b) ∧
    (u ^^^ ((u ^^^ a) ^^^ (u ^^^ b)) = c) ∧ (u ^^^ (u ^^^ d) = d) ∧
    (u ^^^ ((u ^^^ a) ^^^ (u ^^^ d)) = b ^^^ c ^^^ d) ∧
    (u ^^^ ((u ^^^ b) ^^^ (u ^^^ d)) = a ^^^ c ^^^ d) ∧
    (u ^^^ (((u ^^^ a) ^^^ (u ^^^ b)) ^^^ (u ^^^ d)) = a ^^^ b ^^^ d) := by
  dsimp only
  repeat' constructor
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro k _
    simp only [BitVec.getLsbD_xor]
    generalize a.getLsbD k = av
    generalize b.getLsbD k = bv
    generalize c.getLsbD k = cv
    generalize d.getLsbD k = dv
    decide +revert

/-- The three independent vector equations determining the remaining masks. -/
structure ThreeSums (r : Tag → BitVec n) : Prop where
  fifth : r 5 = r 2 ^^^ r 3 ^^^ r 4
  sixth : r 6 = r 1 ^^^ r 3 ^^^ r 4
  seventh : r 7 = r 1 ^^^ r 2 ^^^ r 4

private theorem affine_of_three (r : Tag → BitVec n) (h : ThreeSums r)
    (a : Tag) (ha : a ≠ 0) : origin r ^^^ slopes r a = r a := by
  have bits : ∀ i : Fin 8, let t : Tag := .ofFin i
      t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by decide
  have rows := xor_formula (r 1) (r 2) (r 3) (r 4)
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 from bits a.toFin)
    with hz | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (ha hz).elim
  all_goals simp only [slopes, choose, BitVec.reduceGetElem, Bool.false_eq_true, ↓reduceIte,
    BitVec.xor_zero, BitVec.zero_xor]
  · exact rows.1
  · exact rows.2.1
  · exact rows.2.2.1
  · exact rows.2.2.2.1
  · exact rows.2.2.2.2.1.trans h.fifth.symm
  · exact rows.2.2.2.2.2.1.trans h.sixth.symm
  · exact rows.2.2.2.2.2.2.trans h.seventh.symm

/-- On any input dimension, three independent four-vector sums imply that
one polar evaluation determines all seven, including for nonunique radicals. -/
theorem one_star_test (P : Pencil n) (r : Tag → BitVec n)
    (radical : ∀ i, i ≠ 0 → ∀ x, P.B i (r i) x = false)
    (conditions : ThreeSums r) (i : Fin 7) : P.B (star i).a (r (star i).b) (r (star i).c) = P.B 1 (r 2) (r 4) := by
  let f : Frame n := {
    toPencil := P
    u := origin r
    L := slopes r
    linear := slopes_add r
    kernel := fun a ha x => (congrArg (fun z => P.B a z x) (affine_of_three r conditions a ha)).trans
      (radical a ha x)}
  have nonzero : ∀ j : Fin 7, (star j).b ≠ 0 ∧ (star j).c ≠ 0 := by decide
  have vector_eq (a : Tag) (ha : a ≠ 0) : f.vector a = r a := affine_of_three r conditions a ha
  simpa only [vector_eq _ (nonzero i).1,vector_eq _ (nonzero i).2,
    vector_eq 2 (by decide),vector_eq 4 (by decide)] using star_values_agree f i

private theorem xor_origin (u x y z : BitVec n) :
    (u ^^^ x) ^^^ (u ^^^ y) ^^^ (u ^^^ z) = u ^^^ (x ^^^ y ^^^ z) := by
  calc
    _ = (u ^^^ u ^^^ u) ^^^ (x ^^^ y ^^^ z) := by ac_rfl
    _ = _ := by simp

theorem star_sums (r : Tag → BitVec n) (conditions : ThreeSums r) (i : Fin 7) :
    let s := star i; r s.a ^^^ r s.b ^^^ r s.c = r s.d := by
  have table : ∀ j : Fin 7, let s := star j
      s.a ≠ 0 ∧ s.b ≠ 0 ∧ s.c ≠ 0 ∧ s.d ≠ 0 ∧ s.a ^^^ s.b ^^^ s.c = s.d := by decide
  obtain ⟨ha,hb,hc,hd,sum⟩ := table i
  change r (star i).a ^^^ r (star i).b ^^^ r (star i).c = r (star i).d
  rw [← affine_of_three r conditions _ ha, ← affine_of_three r conditions _ hb,
    ← affine_of_three r conditions _ hc, ← affine_of_three r conditions _ hd,
    xor_origin, ← slopes_add, ← slopes_add, sum]

/-- In the seven-input circuit lower bound, the seven separate star tests are
replaced by three vector sums and one bit. Radical membership and uniqueness
are explicit hypotheses, as is agreement with the actual output functions. -/
theorem no_six_from_one_bit (P : Pencil 7) (r : Tag → V) (conditions : ThreeSums r)
    (radical : ∀ i, i ≠ 0 → ∀ x, P.B i (r i) x = false)
    (unique : ∀ i, i ≠ 0 → ∀ d, d ≠ 0 → (∀ x, P.B i d x = false) → d = r i)
    (nonzero : ∀ i, i ≠ 0 → r i ≠ 0) (bit : P.B 1 (r 2) (r 4) = true)
    (target : V → Tag) (compat : ∀ i x y, P.B i x y = vectorPolar target i x y)
    (a b c u v : Sig) (l s : V → Sig) (ll : Linear l) (ls : Linear s)
    (offset : V → Tag)
    (affine : ∀ x y, offset x ^^^ offset y ^^^ offset (x ^^^ y) ^^^ offset 0 = 0)
    (computes : ∀ x, target x = readout a b c ((l x ^^^ u) &&& (s x ^^^ v)) ^^^ offset x) : False :=
  flat_lower_of_radicals ⟨P.B,r,unique,nonzero⟩ target compat
    (fun i => ⟨star_sums r conditions i, (one_star_test P r radical conditions i).trans bit⟩)
    a b c u v l s ll ls offset affine computes

#print axioms star_sums
#print axioms no_six_from_one_bit
#print axioms one_star_test
#print axioms star_values_agree
end SevenInputLifts.RadicalFrame
