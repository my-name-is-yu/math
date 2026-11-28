import Exceptional
import Flatten

/-! Connect the six-bit flat lower certificate to arbitrary lists of binary
AND gates whose available wires have degree at most two. -/
namespace SevenInputLifts.SemanticLower
open Radical
open Semantic
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def decode (x : V) : Cube 7 := (x[0],x[1],x[2],x[3],x[4],x[5],x[6],())
def encode (p : Cube 7) : V :=
  let (a,b,c,d,e,f,g,_) := p
  BitVec.ofBoolListLE [a,b,c,d,e,f,g]

private theorem encoding : ∀ i : Fin 128, encode (decode (.ofFin i)) = .ofFin i := by decide

private theorem add_decode (x y : V) : decode (x ^^^ y) = shift 7 (decode x) (decode y) := by
  simp only [decode,shift,BitVec.getElem_xor]; rfl

private theorem affine_equation {f : Fn 7} (h : Affine f) (x y : V) :
    (f (decode (x ^^^ y)) ^^ f (decode x)) = (f (decode y) ^^ f (decode 0)) := by
  have e := h (decode y) (decode x)
  simp only [delta,← add_decode,shift_origin] at e
  exact e

private def pack (f : Fin 6 → Bool) : Sig :=
  BitVec.ofBoolListLE [f 0,f 1,f 2,f 3,f 4,f 5]

private theorem pack_bit (f : Fin 6 → Bool) (i : Fin 6) :
    (pack f).getLsbD i.val = f i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases h with h|h|h|h|h|h <;> subst i <;> simp only [pack,BitVec.getLsbD_ofBoolListLE] <;> rfl

private theorem pack_ext (a b : Sig) (h : ∀ i : Fin 6, a.getLsbD i.val = b.getLsbD i.val) :
    a = b := BitVec.eq_of_getLsbD_eq_iff.mpr (fun i hi => h ⟨i,hi⟩)

private def packed (fs : Fin 6 → Fn 7) (x : V) := pack (fun i => fs i (decode x))
private def center (fs : Fin 6 → Fn 7) (x : V) := packed fs x ^^^ packed fs 0

private theorem centered_linear (fs : Fin 6 → Fn 7) (h : ∀ i, Affine (fs i)) :
    Linear (center fs) := by
  intro x y
  apply pack_ext
  intro i
  simp only [center,packed,BitVec.getLsbD_xor,pack_bit]
  have e := affine_equation (h i) x y
  revert e
  generalize fs i (decode (x ^^^ y)) = a
  generalize fs i (decode x) = b
  generalize fs i (decode y) = c
  generalize fs i (decode 0) = d
  decide +revert

private theorem dot_single : ∀ (i : Fin 6) (v : Fin 64),
    parity (((1 : Sig) <<< i.val) &&& BitVec.ofFin v) = (BitVec.ofFin (w := 6) v).getLsbD i.val := by decide

private theorem dot_add (a b m : Sig) :
    parity ((a ^^^ b) &&& m) = (parity (a &&& m) ^^ parity (b &&& m)) := by
  have e : (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
    apply pack_ext; intro i
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_xor]
    cases m.getLsbD i.val <;> simp
  rw [e]
  have tbl : ∀ x y : Fin 64, parity (BitVec.ofFin x ^^^ BitVec.ofFin y) =
      (parity (.ofFin x) ^^ parity (.ofFin y)) := by decide
  exact tbl (a &&& m).toFin (b &&& m).toFin

private theorem flat_factors {gs : List (Fn 7)} (h : Circuit true gs) :
    ∀ g ∈ gs, ∃ l r, Affine l ∧ Affine r ∧ g = prod l r := by
  induction h with
  | empty => simp
  | @step old l r _ _ _ aff ih =>
    intro g hg
    rcases List.mem_cons.mp hg with heq | hm
    · exact ⟨l,r,(aff rfl).1,(aff rfl).2,heq⟩
    · exact ih g hm

private def zeroFn : Fn 7 := fun _ => false
private theorem affine_zero : Affine zeroFn := fun _ _ => rfl

private def slot (gs : List (Fn 7)) (i : Fin 6) := gs[i.val]?.getD zeroFn

private theorem six_slots {gs : List (Fn 7)} (h : Circuit true gs) (i : Fin 6) :
    ∃ l r, Affine l ∧ Affine r ∧ slot gs i = prod l r := by
  cases heq : gs[i.val]? with
  | none => exact ⟨zeroFn,zeroFn,affine_zero,affine_zero,by rw [slot,heq]; rfl⟩
  | some g =>
    have hm := (List.mem_iff_getElem?).mpr ⟨i.val,heq⟩
    simpa only [slot,heq,Option.getD_some] using flat_factors h g hm

private theorem bit_correction (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide +revert

private theorem read_wire {gs : List (Fn 7)} (length : gs.length ≤ 6)
    (left right : Fin 6 → Fn 7) (representation : ∀ i, slot gs i = prod (left i) (right i))
    {f : Fn 7} (wire : Available gs f) :
    ∃ m : Sig, ∃ offset : Fn 7, Affine offset ∧ ∀ x,
      f (decode x) = (parity (m &&& (packed left x &&& packed right x)) ^^ offset (decode x)) := by
  induction wire with
  | @affine p hp =>
    exact ⟨0,p,hp,by intro x; simp [parity]⟩
  | @gate p hp =>
    obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp hp
    let i : Fin 6 := ⟨j,by omega⟩
    have pos : slot gs i = p := by simp [slot,i,hj,e]
    refine ⟨1 <<< i.val,zeroFn,affine_zero,?_⟩
    intro x
    rw [← pos,representation]
    have bit := dot_single i (packed left x &&& packed right x).toFin
    rw [show parity ((1 <<< i.val) &&& (packed left x &&& packed right x)) =
      (packed left x &&& packed right x).getLsbD i.val from bit]
    simp only [packed,BitVec.getLsbD_and,pack_bit,prod,zeroFn,Bool.xor_false]
  | add _ _ ih jh =>
    obtain ⟨a,p,hp,he⟩ := ih
    obtain ⟨b,q,hq,ef⟩ := jh
    refine ⟨a ^^^ b,plus p q,affine_plus hp hq,?_⟩
    intro x
    simp only [plus,he,ef,dot_add]
    exact bit_correction ..

private def tag (a b c : Bool) : Tag :=
  BitVec.ofBool c ++ BitVec.ofBool b ++ BitVec.ofBool a

private theorem tag_xor (a b c d e f : Bool) :
    tag a b c ^^^ tag d e f = tag (a ^^ d) (b ^^ e) (c ^^ f) := by decide +revert

private theorem tag_parts (t : Tag) : tag (t.getLsbD 0) (t.getLsbD 1) (t.getLsbD 2) = t := by
  have h : ∀ t : Fin 8, tag ((BitVec.ofFin t : Tag).getLsbD 0)
      ((BitVec.ofFin t : Tag).getLsbD 1) ((BitVec.ofFin t : Tag).getLsbD 2) = BitVec.ofFin t := by decide
  exact h t.toFin

private theorem polar_zero {p : Fn 7} (h : Affine p) (x y : V) :
    (p (decode x) ^^ p (decode y) ^^ p (decode (x ^^^ y)) ^^ p (decode 0)) = false := by
  have e := affine_equation h x y
  revert e
  generalize p (decode x) = a; generalize p (decode y) = b
  generalize p (decode (x ^^^ y)) = c; generalize p (decode 0) = d
  decide +revert

def componentFn (k : Fin 8) (i : Fin 3) : Fn 7 :=
  fun x => (Exceptional.target k (encode x)).getLsbD i.val

private theorem reassemble (t : Tag) (m : Fin 3 → Sig) (g : Sig) (o : Fin 3 → Bool)
    (h : ∀ i : Fin 3, t.getLsbD i.val = (parity (m i &&& g) ^^ o i)) :
    t = readout (m 0) (m 1) (m 2) g ^^^ tag (o 0) (o 1) (o 2) := by
  change t = tag _ _ _ ^^^ _
  rw [tag_xor]
  calc
    t = tag (t.getLsbD 0) (t.getLsbD 1) (t.getLsbD 2) := (tag_parts t).symm
    _ = _ := by rw [← h 0, ← h 1, ← h 2]; rfl

private theorem uncenter (fs : Fin 6 → Fn 7) (x : V) :
    center fs x ^^^ packed fs 0 = packed fs x := by
  simp only [center,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]

private theorem excludes_flat (k : Fin 8) (gs : List (Fn 7)) (hs : Circuit true gs)
    (hlen : gs.length ≤ 6) (read : ∀ i, Available gs (componentFn k i)) : False := by
  classical
  let left i := Classical.choose (six_slots hs i)
  let right i := Classical.choose (Classical.choose_spec (six_slots hs i))
  have h (i) : Affine (left i) ∧ Affine (right i) ∧ slot gs i = prod (left i) (right i) :=
    Classical.choose_spec (Classical.choose_spec (six_slots hs i))
  have comp (i) := read_wire hlen left right (fun j => (h j).2.2) (read i)
  let masks i := Classical.choose (comp i)
  let off i := Classical.choose (Classical.choose_spec (comp i))
  have hx (i) : Affine (off i) ∧ ∀ x, componentFn k i (decode x) =
      (parity (masks i &&& (packed left x &&& packed right x)) ^^ off i (decode x)) :=
    Classical.choose_spec (Classical.choose_spec (comp i))
  let offs (x : V) := tag (off 0 (decode x)) (off 1 (decode x)) (off 2 (decode x))
  apply Exceptional.no_six_flat k (masks 0) (masks 1) (masks 2) (packed left 0) (packed right 0)
    (center left) (center right) (centered_linear _ (fun i => (h i).1))
    (centered_linear _ (fun i => (h i).2.1)) offs
  · intro x y; simp only [offs,tag_xor, polar_zero (hx 0).1,polar_zero (hx 1).1,polar_zero (hx 2).1]; rfl
  · intro x
    have he (i) := (hx i).2 x
    have ec : encode (decode x) = x := encoding x.toFin
    simp only [componentFn,ec] at he
    rw [uncenter,uncenter]
    exact reassemble (Exceptional.target k x) masks (packed left x &&& packed right x)
      (fun i => off i (decode x)) he

/-- Each of the eight maps excludes every semantic quadratic circuit with
at most six AND gates in the gate-reuse model of Semantic.Circuit. -/
theorem no_six_semantic (k : Fin 8) (gs : List (Fn 7)) (built : Circuit false gs)
    (size : gs.length ≤ 6) (quad : ∀ g ∈ gs, Quadratic g) :
    ¬ (∀ i, Available gs (componentFn k i)) :=
  lower_to_quadratic (componentFn k) 6 (excludes_flat k) gs built size quad

#print axioms no_six_semantic
end SevenInputLifts.SemanticLower
