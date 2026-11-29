import Flatten
import Witness

namespace EightInputLifts.Projection
open SevenInputLifts.Semantic

def row {I : Type} (fields : I → Bool) : List I → Bool
  | [] => false
  | i :: is => fields i ^^ row fields is

def output {I : Type} (f : I → Fn n) (is : List I) : Fn n := fun x => row (fun i => f i x) is

private theorem collect_last {g : Fn n} {old : List (Fn n)} (h : Available (g::old) f) :
    ∃ r : Fn n, ∃ c : Bool, Available old r ∧ ∀ x, f x = (r x ^^ (c && g x)) := by
  induction h with
  | affine ha => exact ⟨_,false,.affine ha,by simp⟩
  | gate hg =>
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨fun _ => false,true,.affine (by intro u x; rfl),by simp⟩
    · exact ⟨_,false,.gate hg,by simp⟩
  | add _ _ ih jh =>
    obtain ⟨r,c,hr,er⟩ := ih
    obtain ⟨s,d,hs,es⟩ := jh
    refine ⟨plus r s,c ^^ d,.add hr hs,?_⟩
    intro x
    rw [plus,er,es,plus]
    have sh (u v z a b : Bool) :
      ((u ^^ (a && z)) ^^ (v ^^ (b && z))) = (u ^^ v ^^ ((a ^^ b) && z)) := by decide +revert
    exact sh ..

/-- Every linear output projection annihilating the last readout column
is available before the last gate. The same column works for all projections. -/
theorem cancel_last {I : Type} {g : Fn n} {ds : List (Fn n)} (f : I → Fn n)
    (h : ∀ i, Available (g::ds) (f i)) :
    ∃ col : I → Bool, ∀ is, row col is = false → Available ds (output f is) := by
  classical
  let r i := Classical.choose (collect_last (h i))
  let c i := Classical.choose (Classical.choose_spec (collect_last (h i)))
  have spec i : Available ds (r i) ∧ ∀ x, f i x = (r i x ^^ (c i && g x)) :=
    Classical.choose_spec (Classical.choose_spec (collect_last (h i)))
  refine ⟨c,?_⟩
  intro is zero
  have av : Available ds (output r is) := by
    clear zero
    induction is with
    | nil => exact .affine (by intro u x; rfl)
    | cons i is ih => exact .add (spec i).1 ih
  have e (x) : output f is x = (output r is x ^^ (row c is && g x)) := by
    clear zero av
    induction is with
    | nil => rfl
    | cons i is ih =>
      change (f i x ^^ output f is x) = ((r i x ^^ output r is x) ^^ ((c i ^^ row c is) && g x))
      rw [(spec i).2,ih]
      have sh (a b u v w : Bool) : ((a ^^ (u && w)) ^^ (b ^^ (v && w))) =
        ((a ^^ b) ^^ ((u ^^ v) && w)) := by decide +revert
      exact sh ..
  have eq : output f is = output r is := funext fun x => by simp [e x,zero]
  exact eq ▸ av

abbrev K := BitVec 4
abbrev mul := Witness.fieldMul
def pack (f : Fin 4 → Bool) : K := BitVec.ofBoolListLE [f 0,f 1,f 2,f 3]
private theorem unpack (f : Fin 4 → Bool) (i : Fin 4) : (pack f).getLsbD i.val = f i := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases h with h|h|h|h <;> subst i <;> simp only [pack,BitVec.getLsbD_ofBoolListLE] <;> rfl

def bits (a : K) : Cube 4 := (a[0],a[1],a[2],a[3],())
def unbits (x : Cube 4) : K := let (a,b,c,d,_) := x; BitVec.ofBoolListLE [a,b,c,d]
private theorem unbits_bits (a : K) : unbits (bits a) = a := by
  have table : ∀ a : Fin 16, unbits (bits (.ofFin a)) = .ofFin a := by decide
  exact table a.toFin
private theorem bits_unbits (x : Cube 4) : bits (unbits x) = x := by
  rcases x with ⟨a,b,c,d,⟨⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
private theorem bits_add (a b : K) : bits (a ^^^ b) = shift 4 (bits a) (bits b) := by
  simp only [bits,shift,BitVec.getElem_xor]; rfl

def low (x : Cube 8) : K := unbits (x.1,x.2.1,x.2.2.1,x.2.2.2.1,())
def high (x : Cube 8) : K := unbits x.2.2.2.2
def pair (a b : K) : Cube 8 := (a[0],a[1],a[2],a[3],bits b)
private theorem low_pair (a b : K) : low (pair a b) = a := unbits_bits a
private theorem high_pair (a b : K) : high (pair a b) = b := unbits_bits b
private theorem parts (x : Cube 8) : pair (low x) (high x) = x := by
  rcases x with ⟨a,b,c,d,r⟩
  have l := bits_unbits (a,b,c,d,())
  have h := bits_unbits r
  simp only [pair,low,high] at *
  rw [h]
  exact congrArg (fun z : Cube 4 => (z.1,z.2.1,z.2.2.1,z.2.2.2.1,r) : Cube 4 → Cube 8) l
private theorem pair_add (a b c d : K) : shift 8 (pair a b) (pair c d) =
    pair (a ^^^ c) (b ^^^ d) := by
  simp only [pair,shift,BitVec.getElem_xor,bits]; rfl

def scale (s : K) (x : Cube 8) := pair (mul s (low x)) (high x)
private theorem scale_shift (s : K) (x y : Cube 8) :
    scale s (shift 8 x y) = shift 8 (scale s x) (scale s y) := by
  have distributive : ∀ a b c : Fin 16, mul (.ofFin a) (.ofFin b ^^^ .ofFin c) =
      (mul (.ofFin a) (.ofFin b) ^^^ mul (.ofFin a) (.ofFin c)) := by decide
  rw [←parts x,←parts y,pair_add]
  simp only [scale,low_pair,high_pair,pair_add]
  rw [show mul s (low x ^^^ low y) = (mul s (low x) ^^^ mul s (low y)) from
    distributive s.toFin (low x).toFin (low y).toFin]
private theorem scale_zero (s : K) : scale s (origin 8) = origin 8 := by
  have h : ∀ s : Fin 16, mul (.ofFin s) 0 = 0 := by decide
  change pair (mul s 0) 0 = origin 8
  rw [show mul s 0 = 0 from h s.toFin]
  rfl

private theorem pull_aff (s : K) {f : Fn 8} (h : Affine f) : Affine (f ∘ scale s) := by
  intro u x
  simpa only [delta,Function.comp_apply,scale_shift,scale_zero] using h (scale s u) (scale s x)
private def pull (s : K) (f : Fn 8) := f ∘ scale s
private theorem pull_wire (s : K) {ds : List (Fn 8)} (h : Available ds f) :
    Available (ds.map (pull s)) (pull s f) := by
  induction h with
  | affine h => exact .affine (pull_aff s h)
  | gate h => exact .gate (List.mem_map_of_mem h)
  | add _ _ ih jh => exact .add ih jh
private theorem pull_circuit (s : K) {ds : List (Fn 8)} (h : Circuit false ds) :
    Circuit false (ds.map (pull s)) := by
  induction h with
  | empty => exact .empty
  | step _ a b _ ih => exact .step ih (pull_wire s a) (pull_wire s b) (by intro he; cases he)

def component (i : Fin 4) : Fn 8 := fun x => (mul (low x) (high x)).getLsbD i.val
def three (i : Fin 3) : Fn 8 := component ⟨i.val,by omega⟩

def masks (t : K) (i : Fin 3) : List (Fin 4) :=
  (List.finRange 4).filter fun j => (mul t (1#4 <<< j.val)).getLsbD i.val

-- t sends a nonzero removed output column to bit 3. s undoes the changed
-- field scale on the first operand. Tables are validated below in the kernel.
def coefficient (w : K) : K :=
  match w.toNat with
  | 0 => 1
  | 1 => 8
  | 2 => 4
  | 3 => 9
  | 4 => 2
  | 5 => 7
  | 6 => 13
  | 7 => 5
  | 8 => 1
  | 9 => 3
  | 10 => 10
  | 11 => 14
  | 12 => 15
  | 13 => 6
  | 14 => 11
  | _ => 12
def inverseScale (w : K) : K :=
  match w.toNat with
  | 0 => 1
  | 1 => 15
  | 2 => 13
  | 3 => 2
  | 4 => 9
  | 5 => 6
  | 6 => 4
  | 7 => 11
  | 8 => 1
  | 9 => 14
  | 10 => 12
  | 11 => 3
  | 12 => 8
  | 13 => 7
  | 14 => 5
  | _ => 10

set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem erase_column : ∀ (c : Fin 16) (i : Fin 3),
    row (fun j : Fin 4 => (BitVec.ofFin c : K).getLsbD j.val) (masks (coefficient (.ofFin c)) i) = false := by decide
private theorem replay : ∀ (c a b : Fin 16) (i : Fin 3),
    row (fun j : Fin 4 => (mul (mul (inverseScale (.ofFin c)) (.ofFin a)) (.ofFin b)).getLsbD j.val)
      (masks (coefficient (.ofFin c)) i) = (mul (.ofFin a) (.ofFin b)).getLsbD i.val := by decide

/-- An actual (k+1)-gate unrestricted circuit for complete field multiplication
induces a k-gate circuit for the fixed low-three-bit projection, regardless
of the last gate's nonlinear operands or its output coefficients. -/
theorem field_drop_last {g : Fn 8} {ds : List (Fn 8)} (built : Circuit false (g::ds))
    (all : ∀ i, Available (g::ds) (component i)) :
    ∃ smaller : List (Fn 8), Circuit false smaller ∧ smaller.length = ds.length ∧
      ∀ i, Available smaller (three i) := by
  obtain ⟨col,drop⟩ := cancel_last component all
  let c := pack col
  let s := inverseScale c
  have tail : Circuit false ds := by cases built; assumption
  refine ⟨ds.map (pull s),pull_circuit s tail,by simp,?_⟩
  intro i
  let idx := masks (coefficient c) i
  have vanish : row col idx = false := by
    have eq : col = fun j : Fin 4 => c.getLsbD j.val := funext fun j => (unpack col j).symm
    calc
      row col idx = row (fun j : Fin 4 => c.getLsbD j.val) idx := congrArg (fun f => row f idx) eq
      _ = false := erase_column c.toFin i
  have eq : pull s (output component idx) = three i := by
    funext x
    simpa only [pull,Function.comp_apply,output,component,scale,low_pair,high_pair,three,s,idx]
      using replay c.toFin (low x).toFin (high x).toFin i
  exact eq ▸ pull_wire s (drop idx vanish)

#print axioms cancel_last
#print axioms field_drop_last
end EightInputLifts.Projection
