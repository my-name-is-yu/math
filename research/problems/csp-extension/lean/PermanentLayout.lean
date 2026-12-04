import PermanentJobs

noncomputable section
namespace PermanentMod.Layout
open Jobs Finset Equiv WeightedCSP Groundwork Groundwork.Prog WeightedCSP.Input

/-- Unsorted endpoints; kind 0 equality, 1 B, 2 U, 3 ascending, 4 descending. -/
abbrev Row := ℕ × ℕ × ℕ
abbrev Record := ℕ × ℕ × ℤ × List Row

def kind {a} (E : Pattern a) :
    Chain.Index (Shape.extra E) (Shape.Checks E) → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr (.inl _)) => 1
  | .inl (.inr (.inr _)) => 2
  | .inr (.inl _) => 3
  | .inr (.inr _) => 4

def record {k} (q : Job k) : Record :=
  let e := E q
  let v := Fintype.equivFin (Chain.Port (Shape.extra e))
  let f := Fintype.equivFin (Chain.Index (Shape.extra e) (Shape.Checks e))
  (Chain.nVar (Shape.extra e),q.1.val,mulWeight q,List.ofFn fun j =>
    let d := f.symm j
    let p := Chain.ends (Shape.extra e) (Shape.turn (pi q)) (Shape.slots e) d
    ((v p.1).val,(v p.2).val,kind e d))

theorem vertices {k} (q : Job k) : (record q).1=4*q.1.val := (Shape.var_count _).trans (congrArg (4*·) q.2.2.1.property)
theorem rows {k} (q : Job k) : (record q).2.2.2.length=6*q.1.val := by
  simp only [record,List.length_ofFn]
  exact (Shape.fac_count _).trans (congrArg (6*·) q.2.2.1.property)

def chooseWeight (kind b u x y : ℕ) : ℤ :=
  if kind=0 then (if x=y then 1 else 0) else if kind=1 then b else if kind=2 then u
  else if kind=3 then (if x<y then 1 else 0) else (if y<x then 1 else 0)

def factor {N : ℕ} (B U : Square N ℕ) {v : ℕ} (r : Row) (a b : Fin v)
    := Factors.binary a b fun x y => chooseWeight r.2.2 (B x y) (U x y) x y

theorem record_factor {N k : ℕ} (B U : Square N ℕ) (q : Job k)
    (j : Fin (Chain.nFac (C:=Shape.Checks (E q)) (Shape.extra (E q)))) :
    let r := (record q).2.2.2[j.val]'(by simpa only [record,List.length_ofFn] using j.isLt)
    ∃ (a b : Fin (record q).1), a.val=r.1 ∧ b.val=r.2.1 ∧
      factor B U r a b =
      Shape.tables (B.map ((↑) : ℕ→ℤ)) (U.map ((↑) : ℕ→ℤ)) (E q) (pi q) j := by
  simp only [record,List.getElem_ofFn,Fin.eta]
  refine ⟨_,_,rfl,rfl,?_⟩
  dsimp only [Shape.tables,Chain.tables,factor]
  congr 1
  let d := (Fintype.equivFin (Chain.Index (Shape.extra (E q)) (Shape.Checks (E q)))).symm j
  change (fun x y => chooseWeight (kind (E q) d) _ _ _ _) = Chain.weight _ _ _ d
  funext x y
  rcases d with (e|(i|i))|(e|e) <;> simp [kind,chooseWeight,Chain.weight,Shape.unaryPair,Shape.order,Fin.ext_iff]

def block (k : ℕ) := 5 + 18*k
def jobAt (k j : ℕ) : Record :=
  if h : j<jobs k then record ((Fintype.equivFin (Job k)).symm ⟨j,h⟩) else (0,0,0,[])
def rowAt (r : Record) (j : ℕ) : ℕ :=
  let v := (r.2.2.2).getD (j/3) (0,0,0)
  if j%3=0 then v.1 else if j%3=1 then v.2.1 else v.2.2
def fieldAt (r : Record) (j : ℕ) : ℕ :=
  if j=0 then r.1 else if j=1 then r.2.2.2.length else if j=2 then r.2.2.1.natAbs
  else if j=3 then (decide (r.2.2.1<0)).toNat else if j=4 then r.2.1 else rowAt r (j-5)
def contents (k : ℕ) := List.ofFn fun j : Fin (jobs k * block k) => fieldAt (jobAt k (j.val/block k)) (j.val%block k)

def bitsFor (l : List ℕ) := 1+l.sum
def body (k : ℕ) := ((contents k).map (toWord (bitsFor (contents k)))).flatten
def advice (k : ℕ) : Word :=
  Serial.header k (Serial.header (jobs k) (Serial.header (bitsFor (contents k)) (body k)))
def frame (k : ℕ) := Serial.header (advice k).length (advice k)

def infoPart (w : Word) := (tail w).take (field w)
def raw (w : Word) := (tail w).drop (field w)
def prec (w : Word) := field (infoPart w)
def count (w : Word) := field (tail (infoPart w))
def width (w : Word) := field (tail (tail (infoPart w)))
def tableData (w : Word) := tail (tail (tail (infoPart w)))
def natAt (w : Word) (b i : ℕ) := ofWord ((w.drop (i*b)).take b)
def get (w : Word) (j r : ℕ) := min (natAt (tableData w) (width w) (j*block (prec w)+r)) (width w)

theorem framing (k : ℕ) (x : Word) :
    infoPart (frame k++x)=advice k ∧ raw (frame k++x)=x := by
  have eq : frame k++x=Serial.header (advice k).length (advice k++x) := by simp [frame,Serial.header]
  simp [infoPart,raw,eq]

@[simp] theorem prec_frame (k : ℕ) (x : Word) : prec (frame k++x)=k := by simp [prec,(framing k x).1,advice]
@[simp] theorem count_frame (k : ℕ) (x : Word) : count (frame k++x)=jobs k := by simp [count,(framing k x).1,advice]

theorem natAt_flat {l : List ℕ} {b j : ℕ} (hj : j<l.length) (hb : l[j]<2^b) :
    natAt ((l.map (toWord b)).flatten) b j = l[j] := by
  obtain ⟨rest,eq⟩ := Raw.drops l (toWord b) b (fun i => length_toWord b i) hj
  rw [← List.flatMap_def]
  unfold natAt
  rw [eq,List.take_left' (length_toWord ..),ofWord_toWord hb]

theorem get_frame {k : ℕ} (x : Word) (j : Fin (jobs k)) (r : ℕ) (hr : r<block k) :
    get (frame k++x) j r=fieldAt (record ((Fintype.equivFin (Job k)).symm j)) r := by
  have pos : 0<block k := by unfold block; omega
  have lt : j.val*block k+r<jobs k*block k :=
    (Nat.add_lt_add_left hr _).trans_le (by rw [←Nat.succ_mul]; gcongr; exact j.isLt)
  have hj : j.val*block k+r<(contents k).length := by simpa [contents] using lt
  have bound := List.single_le_sum (fun i _ => Nat.zero_le i) _ (List.getElem_mem hj)
  have hb : (contents k)[j.val*block k+r]<2^(bitsFor (contents k)) := by
    apply lt_of_le_of_lt (b:=(contents k).sum)
    · simpa using bound
    · exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by unfold bitsFor; omega))
  simp only [get,prec_frame,width,tableData,(framing k x).1,advice,Serial.tail_prefix,Serial.field_prefix,body]
  rw [natAt_flat hj hb,min_eq_left (by unfold bitsFor; omega)]
  have dv : (j.val*block k+r)/block k=j.val := by rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt hr,zero_add]
  simp only [contents,List.getElem_ofFn,dv,jobAt,dif_pos j.isLt,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hr]

end PermanentMod.Layout
