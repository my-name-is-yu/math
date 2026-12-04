import HafnianCalls
import PermanentProgramTable
noncomputable section
namespace HafnianMod.Wire
open Finset WeightedCSP WeightedCSP.Input
open PermanentMod.Layout
def ct (k : ℕ) := Fintype.card (Job k)
def job {k : ℕ} (j : Fin (ct k)) : Job k := (Fintype.equivFin _).symm j
def recd {k : ℕ} (q : Job k) : Record :=
  (q.1.val,0,shapeSign q.2.1 q.2.2.val,List.ofFn fun j : Fin (Fintype.card (rowIndex q)) =>
    let r := (rowEquiv q).symm j
    ((endpoints q r).1.val,(endpoints q r).2.val,role q r))
def span (k : ℕ) := 1+∑ j : Fin (ct k),Fintype.card (rowIndex (job j))
theorem room {k : ℕ} (j : Fin (ct k)) : Fintype.card (rowIndex (job j)) < span k := by
  have hh := single_le_sum (s:=univ) (f:=fun j : Fin (ct k) => Fintype.card (rowIndex (job j))) (fun _ _ => Nat.zero_le _) (mem_univ j)
  unfold span; omega
def entry (k j : ℕ) := if h : j<ct k then recd (job ⟨j,h⟩) else (0,0,0,[])
def sheet (k : ℕ) := List.ofFn fun j : Fin (ct k * block (span k)) => fieldAt (entry k (j.val/block (span k))) (j.val%block (span k))
def headers (k : ℕ) := Serial.header (span k) (Serial.header (ct k) (Serial.header (bitsFor (sheet k))
  (((sheet k).map (Groundwork.toWord (bitsFor (sheet k)))).flatten)))
def bundle (k : ℕ) := Serial.header (headers k).length (headers k)
def programData (k : ℕ) := bundle k ++ PermanentMod.Layout.frame k
def source {N} (A : Matrix (Fin N) (Fin N) ℤ) (k : ℕ) := programData k ++ PermanentMod.input k A
theorem bundle_fields (k : ℕ) (x : Word) :
    infoPart (bundle k++x)=headers k ∧ raw (bundle k++x)=x := by
  have eq : bundle k++x=Serial.header (headers k).length (headers k++x) := by simp [bundle,Serial.header]
  simp [infoPart,raw,eq]
theorem frame_get {k : ℕ} (x : Word) (j : Fin (ct k)) (r : ℕ) (hr : r<block (span k)) :
    PermanentMod.Layout.get (bundle k++x) j r=fieldAt (recd (job j)) r := by
  have pos : 0<block (span k) := by unfold block; omega
  have lt : j.val*block (span k)+r<ct k*block (span k) :=
    (Nat.add_lt_add_left hr _).trans_le (by rw [←Nat.succ_mul]; gcongr; exact j.isLt)
  have hj : j.val*block (span k)+r<(sheet k).length := by simpa [sheet] using lt
  have bound := List.single_le_sum (fun i _ => Nat.zero_le i) _ (List.getElem_mem hj)
  have hb : (sheet k)[j.val*block (span k)+r]<2^(bitsFor (sheet k)) := by
    apply lt_of_le_of_lt (b:=(sheet k).sum)
    · simpa using bound
    · exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by unfold bitsFor; omega))
  simp only [PermanentMod.Layout.get,prec,width,tableData,(bundle_fields k x).1,headers,Serial.tail_prefix,Serial.field_prefix]
  rw [natAt_flat hj hb,min_eq_left (by unfold bitsFor; omega)]
  have dv : (j.val*block (span k)+r)/block (span k)=j.val := by rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt hr,zero_add]
  simp only [sheet,List.getElem_ofFn,dv,entry,dif_pos j.isLt,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hr]
theorem src_eq {N} (A : Matrix (Fin N) (Fin N) ℤ) (k : ℕ) :
    source A k=bundle k++PermanentMod.Program.source A k := by simp [source,programData,PermanentMod.Program.source]
@[simp] theorem raw_src {N} (A : Matrix (Fin N) (Fin N) ℤ) (k : ℕ) :
    raw (source A k)=PermanentMod.Program.source A k := by rw [src_eq,(bundle_fields ..).2]
@[simp] theorem count_src {N} (A : Matrix (Fin N) (Fin N) ℤ) (k : ℕ) :
    count (source A k)=ct k := by simp [src_eq,count,(bundle_fields ..).1,headers]
def key {N k : ℕ} (i : Fin (N/2+1)) (j : Fin (ct k)) := i.val*ct k+j.val
theorem key_index {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (i : Fin (N/2+1)) (j : Fin (ct k)) :
    (key i j)/(count (source A k))=i.val ∧ PermanentMod.Program.jVal (source A k) (key i j)=j.val := by
  rw [count_src]
  have h := Nat.zero_lt_of_lt j.isLt
  simp only [key,PermanentMod.Program.jVal,count_src,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt j.isLt,and_true]
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ h,Nat.div_eq_of_lt j.isLt,zero_add]
theorem key_field {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (i : Fin (N/2+1)) (j : Fin (ct k))
    (r : ℕ) (hr : r<block (span k)) :
    PermanentMod.Program.fget (source A k) (key i j) r=fieldAt (recd (job j)) r := by
  rw [PermanentMod.Program.fget,(key_index A i j).2,src_eq,frame_get _ j r hr]
theorem fields {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (i : Fin (N/2+1)) (j : Fin (ct k)) :
    let g:=PermanentMod.Program.fget (source A k) (key i j)
    let q:=job j
    g 0=q.1.val ∧ g 1=Fintype.card (rowIndex q) ∧ g 2=(shapeSign q.2.1 q.2.2.val).natAbs ∧
    g 3=(decide (shapeSign q.2.1 q.2.2.val<0)).toNat := by
  dsimp only
  have h (r : ℕ) (hr : r≤3) := key_field A i j r (by unfold block; omega)
  simp [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),fieldAt,recd]
theorem row_field {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (i : Fin (N/2+1)) (j : Fin (ct k))
    (r : Fin (Fintype.card (rowIndex (job j)))) :
    let q:=job j
    let e:=(rowEquiv q).symm r
    let g:=PermanentMod.Program.fget (source A k) (key i j)
    g (5+3*r.val)=(endpoints q e).1.val ∧ g (6+3*r.val)=(endpoints q e).2.val ∧ g (7+3*r.val)=role q e := by
  dsimp only
  have h₀ := room j
  have hr : r.val < (recd (job j)).2.2.2.length := by simpa [recd] using r.isLt
  have h (s : ℕ) (hs : s≤2) : 5+3*r.val+s<block (span k) := by unfold block; omega
  have div (s : ℕ) (hs : s≤2) : (3*r.val+s)/3=r.val := by omega
  have mod3 (s : ℕ) (hs : s≤2) : (3*r.val+s)%3=s := by omega
  have get' : (recd (job j)).2.2.2.getD r (0,0,0)=(recd (job j)).2.2.2[r.val] := by simp [List.getD_eq_getElem?_getD,hr]
  have run (s : ℕ) (hs : s≤2) := key_field A i j _ (h s hs)
  have z := run 0 (by decide)
  have o := run 1 (by decide)
  have t := run 2 (by decide)
  simp only [fieldAt,show ∀ s, 5+3*r.val+s≠0 by omega,show ∀ s,5+3*r.val+s≠1 by omega,
    show ∀ s,5+3*r.val+s≠2 by omega,show ∀ s,5+3*r.val+s≠3 by omega,show ∀ s,5+3*r.val+s≠4 by omega,if_false,
    rowAt,show ∀ s,5+3*r.val+s-5=3*r.val+s by omega] at z o t
  rw [div _ (by decide),mod3 _ (by decide),get'] at z o t
  norm_num only at z o t
  simp only [if_true,if_false] at z o t
  simp only [recd,List.getElem_ofFn] at z o t
  exact ⟨by simpa only [Nat.add_zero] using z,by simpa only [show 5+3*r.val+1=6+3*r.val by omega] using o,
    by simpa only [show 5+3*r.val+2=7+3*r.val by omega] using t⟩
end HafnianMod.Wire
