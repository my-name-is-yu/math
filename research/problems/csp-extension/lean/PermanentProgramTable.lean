import PermanentProgramCorrect

noncomputable section
namespace PermanentMod.Program
open Groundwork WeightedCSP WeightedCSP.Input Layout Scalar Jobs Finset
variable {N k : ℕ}
variable (A : Square N ℤ) (i : Fin (N+1)) (j : Fin (jobs k))
local notation "src" => source A k
local notation "idx" => key i j
abbrev jobOf {k : ℕ} (p : Fin (jobs k)) := (Fintype.equivFin (Job k)).symm p
local notation "job" => jobOf j
local notation "recJ" => record job
local notation "F" => integralTables (residues A k) k i job

theorem header_key (r : ℕ) (hr : r < Layout.block k) : fget src idx r=fieldAt recJ r := by
  rw [fget,(index_ok A i j).2,source,get_frame _ _ _ hr]

theorem head_values : fget src idx 0=recJ.1 ∧ fget src idx 1=recJ.2.2.2.length ∧
    fget src idx 2=recJ.2.2.1.natAbs ∧ fget src idx 3=(decide (recJ.2.2.1<0)).toNat := by
  have key (r : ℕ) (h : r≤3) := header_key A i j r (by dsimp [Layout.block]; omega)
  exact ⟨key 0 (by decide),key 1 (by decide),key 2 (by decide),key 3 (by decide)⟩

theorem row_key (r : ℕ) (hr : r<recJ.2.2.2.length) :
    let v := recJ.2.2.2[r]
    fget src idx (5+3*r)=v.1 ∧ fget src idx (6+3*r)=v.2.1 ∧ fget src idx (7+3*r)=v.2.2 := by
  have small := (jobOf j).fst.isLt
  have rows' := Layout.rows job
  have h (s : ℕ) (hs : s≤2) : 5+3*r+s<Layout.block k := by unfold Layout.block; omega
  have div (s : ℕ) (hs : s≤2) : (3*r+s)/3=r := by omega
  have mod3 (s : ℕ) (hs : s≤2) : (3*r+s)%3=s := by omega
  have get' : recJ.2.2.2.getD r (0,0,0)=recJ.2.2.2[r] := by simp [List.getD_eq_getElem?_getD,hr]
  have run (s : ℕ) (hs : s≤2) := header_key A i j _ (h s hs)
  have z := run 0 (by decide)
  have o := run 1 (by decide)
  have t := run 2 (by decide)
  simp only [fieldAt,show ∀ s, 5+3*r+s≠0 by omega,show ∀ s,5+3*r+s≠1 by omega,
    show ∀ s,5+3*r+s≠2 by omega,show ∀ s,5+3*r+s≠3 by omega,show ∀ s,5+3*r+s≠4 by omega,if_false,
    rowAt,show ∀ s,5+3*r+s-5=3*r+s by omega] at z o t
  rw [div _ (by decide),mod3 _ (by decide),get'] at z o t
  norm_num only at z o t
  simp only [if_true,if_false] at z o t
  exact ⟨by simpa only [Nat.add_zero] using z,by simpa only [show 5+3*r+1=6+3*r by omega] using o,
    by simpa only [show 5+3*r+2=7+3*r by omega] using t⟩

set_option maxHeartbeats 1600000 in
theorem row_correct (r : Fin (Chain.nFac (C:=Shape.Checks (E job)) (Shape.extra (E job)))) :
    rowData src idx r=Raw.record (F r) := by
  let B := (evalB (residues A k) k i).map ZMod.val
  let U := (evalU (residues A k) k i).map ZMod.val
  have hr : r.val<recJ.2.2.2.length := by simpa only [record,List.length_ofFn] using r.isLt
  let row := recJ.2.2.2[r.val]'hr
  obtain ⟨u,v,hu,hv,eq⟩ := record_factor B U job r
  change factor B U row u v=F r at eq
  have e := row_key A i j r hr
  dsimp only at e
  rw [rowData,e.1,e.2.1,e.2.2,←eq,n_source]
  have oriented (l t : Fin N) : chooseWeight row.2.2 (Bcell src idx l t) (Ucell src idx l t) l t =
      chooseWeight row.2.2 (B l t) (U l t) l t := by rw [valB A i j,valU A i j]; rfl
  unfold Raw.record
  rw [Prepare.map_range]
  change ((min row.1 row.2.1:ℕ):ℤ)::((max row.1 row.2.1:ℕ):ℤ)::
    List.ofFn (fun f : Fin (N*N) =>
      let l := if row.1≤row.2.1 then f.val/N else f.val%N
      let t := if row.1≤row.2.1 then f.val%N else f.val/N
      chooseWeight row.2.2 (Bcell src idx l t) (Ucell src idx l t) l t) = _
  unfold factor Factors.binary
  by_cases ord : u≤v
  · have lo : row.1≤row.2.1 := hu ▸ hv ▸ ord
    simp only [dif_pos ord,if_pos lo,min_eq_left lo,max_eq_right lo]
    apply congrArg₂ List.cons (congrArg Nat.cast hu.symm)
    apply congrArg₂ List.cons (congrArg Nat.cast hv.symm)
    apply congrArg List.ofFn; funext f
    exact oriented (finProdFinEquiv.symm f).1 (finProdFinEquiv.symm f).2
  · have lo : ¬row.1≤row.2.1 := hu ▸ hv ▸ ord
    simp only [dif_neg ord,if_neg lo,min_eq_right (le_of_not_ge lo),max_eq_left (le_of_not_ge lo)]
    apply congrArg₂ List.cons (congrArg Nat.cast hv.symm)
    apply congrArg₂ List.cons (congrArg Nat.cast hu.symm)
    apply congrArg List.ofFn; funext f
    exact oriented (finProdFinEquiv.symm f).2 (finProdFinEquiv.symm f).1

theorem build_key : build (src,idx) = Raw.encode F (wBits src) := by
  have hh := head_values A i j
  unfold build Raw.encode Serial.wrap
  simp only [hh.1,hh.2.1,n_source]
  have len : recJ.2.2.2.length=Chain.nFac (C:=Shape.Checks (E job)) (Shape.extra (E job)) := by
    simp only [record,List.length_ofFn]
  rw [len]
  have rdata : (List.range (Chain.nFac (C:=Shape.Checks (E job)) (Shape.extra (E job)))).flatMap (rowData src idx) = Raw.rows F := by
    simp only [Raw.rows,List.flatMap_def,Prepare.map_range,List.map_ofFn]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext r
    exact row_correct A i j r
  rw [rdata]
  have mask : (List.ofFn (fun _ : Fin (recJ.1^2) => false)) = List.replicate (recJ.1*recJ.1) false := by simp [pow_two]
  rw [←mask]
  rfl

end PermanentMod.Program
