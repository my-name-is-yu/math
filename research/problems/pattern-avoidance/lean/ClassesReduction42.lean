import ClassesGood42
import ClassesBad42
namespace PermanentMod.Cycle42
open Equiv Finset Event40 Frame41 Event40.Schedule
noncomputable section
open scoped Classical
variable {v m k : ℕ}
/-- Signed intermediate result. A constant sign is corrected by two pins only
after applying every symmetry of the forbidden word. -/
def Compiled {k : ℕ} (τ : Perm (Fin k)) : Prop := ∀ {X : Type} [LinearOrder X]
    {v e : ℕ} (d : Drawing X v e), ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (s : ℤˣ),
      n≤(2*k+1)*budget v e+k ∧ SparseBinary A ∧
      perAvoid (Avoid τ) A=(d.count:ℤ) ∧ detAvoid (Avoid τ) A=(s:ℤ)*d.count

theorem compiled_transpose {τ : Perm (Fin k)} (h : Compiled τ) : Compiled τ.symm := by
  intro X _ v e d; obtain ⟨n,A,s,b,sp,p,q⟩ := h d
  obtain ⟨u,w⟩ := transpose_transfer τ A
  exact ⟨n,A.transpose,s,b,transpose_sparse A sp,u.trans p,w.trans q⟩

theorem compiled_reflect {τ : Perm (Fin k)} (h : Compiled τ) : Compiled (flip τ) := by
  intro X _ v e d; obtain ⟨n,A,s,b,sp,p,q⟩ := h d
  obtain ⟨u,w⟩ := reflect_transfer τ A
  exact ⟨n,reflect A,(Fin.revPerm (n:=n)).sign*s,b,reflect_sparse A sp,u.trans p,by rw [w,q,←mul_assoc]; rfl⟩

theorem slot_bound (s : Schedule v m) :
    Fintype.card (Geo.Slot s)≤v*(24*m+1)+6*m := by
  have small (w : Fin v) : 6*Geo.half s w+1≤24*m+1 := by have := s.bounded w; unfold Geo.half; omega
  have sum := sum_le_sum (s:=univ) (fun w _ => small w)
  simp only [Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at sum
  simp only [Geo.Slot,Geo.Pin,Geo.Wire,Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool]; omega

theorem compiled_template {τ : Perm (Fin k)} (dec : Occ dec3 τ) (T : Template) (w : Fin k→Fin 12)
    (cert : works T w (fun i => (τ i).val)) : Compiled τ := by
  intro X _ v e d
  let s := d.compressed.schedule
  let p : (Fin v→Bool) → Perm (Fin (Fintype.card (Geo.Slot s))) := Geo.perm s T
  have accept (x) : Avoid τ (p x) ↔ s.independent x := by
    refine ⟨fun avoid j a b ev both => avoid (Geo.forced s cert x ev both.1 both.2),?_⟩
    intro ok occurs
    exact Geo.free s T cert.1 cert.2.1 x ok (Window.trans dec occurs)
  have inj : Function.Injective p := by
    intro x y eq; apply Geo.rot_inj s
    apply Equiv.ext; intro i
    have h := Equiv.congr_fun eq (Geo.rank s T true ((Geo.rot s x) i))
    change Geo.rank s T false ((Geo.rot s x).symm ((Geo.rank s T true).symm _)) =
      Geo.rank s T false ((Geo.rot s y).symm ((Geo.rank s T true).symm _)) at h
    simp only [Equiv.symm_apply_apply] at h
    exact ((Geo.rot s y).eq_symm_apply.mp ((Geo.rank s T false).injective h)).symm
  have sign (x) : (p x).sign=(p zeroBit).sign := by
    let R := Geo.rank s T true
    let C := Geo.rank s T false
    have eq (x) : p x=(R.permCongr (Geo.rot s x).symm).trans (R.symm.trans C) := by
      ext i; simp [p,Geo.perm,Geo.placed,R,C,Equiv.permCongr_apply]
    rw [eq,eq,Perm.sign_trans,Perm.sign_permCongr,Perm.sign_trans,Perm.sign_permCongr]
    simp [Geo.rot_sign]
  have counts := Lanes.count_signed s _ p inj (Geo.matching_iff s T) accept sign
  let A := binaryUnion (p zeroBit) (p (fun _=>true))
  have cnt : s.count=d.count := d.compressed.count_eq.trans (Fintype.card_congr (Equiv.subtypeEquivRight (fun _=>Iff.rfl)))
  have bs := slot_bound s
  have mm : d.coords.card*(e+1)≤(2*v+e)*(e+1) := Nat.mul_le_mul_right _ d.coordinate_count
  let M := (2*v+e)*(e+1)
  have sm : Fintype.card (Geo.Slot s) ≤ v*(24*M+1)+6*M := by
    apply bs.trans; exact Nat.add_le_add (Nat.mul_le_mul_left _ (by dsimp [M]; omega)) (by dsimp [M]; omega)
  have bd : Fintype.card (Geo.Slot s)≤budget v e := by
    unfold budget; dsimp [M] at sm; nlinarith
  have ext := Nat.mul_le_mul_right (budget v e) (show 1≤2*k+1 by omega)
  exact ⟨_,A,(p zeroBit).sign,by omega,union_sparse ..,counts.1.trans (by rw [cnt]),counts.2.trans (by rw [cnt])⟩

theorem finish {τ : Perm (Fin k)} (hk : 3≤k) (h : Compiled τ)
    {X : Type} [LinearOrder X] {v e : ℕ} (d : Drawing X v e) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), n≤(2*k+1)*budget v e+k+2 ∧ SparseBinary A ∧
      perAvoid (Avoid τ) A=(d.count:ℤ) ∧ detAvoid (Avoid τ) A=(d.count:ℤ) := by
  obtain ⟨n,A,s,b,sp,per,det⟩ := h d
  let asc := decide (τ ⟨k-1,by omega⟩<τ ⟨0,by omega⟩)
  obtain ⟨tail,sg⟩ := guard_choose (n:=n) asc s
  let F := guardFrame asc tail
  obtain ⟨p,q⟩ := F.transfer A (Avoid τ) (Avoid τ) (fun p => not_congr (guard_safe τ hk p tail asc rfl))
  refine ⟨_,F.board A,by omega,F.sparse A sp,p.trans per,?_⟩
  change (F.fill (1:Perm (Fin n))).sign=s at sg
  rw [q,sg,det]; rcases Int.units_eq_one_or s with eq|eq <;> simp [eq]

#print axioms compiled_template
#print axioms finish
end
end PermanentMod.Cycle42
