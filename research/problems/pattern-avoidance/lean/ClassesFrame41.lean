import ClassesDrawing40
namespace PermanentMod.Frame41
open Equiv Finset
noncomputable section
open scoped Classical

/-- Insert a block of length n in gap a of an ordered set of length f. -/
structure Gap (f : ℕ) where
  cut : ℕ
  bound : cut ≤ f

namespace Gap
variable {f : ℕ} (g : Gap f)
def inn {n} (i : Fin n) : Fin (n+f) := ⟨g.cut+i.val,by have := g.bound; omega⟩
def out (n) (j : Fin f) : Fin (n+f) :=
  ⟨if j.val<g.cut then j.val else n+j.val,by have := j.isLt; split <;> omega⟩

def split (n : ℕ) : (Fin n ⊕ Fin f) ≃ Fin (n+f) where
  toFun := Sum.elim g.inn (g.out n)
  invFun i := if h : i.val<g.cut then .inr ⟨i,lt_of_lt_of_le h g.bound⟩
    else if h' : i.val<g.cut+n then .inl ⟨i.val-g.cut,by omega⟩
    else .inr ⟨i.val-n,by have := i.isLt; have := g.bound; omega⟩
  left_inv := by
    rintro (i|j)
    · simp only [Sum.elim_inl,inn]; split_ifs <;> simp_all <;> omega
    · simp only [Sum.elim_inr,out]; split_ifs <;> simp_all <;> omega
  right_inv := by
    intro i; apply Fin.ext; dsimp only; split_ifs <;> simp only [Sum.elim_inl,Sum.elim_inr,inn,out]
    all_goals (try split_ifs) <;> omega

@[simp] theorem inl {n} (i : Fin n) : g.split n (.inl i)=g.inn i := rfl
@[simp] theorem inr {n} (i : Fin f) : g.split n (.inr i)=g.out n i := rfl
@[simp] theorem inn_lt {n} (i j : Fin n) : g.inn i < g.inn j ↔ i<j := by
  change g.cut+i.val < g.cut+j.val ↔ _; omega
@[simp] theorem out_lt {n} (i j : Fin f) : g.out n i < g.out n j ↔ i<j := by
  change (if i.val < g.cut then i.val else n+i.val) < (if j.val < g.cut then j.val else n+j.val) ↔ i.val<j.val
  split_ifs <;> omega
@[simp] theorem in_out {n} (i : Fin n) (j : Fin f) : g.inn i<g.out n j ↔ g.cut≤j.val := by
  change g.cut+i.val < (if j.val < g.cut then j.val else n+j.val) ↔ _; have := i.isLt; split_ifs <;> omega
@[simp] theorem out_in {n} (i : Fin n) (j : Fin f) : g.out n j<g.inn i ↔ j.val<g.cut := by
  change (if j.val < g.cut then j.val else n+j.val) < g.cut+i.val ↔ _; have := i.isLt; split_ifs <;> omega

theorem extend {k n} (u : Fin k → Fin n) (hu : StrictMono u) :
    StrictMono (fun j => g.split n ((g.split k).symm j |>.map u id)) := by
  intro i j h
  obtain ⟨a,rfl⟩ := (g.split k).surjective i
  obtain ⟨b,rfl⟩ := (g.split k).surjective j
  simp only [Equiv.symm_apply_apply] at *
  rcases a with a|a <;> rcases b with b|b <;> simp at h ⊢ <;> first | exact h | exact hu h

/-- In an embedding, the k central positions remain inside the n central positions. -/
theorem bounds {k n} (u : Fin (k+f) → Fin (n+f)) (hu : StrictMono u) (i : Fin k) :
    g.cut ≤ (u (g.inn i)).val ∧ (u (g.inn i)).val < g.cut+n := by
  have lower {a b : ℕ} (v : Fin a → Fin b) (hv : StrictMono v) (j : Fin a) : j.val ≤ (v j).val := by
    cases a with
    | zero => exact j.elim0
    | succ a =>
     induction j using Fin.induction with
     | zero => exact Nat.zero_le _
     | succ j ih =>
      have h := hv (Fin.castSucc_lt_succ j)
      change (v j.castSucc).val < (v j.succ).val at h
      change j.val ≤ _ at ih; change j.val+1 ≤ _; omega
  have l := lower u hu (g.inn i)
  let v := fun j => (u (Fin.rev j)).rev
  have hv : StrictMono v := by intro a b ab; exact Fin.rev_lt_rev.mpr (hu (Fin.rev_lt_rev.mpr ab))
  have r := lower v hv (g.inn i).rev
  simp only [v,Fin.rev_rev,Fin.val_rev] at r
  change g.cut+i.val ≤ _ at l
  change (k+f)-(g.cut+i.val+1) ≤ (n+f)-((u (g.inn i)).val+1) at r
  have hi := i.isLt; have hh := (u (g.inn i)).isLt
  have gc := g.bound; omega

def inside {k n} (u : Fin (k+f) → Fin (n+f)) (hu : StrictMono u) (i : Fin k) : Fin n :=
  ⟨(u (g.inn i)).val-g.cut,by have := g.bounds u hu i; omega⟩

@[simp] theorem inn_inside {k n} (u : Fin (k+f) → Fin (n+f)) (hu : StrictMono u) (i : Fin k) :
    g.inn (g.inside u hu i)=u (g.inn i) := by
  apply Fin.ext; change g.cut+((u (g.inn i)).val-g.cut)=_; have := g.bounds u hu i; omega

theorem inside_mono {k n} (u : Fin (k+f) → Fin (n+f)) (hu : StrictMono u) :
    StrictMono (g.inside u hu) := by
  intro i j l; apply (g.inn_lt ..).mp
  rw [g.inn_inside,g.inn_inside]; exact hu ((g.inn_lt ..).mpr l)

end Gap

structure Frame (f : ℕ) where
  row : Gap f
  col : Gap f
  fixed : Perm (Fin f)

variable {f k n : ℕ}
def Frame.fill (F : Frame f) (p : Perm (Fin n)) : Perm (Fin (n+f)) :=
  ((F.row.split n).symm.trans (Equiv.sumCongr p F.fixed)).trans (F.col.split n)

@[simp] theorem Frame.inner (F : Frame f) (p : Perm (Fin n)) (i : Fin n) :
    F.fill p (F.row.inn i)=F.col.inn (p i) := by
  change F.fill p (F.row.split n (.inl i))=_; simp only [Frame.fill,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl]; rfl
@[simp] theorem Frame.outer (F : Frame f) (p : Perm (Fin n)) (j : Fin f) :
    F.fill p (F.row.out n j)=F.col.out n (F.fixed j) := by
  change F.fill p (F.row.split n (.inr j))=_; simp only [Frame.fill,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inr]; rfl

def Occ (τ : Perm (Fin k)) (p : Perm (Fin n)) :=
  ∃ u : Fin k → Fin n, StrictMono u ∧ ∀ i j, τ i<τ j ↔ p (u i)<p (u j)

theorem Frame.occ_iff (F : Frame f) (τ : Perm (Fin k)) (p : Perm (Fin n)) :
    Occ (F.fill τ) (F.fill p) ↔ Occ τ p := by
  constructor
  · rintro ⟨u,hu,h⟩
    refine ⟨F.row.inside u hu,F.row.inside_mono u hu,fun i j => ?_⟩
    have z := h (F.row.inn i) (F.row.inn j)
    rw [←F.row.inn_inside u hu i,←F.row.inn_inside u hu j] at z
    simpa only [Frame.inner,Gap.inn_lt] using z
  · rintro ⟨u,hu,h⟩
    refine ⟨_,F.row.extend u hu,?_⟩
    intro i j
    obtain ⟨a,rfl⟩ := (F.row.split k).surjective i
    obtain ⟨b,rfl⟩ := (F.row.split k).surjective j
    simp only [Equiv.symm_apply_apply]
    rcases a with a|a <;> rcases b with b|b <;> simp [h]

#print axioms Frame.occ_iff
end
end PermanentMod.Frame41
