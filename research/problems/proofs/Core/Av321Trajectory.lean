import Core.Av321History
namespace Av321Compiler
open Finset Equiv AvoidanceClasses
open Classical
noncomputable section
variable {R : Type*} [CommRing R]
lemma mass_trace (w : ℕ) (p : List (Op R)) (s e : BMask w) (v : Fin p.length → BMask w)
    (nz : mass w p s.val v (delta e.val) ≠ 0) :
    ∃ a : Fin p.length → BMask w,
      (∀ t, t.val=0 → a t=s) ∧
      (∀ t u, t.val+1=u.val → v t=a u) ∧
      (∀ t, t.val+1=p.length → v t=e) ∧
      (∀ t, minor p[t.val] (a t).val (v t).val≠0) ∧
      (p=[] → s=e) := by
  induction p generalizing s with
  | nil =>
    change delta e.val s.val≠0 at nz
    refine ⟨Fin.elim0,by simp,by simp,by simp,by simp,?_⟩
    intro _; apply Subtype.ext; by_contra h; exact nz (by simp [delta,Ne.symm h])
  | cons g gs ih =>
    change minor g s.val (v 0).val * mass w gs (v 0).val (fun i => v i.succ) (delta e.val) ≠ 0 at nz
    obtain ⟨a,first,next,last,mn,empty⟩ := ih _ _ (right_ne_zero_of_mul nz)
    refine ⟨Fin.cons s a,?_,?_,?_,?_,by simp⟩
    · intro t ht; have : t=0 := Fin.ext ht; subst t; simp
    · intro t u h; induction u using Fin.cases with
      | zero => change _+1=0 at h; omega
      | succ j =>
        simp only [Fin.cons_succ]
        induction t using Fin.cases with
        | zero => exact (first j (by change 0+1=j.val+1 at h; omega)).symm
        | succ i => exact next i j (by change (i.val+1)+1=j.val+1 at h; omega)
    · intro t h; induction t using Fin.cases with
      | zero => apply empty; apply List.length_eq_zero_iff.mp; change 0+1=gs.length+1 at h; omega
      | succ i => exact last i (by change (i.val+1)+1=gs.length+1 at h; omega)
    · intro t; induction t using Fin.cases with
      | zero => exact left_ne_zero_of_mul nz
      | succ i => exact mn i

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
abbrev T := Fin (timeCount A)
def homeMask (n : ℕ) : BMask (width n) :=
  ⟨home n n,mem_powerset.mpr (fun _ h => mem_range.mpr (home_iff.mp h).1)⟩

structure Trace (v : History A) where
  input : History A
  first : ∀ t, t.val=0 → input t=homeMask n
  next : ∀ t u, t.val+1=u.val → v t=input u
  last : ∀ t, t.val+1=timeCount A → v t=homeMask n
  ok : ∀ t, minor (program A)[t.val] (input t).val (v t).val≠0

def traceOf (v : History A) (nz : score A v≠0) : Trace A v :=
  let ex := mass_trace (width n) (program A) (homeMask n) (homeMask n) v nz
  ⟨ex.choose,ex.choose_spec.1,ex.choose_spec.2.1,ex.choose_spec.2.2.1,ex.choose_spec.2.2.2.1⟩

lemma maskLt {w : ℕ} (u : BMask w) {i : ℕ} (h : i∈u.val) : i<w :=
  mem_range.mp (mem_powerset.mp u.property h)

variable {A} {v : History A} (D : Trace A v)
theorem Trace.eqCard (t : T A) : (D.input t).val.card=(v t).val.card := by
  by_contra h; exact D.ok t (by simp [minor,h])
def Trace.iso (t : T A) := (ord (D.eqCard t)).symm

abbrev Slot {n : ℕ} {R : Type*} [CommRing R] {A : Matrix (Fin n) (Fin n) R} (v : History A) := Σ t, ↥(v t).val

def rout (z : Slot v) := ri A z.1 ⟨z.2.val, maskLt _ z.2.property⟩
def cin (z : Slot v) := ci A z.1 ⟨(D.iso z.1 z.2).val,maskLt _ (D.iso z.1 z.2).property⟩

lemma keylt {w t u i j : ℕ} (hi : i<w+1) (hj : j<w+1) :
    t*(w+1)+i < u*(w+1)+j ↔ t<u ∨ t=u ∧ i<j := by
  rcases lt_trichotomy t u with lt|eq|gt
  · have := block_lt lt hi; omega
  · subst u; simp
  · have := block_lt gt hj; omega

lemma corder (z z' : Slot v) : cin D z<cin D z' ↔ rout z<rout z' := by
  obtain ⟨t,i⟩ := z; obtain ⟨u,j⟩ := z'
  change t.val*stride n+(D.iso t i).val < u.val*stride n+(D.iso u j).val ↔
    (holes n).length+t.val*stride n+(1+i.val)<(holes n).length+u.val*stride n+(1+j.val)
  have r (a b c : ℕ) : a+b+(1+c)=a+1+(b+c) := by omega
  rw [r,r,Nat.add_lt_add_iff_left,keylt (Nat.lt_succ_of_lt (maskLt _ (D.iso t i).property)) (Nat.lt_succ_of_lt (maskLt _ (D.iso u j).property)),
    keylt (Nat.lt_succ_of_lt (maskLt _ i.property)) (Nat.lt_succ_of_lt (maskLt _ j.property))]
  by_cases eq : t=u
  · subst u; simp only [true_and]; rw [show (D.iso t i).val<(D.iso t j).val ↔ i.val<j.val from (D.iso t).lt_iff_lt]
  · simp [show t.val≠u.val from fun h => eq (Fin.ext h)]

lemma rout_inj : Function.Injective (@rout R _ n A v) := by
  rintro ⟨t,i⟩ ⟨u,j⟩ eq; obtain ⟨rfl,h⟩ := ri_inj A eq
  congr; exact Subtype.ext (congrArg Fin.val h)

lemma cin_inj : Function.Injective (cin D) := by
  intro x y eq; apply rout_inj; apply le_antisymm
  · exact le_of_not_gt (fun h => (lt_irrefl _ (eq ▸ (corder D y x).mpr h)))
  · exact le_of_not_gt (fun h => (lt_irrefl _ (eq ▸ (corder D x y).mpr h)))

def active (f : Slot v → Index A) : Finset (Index A) := univ.image f
def embedImage (f : Slot v → Index A) (inj : Function.Injective f) : Slot v ≃ ↥(active f) :=
  Equiv.ofBijective (fun z => ⟨f z,mem_image_of_mem _ (mem_univ _)⟩) (by
    constructor
    · intro x y h; apply inj; exact congrArg Subtype.val h
    · intro j; obtain ⟨z,_,eq⟩ := mem_image.mp j.property; exact ⟨z,Subtype.ext eq⟩)
def rr := embedImage (@rout R _ n A v) rout_inj
def cc := embedImage (cin D) (cin_inj D)

def matcher : (active (@rout R _ n A v)) ≃o (active (cin D)) :=
  let e := (rr (v:=v)).symm.trans (cc D)
  StrictMono.orderIsoOfSurjective e (by
    intro x y h
    obtain ⟨i,rfl⟩ := (rr (v:=v)).surjective x
    obtain ⟨j,rfl⟩ := (rr (v:=v)).surjective y
    change ((cc D) ((rr (v:=v)).symm (rr i))) < (cc D) ((rr (v:=v)).symm (rr j))
    simp only [Equiv.symm_apply_apply]
    exact (corder D i j).mpr h) e.surjective

lemma match_rr (z : Slot v) : matcher D ((rr (v:=v)) z)=cc D z := by
  change (cc D) ((rr (v:=v)).symm ((rr (v:=v)) z))=_
  rw [Equiv.symm_apply_apply]
end
end Av321Compiler
