import ClassesSimple41
import Mathlib.Order.Interval.Finset.Fin

namespace PermanentMod.Frame41
open Equiv Finset
open scoped Classical
noncomputable section

private theorem fiber_segment {k n : ℕ} (r : Fin k → Fin n) (mr : Monotone r)
    (b : Fin n) (i : Fin k) (hi : r i=b) :
    ∃ lo hi' : Fin k, lo ≤ hi' ∧ ∀ z, r z=b ↔ lo ≤ z ∧ z ≤ hi' := by
  let S := univ.filter (fun z => r z=b)
  have mi : i∈S := by simp [S,hi]
  have ne : S.Nonempty := ⟨i,mi⟩
  refine ⟨S.min' ne,S.max' ne,(min'_le _ _ mi).trans (le_max' _ _ mi),?_⟩
  intro z
  constructor
  · intro hz
    have mem : z∈S := by simp [S,hz]
    exact ⟨min'_le _ _ mem,le_max' _ _ mem⟩
  · rintro ⟨a,c⟩
    have l := (mem_filter.mp (min'_mem S ne)).2
    have h := (mem_filter.mp (max'_mem S ne)).2
    exact le_antisymm ((mr c).trans h.le) (l.ge.trans (mr a))

/-- Row and value block indices of an occurrence in a permutation inflation.
If a block is used twice and another is used at all, the pattern has a proper interval. -/
theorem inflation_box {k n : ℕ} (τ : Perm (Fin k)) (p : Perm (Fin n))
    (r c : Fin k → Fin n) (mr : Monotone r) (mc : Monotone c)
    (matchBlocks : ∀ i, c (τ i)=p (r i))
    (i j z : Fin k) (ij : i<j) (same : r i=r j) (other : r i≠r z) :
    ProperBox τ := by
  obtain ⟨a,b,ab,row⟩ := fiber_segment r mr (r i) i rfl
  obtain ⟨u,v,uv,col⟩ := fiber_segment c mc (p (r i)) (τ i) (matchBlocks i)
  have eq (x : Fin k) : (a ≤ x ∧ x ≤ b) ↔ (u ≤ τ x ∧ τ x ≤ v) := by
    rw [←row,←col,matchBlocks x,p.injective.eq_iff]
  have cards : (Icc a b).card=(Icc u v).card := by
    apply card_bij (fun x _ => τ x)
    · intro x hx; exact mem_Icc.mpr ((eq x).mp (mem_Icc.mp hx))
    · intro _ _ _ _ h; exact τ.injective h
    · intro y hy; refine ⟨τ.symm y,?_,τ.apply_symm_apply y⟩
      apply mem_Icc.mpr; apply (eq _).mpr; simpa using mem_Icc.mp hy
  simp only [Fin.card_Icc] at cards
  have ri := (row i).mp rfl; have rj := (row j).mp same.symm
  have rz : ¬(a ≤ z ∧ z ≤ b) := fun q => other ((row z).mpr q).symm
  change a.val ≤ b.val at ab
  change u.val ≤ v.val at uv
  change a.val ≤ i.val ∧ i.val ≤ b.val at ri
  change a.val ≤ j.val ∧ j.val ≤ b.val at rj
  change ¬(a.val ≤ z.val ∧ z.val ≤ b.val) at rz
  change i.val<j.val at ij
  have hb:=b.isLt; have hv:=v.isLt; have hz:=z.isLt
  refine ⟨⟨b.val+1-a.val,by omega⟩,⟨a.val,by omega⟩,⟨u.val,by omega⟩,?_,?_,?_,?_,?_⟩
  · change 2 ≤ b.val+1-a.val; omega
  · change b.val+1-a.val<k; omega
  · change a.val+(b.val+1-a.val) ≤ k; omega
  · change u.val+(b.val+1-a.val) ≤ k; omega
  · intro x hx hy
    change a.val ≤ x.val at hx
    change x.val<a.val+(b.val+1-a.val) at hy
    have h := (eq x).mp ⟨hx,show x.val ≤ b.val by omega⟩
    change u.val ≤ (τ x).val ∧ (τ x).val ≤ v.val at h
    change u.val ≤ (τ x).val ∧ (τ x).val<u.val+(b.val+1-a.val)
    omega

/-- A simple pattern using more than one block already occurs in the base permutation. -/
theorem simple_projects {k n : ℕ} (τ : Perm (Fin k)) (p : Perm (Fin n))
    (simple : ¬ ProperBox τ) (r c : Fin k → Fin n) (mr : Monotone r) (mc : Monotone c)
    (matchBlocks : ∀ i, c (τ i)=p (r i))
    (mixed : ∃ a b, r a ≠ r b) : Occ τ p := by
  obtain ⟨a,b,ab⟩ := mixed
  have sr : StrictMono r := by
    intro i j lt
    apply lt_of_le_of_ne (mr lt.le)
    intro same
    by_cases z : r i=r a
    · exact simple (inflation_box τ p r c mr mc matchBlocks i j b lt same (fun eq => ab (z.symm.trans eq)))
    · exact simple (inflation_box τ p r c mr mc matchBlocks i j a lt same z)
  have ic : Function.Injective c := by
    intro a b eq
    have eq' : p (r (τ.symm a)) = p (r (τ.symm b)) := by simpa only [←matchBlocks,τ.apply_symm_apply] using eq
    exact τ.symm.injective (sr.injective (p.injective eq'))
  have sc : StrictMono c := fun i j lt => lt_of_le_of_ne (mc lt.le) (ic.ne lt.ne)
  exact ⟨r,sr,fun i j => by rw [←matchBlocks i,←matchBlocks j,sc.lt_iff_lt]⟩

/-- Inflating a base point into fewer than k positions cannot create a new
occurrence of a simple k-point pattern. R and C select the row/column blocks. -/
theorem inflation_reflects {k n N : ℕ} (τ : Perm (Fin k)) (p : Perm (Fin n))
    (q : Perm (Fin N)) (simple : ¬ ProperBox τ) (hk : 0 < k)
    (R C : Fin N → Fin n) (rows : Monotone R) (cols : Monotone C)
    (blocks : ∀ i, C (q i) = p (R i))
    (small : ∀ b, (univ.filter (fun i => R i = b)).card < k) :
    Occ τ q → Occ τ p := by
  rintro ⟨u,mu,order⟩
  let v : Fin k → Fin N := fun j => q (u (τ.symm j))
  have mv : StrictMono v := by
    intro a b lt
    exact (order _ _).mp (by simpa using lt)
  apply simple_projects τ p simple (R ∘ u) (C ∘ v) (rows.comp mu.monotone) (cols.comp mv.monotone)
  · intro i; simp [v,blocks]
  · by_contra! same
    let a : Fin k := ⟨0,hk⟩
    let S := univ.filter (fun i => R i = R (u a))
    let f (i : Fin k) : ↥S := ⟨u i,mem_filter.mpr ⟨mem_univ _,same i a⟩⟩
    have inj : Function.Injective f := fun _ _ eq => mu.injective (congrArg Subtype.val eq)
    have large := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin,Fintype.card_coe] at large
    exact (not_le_of_gt (small (R (u a)))) large

#print axioms inflation_reflects
#print axioms inflation_box
#print axioms simple_projects
end
end PermanentMod.Frame41
