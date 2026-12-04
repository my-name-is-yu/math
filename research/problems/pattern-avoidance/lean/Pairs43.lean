import ClassesIndex42
namespace PermanentMod.Pairs43
open Equiv Finset Event40 Frame41 Event40.Schedule Cycle42
noncomputable section
open scoped Classical

/-- Only the accepted part of the supported permutations has to stay in C. -/
theorem sandwich {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (lo C hi : Perm (Fin n) → Prop)
    (keep : ∀ p, lo p → C p) (bound : ∀ p, C p → hi p)
    (supported : ∀ p, (∏ i, A i (p i)) ≠ 0 → hi p → lo p) :
    perAvoid C A = perAvoid hi A ∧ detAvoid C A = detAvoid hi A := by
  constructor <;> apply Finset.sum_congr rfl <;> intro p _
  all_goals
    by_cases z : (∏ i, A i (p i))=0
    · simp [z]
    · have eq : C p ↔ hi p := ⟨bound p, fun h => keep p (supported p z h)⟩
      simp only [eq]

theorem inside {n k f} (F : Frame f) {p : Perm (Fin n)} {a : Perm (Fin k)}
    (h : Occ a p) : Occ a (F.fill p) := by
  obtain ⟨u,mu,rel⟩ := h
  refine ⟨fun i => F.row.inn (u i), fun _ _ l => (F.row.inn_lt ..).mpr (mu l), fun i j => ?_⟩
  simp only [Frame.inner,Gap.inn_lt]; exact rel i j

theorem template_sandwich {v m k : ℕ} (s : Schedule v m) (τ : Perm (Fin k))
    (T : Template) (w : Fin k → Fin 12) (cert : works T w (fun i => (τ i).val))
    (targetSign : ℤˣ) :
    let n := Fintype.card (Geo.Slot s)+2
    ∃ A : Matrix (Fin n) (Fin n) ℤ, SparseBinary A ∧
      ∀ C : Perm (Fin n) → Prop, (∀ p, Avoid dec3 p → C p) → (∀ p, C p → Avoid τ p) →
        perAvoid C A=(s.count:ℤ) ∧ detAvoid C A=(targetSign:ℤ)*s.count := by
  let p : (Fin v→Bool) → Perm (Fin (Fintype.card (Geo.Slot s))) := Geo.perm s T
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
  let sg := (p zeroBit).sign
  obtain ⟨tail,hsg⟩ := guard_choose (n:=Fintype.card (Geo.Slot s)) true (targetSign*sg)
  let F := guardFrame true tail
  let B := binaryUnion (p zeroBit) (p (fun _=>true))
  refine ⟨F.board B,F.sparse B (union_sparse ..),?_⟩
  intro C lower upper
  have accept (x) : C (F.fill (p x)) ↔ s.independent x := by
    constructor
    · intro ok j a b ev both
      exact upper _ ok (inside F (Geo.forced s cert x ev both.1 both.2))
    · intro ok
      apply lower
      exact fun occ => Geo.free s T cert.1 cert.2.1 x ok ((guard_safe dec3 (by decide) (p x) tail true (by decide)).mp occ)
  have cnt := Lanes.count_signed s (fun q => C (F.fill q)) p inj (Geo.matching_iff s T) accept sign
  obtain ⟨a,b⟩ := F.transfer B (fun q => C (F.fill q)) C (fun _=>Iff.rfl)
  refine ⟨a.trans cnt.1,?_⟩
  change (F.fill (1:Perm (Fin (Fintype.card (Geo.Slot s))))).sign=targetSign*sg at hsg
  rw [b,hsg,cnt.2]
  change ((targetSign*sg : ℤˣ):ℤ)*((sg:ℤ)*s.count)=_
  rcases Int.units_eq_one_or sg with e|e <;> simp [e]

end
#print axioms sandwich
#print axioms template_sandwich
end PermanentMod.Pairs43
