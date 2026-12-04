import Core.GridCycleFixed
import Mathlib.Data.Fintype.BigOperators
namespace CyclicGrid.Frame
open Finset Equiv
open Classical
noncomputable section

/-- Iterating the cycle never changes a label which agrees at adjacent vertices. -/
theorem along_cycle {k : ℕ} (two : 2≤k) {α : Type*} (f : Fin k → α)
    (step : ∀ i,f i=f (finRotate k i)) : ∀ i j,f i=f j := by
  letI : NeZero k := ⟨by omega⟩
  have same (t : ℕ) (lt : t<k) : f ⟨t,lt⟩=f 0 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have l : t<k := by omega
      have eq : finRotate k ⟨t,l⟩=⟨t+1,lt⟩ := by
        apply Fin.ext;simp [finRotate_apply,Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt lt]
      exact (eq ▸ step ⟨t,l⟩).symm.trans (ih l)
  exact fun i j => (same i.val i.isLt).trans (same j.val j.isLt).symm

abbrev Ends (k : ℕ) := Fin k × Bool
def fiber {k : ℕ} (f : Ends k → Fin k) (j : Fin k) := Fintype.card {x // f x=j}

/-- If a clean frame covers each target edge locally on both ends, all
row and column fibers have cardinality two. -/
theorem two_sheets {k : ℕ} (two : 2≤k) (rs cs : Perm (Fin k))
    (f g : Ends k → Fin k)
    (onA : ∀ i,fiber f (rs i)=fiber g (cs i))
    (onB : ∀ i,fiber f (rs (finRotate k i))=fiber g (cs i)) :
    (∀ i,fiber f i=2) ∧ (∀ j,fiber g j=2) := by
  have uniform := along_cycle two (fun i => fiber f (rs i))
    (fun i => (onA i).trans (onB i).symm)
  have all (i j) : fiber f i=fiber f j := by simpa using uniform (rs.symm i) (rs.symm j)
  let i : Fin k := ⟨0,by omega⟩
  have card : ∑ j, fiber f j=k*2 := by
    change (∑ j, Fintype.card {x // f x=j})=_
    rw [←Fintype.card_sigma]
    simpa [Ends] using Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  have eq : k*(fiber f i)=k*2 := by simpa [fun j => all j i] using card
  have val := Nat.eq_of_mul_eq_mul_left (show 0<k by omega) eq
  refine ⟨fun j => (all j i).trans val,?_⟩
  intro j;obtain ⟨z,rfl⟩ := cs.surjective j
  exact (onA z).symm.trans ((all _ i).trans val)

/-- An ordered assignment with exactly two labels per target must pin both
ends of each source band to that same band. -/
theorem pin_ends {k : ℕ} (f : Ends k → Fin k) (each : ∀ j,fiber f j=2)
    (ordered : ∀ i j : Fin k,i<j → ∀ s t,f (i,s)≤f (j,t)) :
    ∀ i s,f (i,s)=i := by
  cases k with
  | zero => intro i;exact Fin.elim0 i
  | succ k =>
    intro i
    induction i using Fin.induction with
    | zero =>
      intro s
      by_contra ne
      have pos : 0<f (0,s) := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm ne)
      have eq (z : {x // f x=0}) : z.val=(0,!s) := by
        rcases z with ⟨⟨j,t⟩,h⟩
        by_cases jz : j=0
        · subst j;have ts : t≠s := fun e => ne (e ▸ h)
          cases s <;> cases t <;> simp_all
        · have l := ordered 0 j (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm jz)) s t
          rw [h] at l;exact False.elim (pos.not_ge l)
      have inj : Function.Injective (fun _ : {x // f x=0} => (():Unit)) :=
        fun x y _ => Subtype.ext ((eq x).trans (eq y).symm)
      have hc := Fintype.card_le_of_injective _ inj
      change fiber f 0≤_ at hc;rw [each] at hc;norm_num at hc
    | succ i ih =>
      intro s
      have prev := ih false
      have after (t : Bool) : i.castSucc < f (i.succ,t) := by
        have le := ordered i.castSucc i.succ (show i.castSucc < i.succ from Fin.castSucc_lt_succ) false t
        rw [prev] at le
        apply lt_of_le_of_ne le;intro e
        let P := {x : Ends _ // f x=i.castSucc}
        let vals : Fin 3 → P := ![⟨(i.castSucc,false),ih false⟩,⟨(i.castSucc,true),ih true⟩,⟨(i.succ,t),e.symm⟩]
        have inj : Function.Injective vals := by
          intro x y eq
          have z : (![ (i.castSucc,false), (i.castSucc,true), (i.succ,t)] : Fin 3 → Ends (k+1)) x =
            (![ (i.castSucc,false), (i.castSucc,true), (i.succ,t)] : Fin 3 → Ends (k+1)) y := by
            fin_cases x <;> fin_cases y <;> exact congrArg Subtype.val eq
          have sep : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
          fin_cases x <;> fin_cases y
          all_goals first | rfl | exact False.elim (sep (congrArg Prod.fst z)) |
            exact False.elim (sep (congrArg Prod.fst z.symm)) |
            exact False.elim (Bool.false_ne_true (congrArg Prod.snd z)) |
            exact False.elim (Bool.false_ne_true (congrArg Prod.snd z.symm))
        have hc := Fintype.card_le_of_injective _ inj
        change _≤fiber f i.castSucc at hc;rw [each] at hc;norm_num at hc
      have le : i.succ≤f (i.succ,s) := after s
      apply (le_antisymm ?_ le)
      by_contra! bad
      have eq (z : {x // f x=i.succ}) : z.val=(i.succ,!s) := by
        rcases z with ⟨⟨j,t⟩,h⟩
        rcases lt_trichotomy j i.succ with l|e|l
        · have jp : j ≤ i.castSucc := by change j.val ≤ i.val;exact Nat.le_of_lt_succ l
          rcases lt_or_eq_of_le jp with lt|e
          · have v := ordered j i.castSucc lt t false;rw [h,prev] at v;exact False.elim ((show i.castSucc < i.succ from Fin.castSucc_lt_succ).not_ge v)
          · subst j;rw [ih] at h;exact False.elim ((show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne h)
        · subst j;have ts : t≠s := fun e => bad.ne (e ▸ h).symm
          cases s <;> cases t <;> simp_all
        · have v := ordered i.succ j l s t;rw [h] at v;exact False.elim (bad.not_ge v)
      have inj : Function.Injective (fun _ : {x // f x=i.succ} => (():Unit)) :=
        fun x y _ => Subtype.ext ((eq x).trans (eq y).symm)
      have hc := Fintype.card_le_of_injective _ inj
      change fiber f i.succ≤_ at hc;rw [each] at hc;norm_num at hc
end
end CyclicGrid.Frame
