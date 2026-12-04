import PermanentLayer
import Factors

noncomputable section
namespace PermanentMod.Chain
open Finset WeightedCSP.Factors
variable {V C : Type} [Fintype V] [Fintype C]
variable {N : ℕ}
abbrev Port {V} (q : V → ℕ) := (i : V) × Fin (q i+1)
abbrev Internal {V} (q : V → ℕ) := (i : V) × Fin (q i)
abbrev Arc {V} (q : V→ℕ) := Internal q ⊕ V
abbrev Index {V} (q : V→ℕ) (C : Type) := Arc q ⊕ C

def tailPort (q : V→ℕ) : Arc q ≃ Port q where
  toFun
    | .inl ⟨i,j⟩ => ⟨i,j.castSucc⟩
    | .inr i => ⟨i,Fin.last _⟩
  invFun p := Fin.lastCases (.inr p.1) (fun j => .inl ⟨p.1,j⟩) p.2
  left_inv := by rintro (⟨i,j⟩|i) <;> simp
  right_inv := by rintro ⟨i,j⟩; induction j using Fin.lastCases <;> simp

def headPort (q : V→ℕ) (δ : Equiv.Perm V) : Arc q ≃ Port q where
  toFun
    | .inl ⟨i,j⟩ => ⟨i,j.succ⟩
    | .inr i => ⟨δ i,0⟩
  invFun p := Fin.cases (.inr (δ.symm p.1)) (fun j => .inl ⟨p.1,j⟩) p.2
  left_inv := by rintro (⟨i,j⟩|i) <;> simp
  right_inv := by rintro ⟨i,j⟩; induction j using Fin.cases <;> simp [Fin.heq_ext_iff]

variable (q : V→ℕ) (δ : Equiv.Perm V) (ports : C × Bool ≃ Port q)
variable (W : V → Fin N → Fin N → ℤ) (P : C → Fin N → Fin N → ℤ)

def ends : Index q C → Port q × Port q
  | .inl e => (tailPort q e,headPort q δ e)
  | .inr c => (ports (c,false),ports (c,true))

def weight : Index q C → Fin N → Fin N → ℤ
  | .inl (.inl _) => fun a b => if a=b then 1 else 0
  | .inl (.inr i) => W i
  | .inr c => P c

abbrev nVar := Fintype.card (Port q)
abbrev nFac := Fintype.card (Index q C)

def tables : Tables (nVar q) N (nFac (C:=C) q) :=
  fun j => let e := (Fintype.equivFin (Index q C)).symm j
           let v := Fintype.equivFin (Port q)
           binary (v (ends q δ ports e).1) (v (ends q δ ports e).2) (weight q W P e)

theorem degree : OccurrenceLE (tables q δ ports W P) 3 := by
  classical
  intro i
  let v := Fintype.equivFin (Port q)
  let f := Fintype.equivFin (Index q C)
  let s := v.symm i
  let cover : Finset (Fin (nFac (C:=C) q)) :=
    {f (.inl ((tailPort q).symm s)),f (.inl ((headPort q δ).symm s)),f (.inr (ports.symm s).1)}
  have card : cover.card≤3 := Finset.card_le_three
  apply (Finset.card_le_card (t:=cover) ?_).trans card
  intro j hj
  have incident : (ends q δ ports (f.symm j)).1=s ∨ (ends q δ ports (f.symm j)).2=s := by
    obtain ⟨_,hj⟩ := mem_filter.mp hj
    dsimp only [tables,binary] at hj
    change _=v.symm i ∨ _=v.symm i
    simp only [Equiv.eq_symm_apply]
    split at hj
    · exact hj
    · exact hj.symm
  obtain ⟨e,rfl⟩ := f.surjective j
  simp only [Equiv.symm_apply_apply] at incident
  rcases e with arc|c
  · change tailPort q arc=s ∨ headPort q δ arc=s at incident
    rcases incident with h|h
    · simp [cover,←h]
    · simp [cover,←h]
  · change ports (c,false)=s ∨ ports (c,true)=s at incident
    rcases incident with h|h <;> simp [cover,←h]

theorem bits {w : ℕ} (hW : ∀ i u v, |W i u v|≤(2:ℤ)^w)
    (hP : ∀ c u v, |P c u v|≤(2:ℤ)^w) : BitsLE (tables q δ ports W P) w := by
  have bound (e : Index q C) (u v) : |weight q W P e u v| ≤ (2:ℤ)^w := by
    rcases e with (h|i)|c
    · dsimp [weight]; split <;> simp [one_le_pow₀ (by norm_num : (1:ℤ)≤2)]
    · exact hW i u v
    · exact hP c u v
  intro j u v
  dsimp only [tables,binary]
  split <;> apply bound

def coherent (q : V→ℕ) (z : Port q → Fin N) : Prop :=
  ∀ i (j : Fin (q i)), z ⟨i,j.castSucc⟩ = z ⟨i,j.succ⟩
instance (z : Port q → Fin N) : Decidable (coherent q z) :=
  inferInstanceAs (Decidable (∀ i (j : Fin (q i)), z ⟨i,j.castSucc⟩ = z ⟨i,j.succ⟩))

def lift (q : V→ℕ) (x : V→Fin N) (p : Port q) := x p.1

omit [Fintype V] in
theorem lift_first {z : Port q → Fin N} (hz : coherent q z) :
    lift q (fun i => z ⟨i,0⟩)=z := by
  funext p
  obtain ⟨i,j⟩ := p
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih => exact ih.trans (hz i j)

def cohEquiv : (V→Fin N) ≃ {z : Port q → Fin N // coherent q z} where
  toFun x := ⟨lift q x,fun _ _ => rfl⟩
  invFun z i := z.val ⟨i,0⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (lift_first q z.property)

def original (x : V→Fin N) : ℤ :=
  (∏ i, W i (x i) (x (δ i))) *
  ∏ c, P c (x (ports (c,false)).1) (x (ports (c,true)).1)

variable [DecidableEq V]
theorem value_eq : value (tables q δ ports W P) = ∑ x, original q δ ports W P x := by
  classical
  let v := Fintype.equivFin (Port q)
  let f := Fintype.equivFin (Index q C)
  let ass := Equiv.arrowCongr v (Equiv.refl (Fin N))
  let term (z : Port q → Fin N) := ∏ e : Index q C,
    weight q W P e (z (ends q δ ports e).1) (z (ends q δ ports e).2)
  have eval (z : Port q→Fin N) : (∏ j, WeightedCSP.Factors.eval (tables q δ ports W P j) (ass z)) = term z := by
    rw [← Equiv.prod_comp f]; apply prod_congr rfl; intro e _
    simp only [tables,show Fintype.equivFin (Index q C)=f from rfl,Equiv.symm_apply_apply,eval_binary]
    simp [ass,v,Equiv.arrowCongr]
  have prod (z : Port q→Fin N) : term z =
      if coherent q z then original q δ ports W P (fun i => z ⟨i,0⟩) else 0 := by
    dsimp only [term]
    rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
    have chain : (∏ e : Internal q, weight q W P (.inl (.inl e))
      (z (ends q δ ports (.inl (.inl e))).1) (z (ends q δ ports (.inl (.inl e))).2)) =
      if coherent q z then 1 else 0 := by
      by_cases h : coherent q z
      · simp [weight,ends,tailPort,headPort,h,h _ _]
      · rw [if_neg h]; unfold coherent at h; push Not at h
        obtain ⟨i,j,ne⟩ := h
        exact prod_eq_zero (mem_univ (⟨i,j⟩ : Internal q)) (if_neg ne)
    rw [chain]
    split_ifs with h
    · simp only [one_mul]
      have hh (p : Port q) : z p=z ⟨p.1,0⟩ := (congrFun (lift_first q h) p).symm
      simp only [original,weight,ends,tailPort,headPort]
      congr 1
      · exact prod_congr rfl (fun i _ => congrArg (fun t => W i t (z ⟨δ i,0⟩)) (hh ⟨i,Fin.last _⟩))
      · exact prod_congr rfl (fun c _ => by rw [hh (ports (c,false)),hh (ports (c,true))])
    · simp
  rw [value,←Equiv.sum_comp ass]
  simp_rw [eval,prod]
  rw [←sum_filter,Finset.sum_subtype _ (p:=coherent q) (by simp),← Equiv.sum_comp (cohEquiv (N:=N) q)]
  rfl

end PermanentMod.Chain
