import HafnianShapes
import Theorem
noncomputable section
namespace HafnianMod
open Finset WeightedCSP WeightedCSP.Factors
variable {r N k : ℕ}
abbrev Job (k : ℕ) := (r : Fin (4*k+1)) × (_F : Shape r.val k) × {L : Finset (Edge r.val) // L∈matchings univ}
def path (r : ℕ) := (univ : Finset (Edge r)).filter (fun e => e.1.val+1=e.2.val)
abbrev rowIndex (q : Job k) := (fixedEdges q.2.1.val : Type) ⊕ (q.2.2.val : Type) ⊕ (path q.1.val : Type)
def endpoints (q : Job k) : rowIndex q → Edge q.1.val
  | .inl e => e.val
  | .inr (.inl e) => e.val
  | .inr (.inr e) => e.val
def role (q : Job k) : rowIndex q → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 2
  | .inr (.inr _) => 3
def weights {R : Type*} [CommRing R] (A U : Matrix (Fin N) (Fin N) R) (c : ℕ) (i j : Fin N) : R :=
  if c=1 then A i j else if c=2 then U i j else if i < j then 1 else 0
def rowEquiv (q : Job k) := Fintype.equivFin (rowIndex q)
def tables (A U : Matrix (Fin N) (Fin N) ℤ) (q : Job k) :
    Tables q.1.val N (Fintype.card (rowIndex q)) := fun j =>
  let e := endpoints q ((rowEquiv q).symm j)
  binary e.1 e.2 (weights A U (role q ((rowEquiv q).symm j)))

theorem path_mono (x : Fin r → Fin N) :
    (∀ e∈path r,x e.1 < x e.2) ↔ StrictMono x := by
  constructor
  · intro h
    cases r with
    | zero => exact fun a => Fin.elim0 a
    | succ _ =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact h (i.castSucc,i.succ) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  · intro h e he
    have hh : e.1.val+1=e.2.val := (mem_filter.mp he).2
    exact h (show e.1.val < e.2.val by omega)
theorem path_product {R : Type*} [CommRing R] (x : Fin r→Fin N) :
    (∏ e∈path r,if x e.1 < x e.2 then (1:R) else 0)=if StrictMono x then 1 else 0 := by
  by_cases h : StrictMono x
  · rw [if_pos h]
    exact prod_eq_one (fun e he => if_pos ((path_mono x).mpr h e he))
  · rw [if_neg h]
    obtain ⟨e,hh⟩ := not_forall.mp (fun hn => h ((path_mono x).mp hn))
    obtain ⟨he,hbad⟩ := Classical.not_imp.mp hh
    exact prod_eq_zero he (if_neg hbad)
set_option backward.isDefEq.respectTransparency false in
theorem table_value (A U : Matrix (Fin N) (Fin N) ℤ) (q : Job k) :
    Factors.value (tables A U q)=∑ x : Placement q.1.val N,
      localVal A U (fixedEdges q.2.1.val) q.2.2.val x.val := by
  rw [←Finset.sum_subtype (p:=StrictMono) (univ.filter (fun x : Fin q.1.val→Fin N => StrictMono x))
    (by simp) (localVal A U (fixedEdges q.2.1.val) q.2.2.val),sum_filter]
  apply sum_congr rfl
  intro x _
  rw [←Equiv.prod_comp (rowEquiv q)]
  simp only [tables,Equiv.symm_apply_apply,eval_binary]
  change (∏ j : (fixedEdges q.2.1.val : Type) ⊕ (q.2.2.val : Type) ⊕ (path q.1.val : Type),_) = _
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [role,endpoints,weights,if_true,show ¬(2:ℕ)=1 by decide,show ¬(3:ℕ)=1 by decide,
    show ¬(3:ℕ)=2 by decide,if_false]
  change (∏ e : (fixedEdges q.2.1.val : Type), A (x e.val.1) (x e.val.2)) * ((∏ e : (q.2.2.val : Type), U (x e.val.1) (x e.val.2)) * ∏ e : (path q.1.val : Type),if x e.val.1 < x e.val.2 then (1:ℤ) else 0) = _
  rw [prod_coe_sort (f:=fun e : Edge q.1.val => A (x e.1) (x e.2)),prod_coe_sort (f:=fun e : Edge q.1.val => U (x e.1) (x e.2)),prod_coe_sort (s:=path q.1.val) (f:=fun e : Edge q.1.val => if x e.1 < x e.2 then (1:ℤ) else 0),path_product]
  by_cases h : StrictMono x <;> simp [h,localVal]

theorem inside_degree (K : Finset (Edge r)) (i : Fin r) :
    (∑ e : K, if inc i e.val then 1 else 0) = (K.filter (inc i)).card := by
  rw [sum_coe_sort (f:=fun e : Edge r => if inc i e then (1:ℕ) else 0),←Finset.sum_filter]
  simp
theorem path_degree (i : Fin r) : ((path r).filter (inc i)).card≤2 := by
  let s := (path r).filter (fun e => e.1=i)
  let t := (path r).filter (fun e => e.2=i)
  have eq : (path r).filter (inc i) = s∪t := by ext e; simp [s,t,inc]; tauto
  have a : s.card≤1 := by
    apply card_le_one.mpr
    rintro ⟨u,v⟩ ha ⟨u',v'⟩ hb
    obtain ⟨a,h₁⟩ := mem_filter.mp ha
    obtain ⟨b,h₂⟩ := mem_filter.mp hb
    have aa := (mem_filter.mp a).2
    have bb := (mem_filter.mp b).2
    change u=i at h₁
    change u'=i at h₂
    change u.val+1=v.val at aa
    change u'.val+1=v'.val at bb
    subst u; subst u'
    exact Prod.ext rfl (Fin.ext (show v.val=v'.val by omega))
  have b : t.card≤1 := by
    apply card_le_one.mpr
    rintro ⟨u,v⟩ ha ⟨u',v'⟩ hb
    obtain ⟨a,h₁⟩ := mem_filter.mp ha
    obtain ⟨b,h₂⟩ := mem_filter.mp hb
    have aa := (mem_filter.mp a).2
    have bb := (mem_filter.mp b).2
    change u.val+1=v.val at aa
    change u'.val+1=v'.val at bb
    change v=i at h₁
    change v'=i at h₂
    have vv := congrArg Fin.val (h₁.trans h₂.symm)
    exact Prod.ext (Fin.ext (show u.val=u'.val by omega)) (h₁.trans h₂.symm)
  rw [eq]
  exact (card_union_le ..).trans (by omega)

set_option backward.isDefEq.respectTransparency false in
theorem degree (A U : Matrix (Fin N) (Fin N) ℤ) (q : Job k) : OccurrenceLE (tables A U q) 4 := by
  intro i
  have atRow (e : Edge q.1.val) (w : Fin N → Fin N→ℤ) :
      ((binary e.1 e.2 w).lo=i ∨ (binary e.1 e.2 w).hi=i) ↔ inc i e := by
    unfold binary inc
    split <;> tauto
  rw [card_filter]
  rw [←Equiv.sum_comp (rowEquiv q)]
  simp only [tables,Equiv.symm_apply_apply,atRow]
  change (∑ j : (fixedEdges q.2.1.val : Type) ⊕ (q.2.2.val : Type) ⊕ (path q.1.val : Type),_)≤4
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [endpoints]
  change (∑ e : (fixedEdges q.2.1.val : Type), if inc i e.val then 1 else 0) + ((∑ e : (q.2.2.val : Type), if inc i e.val then 1 else 0) + (∑ e : (path q.1.val : Type), if inc i e.val then 1 else 0)) ≤ (4:ℕ)
  rw [inside_degree (fixedEdges q.2.1.val) i,inside_degree q.2.2.val i,inside_degree (path q.1.val) i]
  have ha := (good_partial q.2.1.property.2.1).2 i
  have hb := ((matching_iff ..).mp q.2.2.property).2 i (mem_univ _)
  have hc := path_degree i
  change ((q.2.2.val.filter (inc i)).card)=1 at hb
  omega
set_option maxHeartbeats 900000 in
theorem table_bits {d : ℕ} (A U : Matrix (Fin N) (Fin N) (ZMod d)) [NeZero d] (q : Job k) :
    BitsLE (tables (A.map fun z => (z.val:ℤ)) (U.map fun z => (z.val:ℤ)) q) d.size := by
  intro j i l
  have lim : ∀ z : ZMod d, |(z.val : ℤ)|≤(2:ℤ)^d.size := fun z => by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast z.val_lt.le.trans (Nat.lt_size_self d).le
  unfold tables binary weights
  have one : (1:ℤ)≤2^d.size := one_le_pow₀ (by norm_num)
  split <;> dsimp <;> split_ifs <;> first | exact lim _ | skip
  all_goals by_cases hp : i < l <;> by_cases hp' : l < i <;> simp only [hp,hp',if_true,if_false,abs_one,abs_zero] <;> omega
end HafnianMod
