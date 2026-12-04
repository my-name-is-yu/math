import Core.Principle
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace LocalSignMatching
open Finset Equiv
noncomputable section
variable {n : ℕ}
abbrev P (n : ℕ) := Perm (Fin n)
abbrev E (n : ℕ) := Fin n × Fin n
def below (a x : Fin n) : ℤ := if x<a then -1 else 1
def pref (s : Finset (Fin n)) (f : Fin n → Fin n) (a : Fin n) : ℤ := ∏ x ∈ s,below a (f x)
def invFactor (σ : P n) (x y : Fin n) : ℤ := if x<y ∧ σ y<σ x then -1 else 1
def restricted (s : Finset (Fin n)) (σ : P n) : ℤ := ∏ x ∈ s, ∏ y ∈ s,invFactor σ x y
private theorem pair (σ : P n) {x y : Fin n} (h : x≠y) :
    invFactor σ x y*invFactor σ y x=below x y*below (σ x) (σ y) := by
  rcases lt_or_gt_of_ne h with h₁|h₁ <;> rcases lt_or_gt_of_ne (σ.injective.ne h) with h₂|h₂ <;>
    simp [invFactor,below,h₁,h₁.not_gt,h₂,h₂.not_gt]
private theorem pref_sq (s : Finset (Fin n)) (f : Fin n → Fin n) (a : Fin n) :
    pref s f a * pref s f a=1 := by
  rw [pref,←prod_mul_distrib]
  apply prod_eq_one; intro i _; unfold below; split <;> norm_num

theorem restricted_insert (s : Finset (Fin n)) (σ : P n) {a : Fin n} (ha : a∉s) :
    restricted (insert a s) σ=pref s id a*pref s σ (σ a)*restricted s σ := by
  classical
  simp only [restricted,prod_insert ha,invFactor,lt_irrefl,and_false,if_false,one_mul]
  unfold pref
  rw [←prod_mul_distrib, ←prod_mul_distrib]
  rw [←prod_mul_distrib]
  apply prod_congr rfl; intro x hx
  have H := pair σ (show a≠x from fun e => ha (e ▸ hx))
  change _*(_*_)=(_*_)*_
  rw [←mul_assoc]; exact congrArg (· * _) H

private theorem erase_pref (s : Finset (Fin n)) (σ : P n) {a : Fin n} (ha : a∈s) :
    pref s id a * restricted (s.erase a) σ = pref s σ (σ a) * restricted s σ := by
  have r := restricted_insert (s.erase a) σ (notMem_erase a s)
  rw [insert_erase ha] at r
  have at_self (f : Fin n → Fin n) : pref s f (f a)=pref (s.erase a) f (f a) := by
    conv_lhs => rw [←insert_erase ha]
    simp [pref,below]
  rw [r,at_self σ,←mul_assoc,mul_comm (pref (s.erase a) id a),←mul_assoc,pref_sq,one_mul]
  exact congrArg (· * _) (at_self id)

theorem restricted_full (σ : P n) : restricted univ σ=(σ.sign:ℤ) := by
  rw [MarkedSign.sign_eq,restricted,←Fintype.prod_prod_type' (fun x y => invFactor σ x y)]
  simp [invFactor,MarkedSign.invs,Finset.prod_ite]

private theorem telescope (s : Finset (Fin n)) :
    1 + (-2:ℤ)*(∑ j ∈ s,pref s id j) = (-1:ℤ)^s.card := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases ne : s.Nonempty
    · let a := s.max' ne
      have mem : a∈s := max'_mem s ne
      let t := s.erase a
      have na : a∉t := notMem_erase a s
      have eqn : insert a t=s := insert_erase mem
      have sm := ih t (erase_ssubset mem)
      have less (x) (hx : x∈t) : x<a :=
        lt_of_le_of_ne (le_max' s x (mem_erase.mp hx).2) (mem_erase.mp hx).1
      have old (j) (hj : j∈t) : pref s id j=pref t id j := by
        rw [←eqn]; simp [pref,below,na,(less j hj).not_gt]
      have last : pref s id a=(-1:ℤ)^t.card := by
        rw [←eqn]; simp [pref,below,na,prod_congr rfl (fun x hx => if_pos (less x hx))]
      have sum' : (∑ j ∈ s,pref s id j)=pref s id a+∑ j ∈ t,pref t id j := by
        conv_lhs => arg 1; rw [←eqn]
        rw [sum_insert na,sum_congr rfl old]
      have card : s.card=t.card+1 := by rw [←eqn,card_insert_of_notMem na]
      rw [sum',last,card,pow_succ]; linarith
    · simp [not_nonempty_iff_eq_empty.mp ne]

private theorem pref_image (s : Finset (Fin n)) (σ : P n) (a : Fin n) :
    pref (s.image σ) id a=pref s σ a := by simp [pref,prod_image σ.injective.injOn]

/-- Laplace expansion after removing the smallest row. The unpaired branch
handles odd lengths too. Each paired branch removes both endpoints. -/
theorem matching_step (s : Finset (Fin n)) (σ : P n) {a : Fin n} (ha : a∉s)
    (least : ∀ j∈s,a<j) :
    restricted (insert a s) σ = restricted s σ +
      ∑ j ∈ s, (if σ j<σ a then -2 else 0)*pref s id j*restricted (s.erase j) σ := by
  classical
  let u := s.filter (fun j => σ j<σ a)
  have lp : pref s id a=1 := prod_eq_one (fun x hx => by simp [below,(least x hx).not_gt])
  have rp : pref s σ (σ a)=(-1:ℤ)^u.card := by simp [pref,below,prod_ite,u]
  have val (j) (hj : j∈u) : pref u σ (σ j)=pref s σ (σ j) := by
    unfold pref; rw [prod_filter]; apply prod_congr rfl; intro x _
    split_ifs with h
    · rfl
    · simp [below,show ¬σ x<σ j from fun z => h (z.trans (mem_filter.mp hj).2)]
  have tel := telescope (u.image σ)
  rw [sum_image σ.injective.injOn,card_image_of_injective _ σ.injective] at tel
  simp only [pref_image] at tel
  rw [sum_congr rfl val] at tel
  rw [restricted_insert s σ ha,lp,one_mul,rp,←tel,add_mul,one_mul,add_right_inj,
    mul_assoc,Finset.sum_mul,Finset.mul_sum]
  conv_lhs => rw [show u=s.filter (fun j => σ j<σ a) from rfl,sum_filter]
  apply sum_congr rfl; intro j hj
  by_cases h : σ j<σ a
  · simp only [h,if_true,mul_assoc,erase_pref s σ hj]
  · simp [h]
end
end LocalSignMatching
