import PermanentLayout
import Mathlib.Data.Nat.Choose.Bounds

namespace PermanentMod.Uniform
open Finset Jobs

/-- Enumerate the t-subsets directly, excluding partial vertex covers. -/
def graphs (a t : ℕ) : Finset (Finset (Edge a)) :=
  (univ.powersetCard t).filter (fun E => vertices E = univ)


theorem graph_card (a t : ℕ) : (graphs a t).card ≤ (a*a)^t := by
  apply (card_filter_le ..).trans
  simpa [card_powersetCard] using Nat.choose_le_pow (a*a) t

theorem graph_subtype (a t : ℕ) :
    Fintype.card {E : Pattern a // E.val.card=t} = (graphs a t).card := by
  let e : {E : Pattern a // E.val.card=t} ≃ ↥(graphs a t) :=
    { toFun := fun x => ⟨x.val.val,by simp [graphs,x.val.property,x.property]⟩
      invFun := fun x => ⟨⟨x.val,(mem_filter.mp x.property).2⟩,
        (mem_powersetCard.mp (mem_filter.mp x.property).1).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa using Fintype.card_congr e

def jobBound (k : ℕ) := k*(2*k+1)*((2*k+1)^(2*k))*((2*k+1)^(2*k))

theorem job_count (k : ℕ) : jobs k ≤ jobBound k := by
  classical
  let b := 2*k+1
  have h (t : Fin k) (a : Fin (2*t.val+1)) : Fintype.card
      ({E : Pattern a.val // E.val.card=t.val} × Equiv.Perm (Fin a.val)) ≤ b^(2*k)*b^(2*k) := by
    rw [Fintype.card_prod,graph_subtype,Fintype.card_perm,Fintype.card_fin]
    have ha : a.val≤2*k := by omega
    have hb : a.val≤b := by dsimp [b]; omega
    apply Nat.mul_le_mul
    · apply (graph_card ..).trans
      calc (a.val*a.val)^t.val ≤ (b*b)^t.val := Nat.pow_le_pow_left (Nat.mul_le_mul hb hb) _
           _ = b^(2*t.val) := by rw [←sq,pow_mul]
           _ ≤ _ := Nat.pow_le_pow_right (by dsimp [b]; omega) (by omega)
    · exact a.val.factorial_le_pow.trans ((Nat.pow_le_pow_left hb _).trans
        (Nat.pow_le_pow_right (by dsimp [b]; omega) ha))
  simp only [jobs,Job,Fintype.card_sigma]
  calc
    _ ≤ ∑ _t : Fin k, b*(b^(2*k)*b^(2*k)) := by
      apply sum_le_sum; intro t _
      exact (sum_le_sum fun a _ => h t a).trans (by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ (by dsimp [b]; omega))
    _ = _ := by simp [jobBound,b]; ring

end PermanentMod.Uniform
