import Phi.Types

namespace SwapBound
open Finset

theorem pack_types {J : ℕ} (n B : ℕ) (r : Fin J → ℕ) :
    (∑ j, r j * B ^ ((n+1)^j.val))^n =
    ∑ i : Fin ((n+1)^J), columns (finFunctionFinEquiv.symm i) r * B^i.val := by
  classical
  let code := fun (t : Profile n J) => (finFunctionFinEquiv t).val
  have code_word (w : Word n J) : code (counts w) = ∑ i, (n+1)^(w i).val := by
    rw [show code (counts w) = _ from finFunctionFinEquiv_apply _]
    simpa [counts] using (sum_fiberwise' univ w (fun j => (n+1)^j.val))
  let f := fun (w : Word n J) => ∏ i, r (w i) * B^((n+1)^(w i).val)
  have fiber (t : Profile n J) :
      ∑ w ∈ univ.filter (counts · = t), f w = columns t r * B^(code t) := by
    have eqn (w : Word n J) (hw : counts w = t) :
        f w = (∏ j, r j ^ (t j).val) * B^(code t) := by
      subst t
      dsimp only [f]
      rw [code_word,prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
      congr 1
      simpa [counts] using (prod_fiberwise' univ w r).symm
    calc
      _ = ∑ _w ∈ univ.filter (counts · = t), (∏ j, r j ^ (t j).val) * B^code t :=
        sum_congr rfl (fun w hw => eqn _ (mem_filter.mp hw).2)
      _ = _ := by simp [columns,Nat.mul_assoc]
  calc
    _ = ∏ _ : Fin n, ∑ j, r j * B ^ ((n+1)^j.val) := by simp
    _ = ∑ w, f w := Fintype.prod_sum _
    _ = ∑ t, ∑ w ∈ univ.filter (counts · = t), f w := (sum_fiberwise univ counts f).symm
    _ = ∑ t, columns t r * B^(code t) := sum_congr rfl fun t _ => fiber t
    _ = _ := by
      symm
      simpa only [code,Equiv.apply_symm_apply] using finFunctionFinEquiv.symm.sum_comp
        (fun t : Profile n J => columns t r * B^(code t))

private theorem digit_sum {N B : ℕ} (a : Fin N → ℕ) (bounds : ∀ i, a i < B) (j : Fin N) :
    (∑ i, a i * B^i.val) / B^j.val % B = a j := by
  induction N with
  | zero => exact j.elim0
  | succ n ih =>
    have hB : 0 < B := Nat.zero_lt_of_lt (bounds 0)
    have E : ∑ i, a i * B^i.val = a 0 + B * ∑ i : Fin n, a i.succ * B^i.val := by
      rw [Fin.sum_univ_succ, mul_sum]
      simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
      congr 1
      apply sum_congr rfl
      intro i _
      ring
    rw [E]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [Nat.mod_eq_of_lt (bounds 0)]
    · simp only [Fin.val_succ,pow_succ', ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (bounds 0),zero_add]
      exact ih _ (fun i => bounds i.succ) k

theorem columns_digit {J} (n : ℕ) (r : Fin J → ℕ) (i : Fin ((n+1)^J)) :
    let B := (∑ j, r j)^n + 1
    columns (finFunctionFinEquiv.symm i) r =
      ((∑ j, r j * B ^ ((n+1)^j.val))^n / B^i.val) % B := by
  intro B
  rw [pack_types]
  symm
  apply digit_sum
  intro k
  have total := pack_types n 1 r
  simp only [one_pow,mul_one] at total
  apply Nat.lt_succ_of_le
  rw [total]
  exact single_le_sum (f := fun i : Fin ((n+1)^J) => columns (finFunctionFinEquiv.symm i) r)
    (fun _ _ => Nat.zero_le _) (mem_univ k)

end SwapBound
