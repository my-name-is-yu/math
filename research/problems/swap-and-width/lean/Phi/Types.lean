import Phi.Amplification
import Phi.Examples

namespace SwapBound
open Matrix Finset
set_option backward.isDefEq.respectTransparency false
abbrev Word (n J : ℕ) := Fin n → Fin J
abbrev Profile (n J : ℕ) := Fin J → Fin (n+1)

def counts {n J} (w : Word n J) : Profile n J := fun j =>
  ⟨(univ.filter (fun i => w i = j)).card, Nat.lt_succ_of_le (by simpa using
    (card_le_univ (univ.filter (fun i => w i = j))))⟩

def wordTensor {b J} (A : Fin J → Tensor b) :
    (n : ℕ) → Word n J → Tensor (b^n)
  | 0, _ => swap 1
  | n+1, w => prodTensor (wordTensor A n (fun i => w i.succ)) (A (w 0))

theorem word_ranks {b J} (A : Fin J → Tensor b) (n) (w : Word n J) :
    (row (wordTensor A n w)).rank = ∏ i, (row (A (w i))).rank ∧
    (col (wordTensor A n w)).rank = ∏ i, (col (A (w i))).rank := by
  induction n with
  | zero => simpa [wordTensor] using swap_ranks 1
  | succ n ih =>
    obtain ⟨hr,hc⟩ := prod_ranks (wordTensor A n (fun i => w i.succ)) (A (w 0))
    simpa only [wordTensor, (ih (fun i => w i.succ)).1, (ih (fun i => w i.succ)).2,
      Fin.prod_univ_succ, Nat.mul_comm] using And.intro hr hc

theorem word_sum {b J} {A : Fin J → Tensor b} (H : Represents A) (n : ℕ)
    (x y u v : Fin (b^n)) : ∑ w, wordTensor A n w x y u v = swap (b^n) x y u v := by
  induction n with
  | zero => simp [wordTensor]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Fin J)
    rw [← e.sum_comp (fun w => wordTensor A (n+1) w x y u v), Fintype.sum_prod_type]
    change _ = swap (b^n*b) x y u v
    rw [← prod_swap (b^n) b]
    simp only [wordTensor, prodTensor, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
      ← sum_mul, ← mul_sum]
    rw [ih, H _ _ _ _]
    rfl

def typed {b J n} (A : Fin J → Tensor b) (t : Profile n J) : Tensor (b^n) :=
  fun x y u v => ∑ w ∈ univ.filter (counts · = t), wordTensor A n w x y u v

theorem typed_sum {b J n} {A : Fin J → Tensor b} (H : Represents A) (x y u v : Fin (b^n)) :
    ∑ t : Profile n J, typed A t x y u v = swap _ x y u v := by
  rw [← word_sum H n]
  exact sum_fiberwise univ counts _

def columns {n J} (t : Profile n J) (r : Fin J → ℕ) : ℕ :=
  (univ.filter (counts · = t)).card * ∏ j, r j ^ (t j).val

private theorem word_prod {M : Type} [CommMonoid M] {n J} (w : Word n J) (f : Fin J → M) :
    ∏ i, f (w i) = ∏ j, f j ^ ((counts w) j).val := by
  simpa [counts] using (prod_fiberwise' univ w f).symm

theorem typed_ranks {b J n} (A : Fin J → Tensor b) (t : Profile n J) :
    (row (typed A t)).rank ≤ columns t (fun j => (row (A j)).rank) ∧
    (col (typed A t)).rank ≤ columns t (fun j => (col (A j)).rank) := by
  let s := univ.filter (counts · = t)
  have bound (f : Word n J → Matrix (Pair (b^n)) (Pair (b^n)) ℚ) (r : Fin J → ℕ)
      (rank : ∀ w, (f w).rank = ∏ i, r (w i)) :
      (∑ w ∈ s, f w).rank ≤ columns t r := by
    apply (rank_sum_le s f).trans
    apply le_of_eq
    calc
      _ = ∑ _w ∈ s, ∏ j, r j ^ (t j).val := by
        apply sum_congr rfl
        intro w hw
        rw [rank, word_prod, (mem_filter.mp hw).2]
      _ = _ := by simp [columns, s]
  have R : row (typed A t) = ∑ w ∈ s, row (wordTensor A n w) := by ext; simp [typed, row, s, Matrix.sum_apply]
  have C : col (typed A t) = ∑ w ∈ s, col (wordTensor A n w) := by ext; simp [typed, col, flip, row, s, Matrix.sum_apply]
  rw [R,C]
  exact ⟨bound _ _ (fun w => (word_ranks A n w).1), bound _ _ (fun w => (word_ranks A n w).2)⟩


theorem type_weight_bound {b J n} (A : Fin J → Tensor b) (t : Profile n J) :
    Real.sqrt (columns t (fun j => (row (A j)).rank) *
      (columns t (fun j => (col (A j)).rank) : ℝ)) ≤ cost A ^ n := by
  let s := univ.filter (counts · = t)
  let r := fun j => (row (A j)).rank
  let c := fun j => (col (A j)).rank
  have factor (w : Word n J) (h : w ∈ s) :
      Real.sqrt ((∏ j, r j ^ (t j).val : ℕ) * ((∏ j, c j ^ (t j).val : ℕ) : ℝ)) =
        ∏ i, weight (A (w i)) := by
    rw [← (mem_filter.mp h).2, ← word_prod, ← word_prod]
    push_cast
    rw [← prod_mul_distrib, Real.sqrt_prod _ (fun _ _ => by positivity)]
    rfl
  calc
    _ = (s.card : ℝ) * Real.sqrt ((∏ j, r j ^ (t j).val : ℕ) * ((∏ j, c j ^ (t j).val : ℕ) : ℝ)) := by
      change Real.sqrt (((s.card * _) : ℕ) * (((s.card * _) : ℕ) : ℝ)) = _
      push_cast
      rw [show (s.card : ℝ) * _ * (s.card * _) = (s.card : ℝ)^2 * ((∏ j, (r j:ℝ) ^ (t j).val) * ∏ j, (c j:ℝ) ^ (t j).val) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    _ = ∑ w ∈ s, ∏ i, weight (A (w i)) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl factor
    _ ≤ ∑ w : Word n J, ∏ i, weight (A (w i)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => prod_nonneg fun _ _ => Real.sqrt_nonneg _)
    _ = _ := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) (j : Fin J) => weight (A j))]
      simp [cost, weight]

theorem padded_family {b J} (hb : 2 ≤ b) {A : Fin J → Tensor b} (H : Represents A) (lam : ℕ) :
    let n := Nat.clog b (2^lam)
    ∃ C : Profile n J → Tensor (2^lam),
      Fintype.card (Profile n J) = (n+1)^J ∧
      (∀ x y u v, ∑ t, C t x y u v = swap _ x y u v) ∧
      ∀ t, (row (C t)).rank ≤ columns t (fun j => (row (A j)).rank) ∧
        (col (C t)).rank ≤ columns t (fun j => (col (A j)).rank) ∧
        Real.sqrt (columns t (fun j => (row (A j)).rank) *
          (columns t (fun j => (col (A j)).rank) : ℝ)) ≤ cost A ^ n := by
  intro n
  let h : 2^lam ≤ b^n := Nat.le_pow_clog hb _
  let e := Fin.castLEEmb h
  refine ⟨fun t => pull e (typed A t), by simp [Profile], ?_, ?_⟩
  · intro x y u v
    simpa [pull, swap] using typed_sum (n := n) H (e x) (e y) (e u) (e v)
  · intro t
    obtain ⟨hr,hc⟩ := pull_ranks e (typed A t)
    obtain ⟨hR,hC⟩ := typed_ranks A t
    exact ⟨hr.trans hR, hc.trans hC, type_weight_bound A t⟩

end SwapBound
