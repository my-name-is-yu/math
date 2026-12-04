import Phi.IntegerTypes

namespace SwapBound
open Matrix Finset
set_option backward.isDefEq.respectTransparency false

theorem integral_reindex {I S U : Type} [Fintype S] [Fintype U]
    {M : Matrix I I ℚ} {D K} (h : IntegralFactors M D S K) (e : S ↪ U) :
    IntegralFactors M D U K := by
  classical
  obtain ⟨f,hf,eqn⟩ := h
  let g := fun side i => Function.extend e (f side i) 0
  refine ⟨g, ?_, ?_⟩
  · intro side i k
    by_cases hk : ∃ z, e z = k
    · obtain ⟨z,rfl⟩ := hk
      simpa [g,e.injective.extend_apply] using hf side i z
    · simp [g,Function.extend_apply' _ _ _ hk]
  · intro i j
    rw [eqn]
    apply Fintype.sum_of_injective e e.injective
    · intro u hu
      simp [g,Function.extend_apply' _ _ _ hu]
    · intro u
      simp [g,e.injective.extend_apply]

theorem integral_pull {I I' S : Type} [Fintype S] {D K} {M : Matrix I I ℚ}
    (e : I' → I) (h : IntegralFactors M D S K) : IntegralFactors (M.submatrix e e) D S K := by
  obtain ⟨f,hf,eqn⟩ := h
  exact ⟨fun side i k => f side (e i) k, fun side i k => hf side (e i) k, fun i j => eqn (e i) (e j)⟩

def cap (r t : ℕ) := if 0<r ∧ 0<t then Nat.clog 2 r else 0

theorem caps_estimate {r t b lam : ℕ} {Z ρ : ℝ} (hb : 2 ≤ b) (hz : 1 ≤ Z)
    (rate : Real.logb b Z ≤ 2*ρ)
    (bound : Real.sqrt ((r:ℝ)*t) ≤ Z ^ Nat.clog b (2^lam)) :
    ((cap r t + cap t r : ℕ) : ℝ) ≤ 4*ρ*lam + (2*Real.logb 2 Z+2) := by
  have hrho : 0 ≤ ρ := by linarith [Real.logb_nonneg (by exact_mod_cast hb : 1 < (b:ℝ)) hz]
  have hlog := Real.logb_nonneg (by norm_num : (1:ℝ)<2) hz
  by_cases good : 0<r ∧ 0<t
  · simp only [cap, if_pos good, if_pos good.symm]
    have hh := bit_estimate good.1 good.2 hb hz bound
    nlinarith [mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg lam)]
  · simp only [cap,if_neg good,if_neg (show ¬(0<t ∧ 0<r) from fun h => good h.symm),
      Nat.add_zero,Nat.cast_zero]
    positivity

/-- Actual integer factors on a power-of-two state set for a type, with uniform entry bounds. -/
theorem typed_binary_factors {b J n D K} {A : Fin J → Tensor b} (hD : 0<D)
    (h : ∀ j tr, IntegralFactors (cut tr (A j)) D (Fin (cut tr (A j)).rank) K)
    (t : Profile n J) (tr : Bool) :
    let k := fun dir => columns t (fun j => (cut dir (A j)).rank)
    IntegralFactors (cut tr (typed A t)) (D^n) (Fin (2^cap (k tr) (k (!tr)))) (K^n) := by
  classical
  intro k
  have f (dir) := typed_integral h dir t
  have card (dir) : Fintype.card (TypeState A dir t) = k dir := type_state_card ..
  by_cases good : 0<k tr ∧ 0<k (!tr)
  · apply integral_reindex (f tr)
    exact (Fintype.equivFinOfCardEq (card tr)).toEmbedding.trans
      (Fin.castLEEmb (by simpa [cap,good] using Nat.le_pow_clog (by decide : 1<2) (k tr)))
  · have ex : ∃ dir, k dir = 0 := by
      by_cases a : 0<k tr
      · exact ⟨!tr, by by_contra hn; exact good ⟨a,Nat.pos_of_ne_zero hn⟩⟩
      · exact ⟨tr, by omega⟩
    obtain ⟨dir,hempty⟩ := ex
    obtain ⟨_,_,hzero⟩ := f dir
    let _ : IsEmpty (TypeState A dir t) := Fintype.card_eq_zero_iff.mp ((card dir).trans hempty)
    have zero : ∀ x y u v, typed A t x y u v = 0 := by
      intro x y u v
      cases dir
      · simpa [cut,row,hD.ne'] using hzero (x,y) (u,v)
      · simpa [cut,col,row,flip,hD.ne'] using hzero (x,u) (y,v)
    refine ⟨fun _ _ _ => 0, by simp, ?_⟩
    intro i j
    cases tr <;> simp [cut,col,row,flip,zero]

end SwapBound
