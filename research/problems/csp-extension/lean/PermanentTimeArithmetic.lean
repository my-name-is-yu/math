import PermanentRate

noncomputable section
namespace PermanentMod.Program
/-- A uniform polynomial overhead in the maximum of setup cost and the
single-call time preserves the exponent, including the extra advice step. -/
def budget (N k c p : ℕ) := max (N^p) ⌊(N:ℝ)^((c:ℝ)*rate k)⌋₊
theorem batch_rate {N : ℕ} (hn : 2≤N) (k c p q : ℕ) :
    ((q*(budget N k c p+2)^q+1:ℕ):ℝ) ≤
    (N:ℝ)^(((q*c:ℕ):ℝ)*rate k + ((q*(p+2)+q+1:ℕ):ℝ)) := by
  have NN : (1:ℝ)≤N := by exact_mod_cast (by omega : 1≤N)
  let r := ((p:ℝ)+(c:ℝ)*rate k)
  have pos : 0≤r := by unfold r; exact add_nonneg (by positivity) (mul_nonneg (by positivity) (rate_nonneg k))
  have one : 1≤(N:ℝ)^r := Real.one_le_rpow NN pos
  have realB : (budget N k c p:ℝ)≤(N:ℝ)^r := by
    unfold budget
    rw [Nat.cast_max]
    apply max_le
    · rw [Nat.cast_pow,←Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le NN
      dsimp only [r]; linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (rate_nonneg k)]
    · apply (Nat.floor_le (by positivity : (0:ℝ)≤(N:ℝ)^((c:ℝ)*rate k))).trans
      exact Real.rpow_le_rpow_of_exponent_le NN (by dsimp only [r]; linarith [Nat.cast_nonneg (α:=ℝ) p])
  have two : (2:ℝ)≤N := by exact_mod_cast hn
  have pl : ((budget N k c p+2:ℕ):ℝ)≤(N:ℝ)^(r+2) := by
    rw [Real.rpow_add (by positivity : (0:ℝ)<N),Real.rpow_two]; push_cast
    have sq : (3:ℝ)≤(N:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left sq (by positivity : 0≤(N:ℝ)^r)]
  have fac : (q+1:ℕ)≤N^(q+1) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn _)
  have za : 1≤(budget N k c p+2)^q := Nat.one_le_pow _ _ (by omega)
  have first : q*(budget N k c p+2)^q+1≤(q+1)*(budget N k c p+2)^q := by nlinarith
  calc ((q*(budget N k c p+2)^q+1:ℕ):ℝ) ≤ (((q+1)*(budget N k c p+2)^q:ℕ):ℝ) := by exact_mod_cast first
       _ ≤ (N:ℝ)^((q+1:ℕ):ℝ)*((N:ℝ)^(r+2))^q := by
         push_cast only [Nat.cast_mul,Nat.cast_pow]
         apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) pl q) (by positivity) (by positivity)
         rw [Real.rpow_natCast]; exact_mod_cast fac
       _ = _ := by
         rw [←Real.rpow_natCast ((N:ℝ)^(r+2)) q,←Real.rpow_mul (by positivity : (0:ℝ)≤N),←Real.rpow_add (by positivity : (0:ℝ)<N)]
         congr 1; dsimp only [r]; push_cast; ring
end PermanentMod.Program
