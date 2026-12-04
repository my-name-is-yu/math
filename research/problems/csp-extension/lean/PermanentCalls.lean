import PermanentPacking

noncomputable section
namespace PermanentMod
open WeightedCSP Groundwork Turing Packing Polynomial

/-- Uniform rate for a smaller layer t<k. The cost of precision has already
been bounded with the single exponent p=6. -/
theorem compare_shape (t k : ℕ) (ht : t<k) :
    let V := max 2 (4*t)
    (V:ℝ)/Real.sqrt (Real.logb 2 (2*(V:ℝ))) ≤
      8*k/Real.sqrt (Real.logb 2 (2*(max 1 k:ℕ))) := by
  intro V
  have hk : 1≤k := by omega
  have vmin : 2≤V := le_max_left _ _
  have vmax : V≤4*k := by dsimp [V]; omega
  have vpos : 0<(V:ℝ) := by exact_mod_cast (by omega : 0<V)
  have kpos : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  rw [max_eq_right hk]
  let L (n : ℕ) := Real.sqrt (Real.logb 2 (2*(n:ℝ)))
  have log_one (n : ℕ) (hn : 1≤n) : 1 ≤ Real.logb 2 (2*(n:ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),Real.rpow_one]
    exact_mod_cast (by omega : 2≤2*n)
  have lg (n : ℕ) (hn : 1≤n) : 1≤L n := by
    have := Real.sqrt_le_sqrt (log_one n hn); simpa [L] using this
  have pos (n : ℕ) (hn : 1≤n) : 0<L n := lt_of_lt_of_le zero_lt_one (lg _ hn)
  change (V:ℝ)/L V ≤ 8*k/L k
  rw [div_le_div_iff₀ (pos _ (by omega)) (pos _ hk)]
  by_cases big : k≤V^2
  · have hlog : Real.logb 2 (2*(k:ℝ)) ≤ Real.logb 2 ((2*(V:ℝ))^2) := by
      apply (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).2
      exact_mod_cast (by nlinarith : 2*k≤(2*V)^2)
    rw [Real.logb_pow] at hlog
    have hL : L k ≤ 2*L V := by
      have u := Real.sq_sqrt (show 0≤Real.logb 2 (2*(k:ℝ)) by linarith [log_one k hk])
      have w := Real.sq_sqrt (show 0≤Real.logb 2 (2*(V:ℝ)) by linarith [log_one V (by omega)])
      dsimp [L]
      norm_num at hlog
      nlinarith only [u,w,hlog,Real.sqrt_nonneg (Real.logb 2 (2*(V:ℝ))),Real.sqrt_nonneg (Real.logb 2 (2*(k:ℝ)))]
    have h := mul_le_mul (show (V:ℝ)≤4*k by exact_mod_cast vmax) hL (by exact Real.sqrt_nonneg _) (by positivity)
    linarith
  · have lelog : Real.logb 2 (2*(k:ℝ)) ≤ 2*k := by
      apply (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).2
      have h : (2*k:ℕ) ≤ 2^(2*k) := Nat.lt_two_pow_self.le
      rw [←show ((2*k:ℕ):ℝ)=2*(k:ℝ) by push_cast; ring,Real.rpow_natCast]
      exact_mod_cast h
    have sq1 : (L k)^2 = Real.logb 2 (2*(k:ℝ)) := Real.sq_sqrt (by linarith [log_one k hk])
    have vsq : (V:ℝ)^2 ≤ k := by exact_mod_cast (by omega : V^2≤k)
    have hh := mul_le_mul vsq (sq1.le.trans lelog) (sq_nonneg _) kpos.le
    have lim : (V:ℝ)*L k ≤ 2*k := by nlinarith only [hh,kpos,vpos,pos k hk,sq_nonneg ((V:ℝ)*L k-2*k)]
    nlinarith only [lim,mul_le_mul_of_nonneg_left (lg V (by omega)) kpos.le,kpos]

def packedTables {a N : ℕ} (b : ℕ) (B U : Square N (Polynomial ℕ)) (E : Pattern a) (π : Equiv.Perm (Fin a)) :=
  Shape.tables (B.map (intEval (base N a b))) (U.map (intEval (base N a b))) E π

/-- A genuine ordinary machine, independent of k,t and the pattern, on its
encoded table input. Its output contains every recoverable coefficient. -/
theorem count_shape :
    ∃ M : TM2ComputableAux Bool Bool, (∀ s, Finite (M.tm.Γ s)) ∧ ∃ C : ℕ,
      ∀ (k t a N b : ℕ) (E : Pattern a) (π : Equiv.Perm (Fin a)) (B U : Square N (Polynomial ℕ)),
        2≤N → k≤N → t<k → E.val.card=t → a≤2*t → b≤3*k → Good B b → Good U b →
        let F := packedTables b B U E π
        ∃ T : ℕ, Nonempty (TM2OutputsInTime M.tm
          ((Raw.encode F (tableBits N a b)).map M.inputAlphabet.invFun)
          (some ((Compile.output (Factors.value F)).map M.outputAlphabet.invFun)) T) ∧
        (T:ℝ) ≤ (N:ℝ)^((C:ℝ)*k/Real.sqrt (Real.logb 2 (2*(max 1 k:ℕ)))) := by
  obtain ⟨M,hM,all⟩ := count_bounded_occurrence 3
  obtain ⟨c,run⟩ := all 6
  refine ⟨M,hM,8*c,?_⟩
  intro k t a N b E π B U hn hk ht he ha hb hB hU F
  have w := polynomial_width hn hk (by omega : a≤2*k) hb
  have w' : tableBits N a b ≤ ((Chain.nVar (Shape.extra E)+2)*N)^6 :=
    w.trans (Nat.pow_le_pow_left (by gcongr; omega) _)
  obtain ⟨T,hT,cost⟩ := run _ _ _ _ F hn (Shape.occurrence _ _ _ _)
    (Shape.width _ _ _ _ (entry_bound _ hB) (entry_bound _ hU)) w'
  refine ⟨T,hT,cost.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1≤N)) ?_)⟩
  rw [Shape.var_count,he]
  have h := mul_le_mul_of_nonneg_left (compare_shape t k ht) (Nat.cast_nonneg (α:=ℝ) c)
  simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc,mul_assoc,mul_left_comm,mul_comm] using h

end PermanentMod
