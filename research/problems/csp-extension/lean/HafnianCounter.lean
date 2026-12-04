import HafnianRun
import PermanentCounter
noncomputable section
namespace HafnianMod.Wire
open WeightedCSP Groundwork Turing Finset
variable {N k : ℕ}
theorem vertices_rate (v k : ℕ) (hk : 1≤k) (hv : v≤4*k) :
    let V := max 2 v
    (V:ℝ)/Real.sqrt (Real.logb 2 (2*(V:ℝ))) ≤
      8*k/Real.sqrt (Real.logb 2 (2*(max 1 k:ℕ))) := by
  intro V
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


def RunsAt (M : TM2ComputableAux Bool Bool) (A : Matrix (Fin N) (Fin N) ℤ) (k b t : ℕ) :=
  Wrap.Outputs M (build (source A k,b)) (Compile.output (valueAt A k b)) t
theorem active {A : Matrix (Fin N) (Fin N) ℤ} {b k : ℕ} (hb : b<num (source A k)) :
    2≤N ∧ Even N ∧ b<(N/2+1)*ct k := by
  simp only [num,dim_src,count_src] at hb
  split at hb
  · omega
  · rename_i h
    have hh : N%2=0 := by omega
    exact ⟨by omega,⟨N/2,by omega⟩,hb⟩
theorem width_ok (A : Matrix (Fin N) (Fin N) ℤ) (k i : ℕ) (q : Job k) :
    Factors.BitsLE (callTables A k i q) (capBits (source A k)) := by
  rw [capBits,md_src,Nat.size_eq_bits_len]
  exact table_bits _ _ _

set_option maxHeartbeats 1800000 in
theorem counter (p : ℕ) :
    ∃ M : TM2ComputableAux Bool Bool, (∀ s,Finite (M.tm.Γ s)) ∧ ∃ c : ℕ,
    ∀ {N} (A : Matrix (Fin N) (Fin N) ℤ) (k b : ℕ), b<num (source A k) →
      (∃ t,RunsAt M A k b t) ∧ (capBits (source A k)≤N^p →
        ∃ t, RunsAt M A k b t ∧ (t:ℝ)≤(N:ℝ)^((c:ℝ)*PermanentMod.Program.rate k)) := by
  obtain ⟨M,hM,all⟩ := count_bounded_occurrence 4
  obtain ⟨C,run⟩ := all p
  refine ⟨M,hM,8*C,?_⟩
  intro N A k b hb
  obtain ⟨hn,even,valid⟩ := active hb
  let s := finProdFinEquiv.symm (⟨b,valid⟩ : Fin ((N/2+1)*ct k))
  have keyb : key s.1 s.2=b := by
    rw [←key_eq,Prod.mk.eta]; exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply _)
  let q := job (k:=k) s.2
  let F := callTables A k s.1 q
  let v := q.1.val
  let w := capBits (source A k)
  have hd : Factors.OccurrenceLE F 4 := degree _ _ _
  have hw : Factors.BitsLE F w := width_ok A k s.1 q
  have small : 2≤(v+2)*N := by nlinarith
  have conv (t : ℕ) : RunsAt M A k b t ↔ Wrap.Outputs M (Raw.encode F w) (Compile.output (Factors.value F)) t := by
    rw [RunsAt,←keyb,build_ok _ _ _ even,value_key]
  constructor
  · obtain ⟨_,R⟩ := all w
    have H : w≤((v+2)*N)^w := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left small _)
    obtain ⟨t,out,_⟩ := R _ _ _ _ F hn hd hw H
    exact ⟨t,(conv t).mpr out⟩
  · intro H
    have ww : w≤((v+2)*N)^p := H.trans (Nat.pow_le_pow_left (by nlinarith) _)
    obtain ⟨t,out,h⟩ := run _ _ _ _ F hn hd hw ww
    refine ⟨t,(conv t).mpr out,h.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1≤N)) ?_)⟩
    have hk := q.2.1.property.1
    have hv := q.1.isLt
    have le := vertices_rate q.1.val k (by omega) (by omega)
    generalize q.1.val=vnum at le ⊢
    have hh := mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) C)
    simpa only [PermanentMod.Program.rate,Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hh
theorem finite_budget (M : TM2ComputableAux Bool Bool) (A : Matrix (Fin N) (Fin N) ℤ) (k : ℕ)
    (run : ∀ b<num (source A k),∃ t,RunsAt M A k b t) :
    let x:=source A k
    ∃ B,x.length≤B ∧ num x≤B ∧ ∀ b<num x,(build (x,b)).length≤B ∧ Groundwork.size (weight (x,b))≤B ∧
        (weight (x,b)*valueAt A k b).natAbs≤2^B ∧ ∃ t≤B,RunsAt M A k b t := by
  intro x
  let term (r : Fin (num x)) := (build (x,r.val)).length+Groundwork.size (weight (x,r.val))+
    (weight (x,r.val)*valueAt A k r.val).natAbs+(run r.val r.isLt).choose
  let B := x.length+num x+∑ r, term r
  refine ⟨B,by dsimp only [B]; omega,by dsimp only [B]; omega,?_⟩
  intro b hb
  let r : Fin (num x) := ⟨b,hb⟩
  have le := single_le_sum (f:=term) (fun _ _ => Nat.zero_le _) (mem_univ r)
  change (build (x,b)).length+Groundwork.size (weight (x,b))+
    (weight (x,b)*valueAt A k b).natAbs+(run b hb).choose ≤ _ at le
  have t := (run b hb).choose_spec
  have a : (weight (x,b)*valueAt A k b).natAbs≤B := by dsimp only [B]; omega
  refine ⟨by dsimp only [B]; omega,by dsimp only [B]; omega,a.trans Nat.lt_two_pow_self.le,(run b hb).choose,by dsimp only [B]; omega,t⟩

end HafnianMod.Wire
