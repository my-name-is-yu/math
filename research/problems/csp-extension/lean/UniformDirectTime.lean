import UniformDirectMachine
import PermanentBudget

noncomputable section
namespace PermanentMod.Uniform.Direct
open Groundwork Groundwork.Prog Groundwork.Stepped Turing WeightedCSP Host Finset

theorem mag {N} (A : Square N ℤ) (k j : ℕ) (hj : j<count (input k A)) :
    (term (input k A,j)).natAbs≤2^(k*N) := by
  let v : Fin (N^N) := ⟨j,by simpa [count] using hj⟩
  let f : Fin N → Fin N := finFunctionFinEquiv.symm v
  have hh : j=(finFunctionFinEquiv f).val := (congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply v)).symm
  rw [hh]
  simp only [term,dim_input,prod_fin,digit_input,cell_input]
  split
  · rw [Int.natAbs_natCast,pow_mul]
    calc _ ≤ ∏ _ : Fin N,(2^k:ℕ) := by
          apply prod_le_prod' (fun i _ => ?_)
          exact ((Int.toNat_lt (Int.emod_nonneg _ (by positivity))).2
            (by exact_mod_cast (Int.emod_lt_of_pos (A (f i) i) (by positivity : (0:ℤ)<2^k)))).le
         _ = _ := by simp
  · simp

theorem direct_time : ∃ (M : TM2ComputableAux Bool Bool) (q : ℕ),
    (∀ i,Finite (M.tm.Γ i)) ∧ ∀ k N (A : Square N ℤ),
    ∃ t,Wrap.Outputs M (input k A) (output k A) t ∧
      t≤q*(2*N^N+3)*(100*(N+k+2)^4)^q := by
  let _ := IsPolyT.ofFun term_poly
  let loop := sumRange count (ofFun term)
  let _ : IsPolyT loop := IsPolyT.sumRange count_poly
  let _ : IsPolyT (ofFun (id : W→W)) := IsPolyT.ofFun PolyT.id'
  let whole := map2 (fun x s => finish (x,s)) (ofFun (id : W→W)) loop
  let _ : IsPolyT whole := IsPolyT.map2 finish_poly
  obtain ⟨M,q,fin,run⟩ := CountKSat.exists_tmW whole
  refine ⟨M,q,fin,?_⟩
  intro k N A
  let x := input k A
  have hlen : x.length=k+1+(N+1+N*N*k) := by
    simp [x,input,Serial.header,Program.input_length]; omega
  have cx : count x=N^N := by simp [count,x]
  have sx : size x=2*x.length+1 := size_bools x
  have sz {a b : ℕ} (h : a≤2^b) : size a≤b+2 := by
    rw [size_nat]; apply Nat.succ_le_succ
    exact Nat.size_le.mpr (h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  have cn : N^N≤2^(N*N) := by rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have nsz : size (count x)≤N*N+2 := by rw [cx]; exact sz cn
  have csz : size (count x*2^(k*N))≤N*N+k*N+2 := by
    apply sz; rw [cx,pow_add]; gcongr
  let S := size x+N*N+k*N+6
  have each (j : ℕ) (hj : j<count x) : (ofFun term).Runs (x,j) 1 S (term (x,j)) := by
    apply (ofFun_runs term (x,j)).mono le_rfl
    have ji := size_nat_mono hj.le
    have tm := sz (mag A k j hj)
    change size (term (x,j)).natAbs≤k*N+2 at tm
    rw [size_nat] at tm
    change max (size x+size j) ((term (x,j)).natAbs.size+1)+1≤S
    unfold S; omega
  have r := sumRange_runs (M:=ofFun term) (N:=count) (a:=x) (fun _ => 1) (fun j => term (x,j))
    (2^(k*N)) S each (fun j hj => mag A k j hj)
  have big := map2_runs (f:=fun x s => finish (x,s)) (ofFun_runs (id : W→W) x) r
  have final : finish (x,∑ j ∈ range (count x),term (x,j))=output k A := by
    unfold x; rw [sum_correct,finish,prec_input,Program.residue_per]; rfl
  simp only [id_eq] at big
  rw [final] at big
  obtain hh := run _ _ _ _ big
  refine ⟨_,hh,?_⟩
  simp only [sum_const,card_range,nsmul_eq_mul,cx,max_self, Nat.cast_id]
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul_left; simp; omega
  · apply Nat.pow_le_pow_left
    dsimp only [S]
    rw [sx,hlen]
    rw [cx] at nsz csz
    rw [max_def]; split
    all_goals nlinarith only [nsz,csz,Nat.zero_le (N^4),Nat.zero_le (k^4),Nat.zero_le (N^3*k),Nat.zero_le (k^3*N),
      Nat.zero_le (N^2*k^2),Nat.zero_le (N*k),Nat.zero_le N,Nat.zero_le k,
      Nat.zero_le (N^2*k),Nat.zero_le (N*k^2),Nat.zero_le (N^2),Nat.zero_le (k^2),
      Nat.zero_le (k^3),Nat.zero_le (N^3)]

end PermanentMod.Uniform.Direct
