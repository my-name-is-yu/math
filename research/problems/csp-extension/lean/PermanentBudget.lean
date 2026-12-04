import PermanentExecution

noncomputable section
namespace PermanentMod.Program
open WeightedCSP WeightedCSP.Factors WeightedCSP.Input Groundwork Groundwork.Prog Groundwork.Stepped Layout Scalar Jobs Finset
variable {N k : ℕ}

/-- Below this parameter-only threshold, the set of input words is finite. -/
def threshold (k : ℕ) := max 2 (max k (max (jobs k) (frame k).length))

theorem input_length (A : Square N ℤ) (k : ℕ) : (input k A).length = N+1+N*N*k := by
  unfold input Serial.header
  rw [List.length_append,List.length_replicate,List.length_cons,List.length_flatten]
  rw [List.map_ofFn]
  have eq : (List.length ∘ Encode.paired (fun i j => toWord k (A i j % (2:ℤ)^k).toNat)) = (fun _ : Fin (N*N) => k) := by funext p; simp [Encode.paired]
  rw [eq]; simp; ring

def allowance (N : ℕ) := 50*(N+1)^4
theorem args_bound (A : Square N ℤ) (k : ℕ) (hn : threshold k≤N) :
    (source A k).length≤allowance N ∧ num (source A k)≤allowance N ∧
    ∀ b<num (source A k), len (source A k,b)≤allowance N := by
  simp only [threshold,max_le_iff] at hn
  have sl : (source A k).length ≤ N+(N+1+N*N*N) := by
    rw [source,List.length_append,input_length]
    have := Nat.mul_le_mul_left (N*N) hn.2.1
    omega
  have nl : num (source A k)≤(N+1)*N := by
    rw [num,n_source,count_source,if_neg (by omega : ¬N<2)]
    exact Nat.mul_le_mul_left _ hn.2.2.1
  refine ⟨sl.trans (by unfold allowance; nlinarith),nl.trans (by unfold allowance; nlinarith),?_⟩
  intro b hb
  rw [len_pair,len_bools,len_nat]
  have small : b.size≤b+1 := by have h := Groundwork.Prog.size_nat_le b; rw [size_nat] at h; omega
  dsimp only [allowance]
  nlinarith only [small,sl,hb,nl,Nat.zero_le (N^4),Nat.zero_le (N^3),Nat.zero_le (N^2),Nat.zero_le N]

theorem val_mag {v n m w : ℕ} (F : Tables v n m) (width : BitsLE F w) :
    (Factors.value F).natAbs ≤ 2^(n*v+w*m) := by
  have hp (z : Fin v→Fin n) : |∏ j,eval (F j) z| ≤ (2:ℤ)^(w*m) := by
    rw [Finset.abs_prod, pow_mul]
    simpa using (Finset.prod_le_prod (s:=Finset.univ) (f:=fun j => |eval (F j) z|) (g:=fun _ : Fin m => (2:ℤ)^w)
      (fun _ _ => abs_nonneg _) (fun j _ => width j _ _) : _)
  have hs := (Finset.abs_sum_le_sum_abs (fun z : Fin v→Fin n => ∏ j,eval (F j) z) univ).trans
    (Finset.sum_le_sum (fun z _ => hp z))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul] at hs
  have le : n^v ≤ (2^n)^v := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have eq : (n^v:ℤ)≤(2^n:ℤ)^v := by exact_mod_cast le
  rw [pow_add,pow_mul]
  have hh : ((Factors.value F).natAbs:ℤ)≤_ := (Int.natCast_natAbs _).symm ▸ hs.trans (mul_le_mul_of_nonneg_right eq (by positivity))
  exact_mod_cast hh

theorem width_key (A : Square N ℤ) (k : ℕ) (i : Fin (N+1)) (j : Fin (jobs k)) :
    BitsLE (integralTables (residues A k) k i (jobOf j)) (wBits (source A k)) := by
  let _ : NeZero (modulus N k) := ⟨(modulus_pos N k).ne'⟩
  have lim (r : ZMod (modulus N k)) : |(r.val:ℤ)|≤(2:ℤ)^(wBits (source A k)) := by
    rw [abs_of_nonneg (by positivity),wBits,m_source,Nat.size_eq_bits_len]
    exact_mod_cast (r.val_lt.trans_le (Nat.lt_size_self _).le).le
  exact Shape.width _ _ _ _ (fun _ _ => lim _) (fun _ _ => lim _)

end PermanentMod.Program
