import PermanentReduction
import Mathlib.Algebra.Group.ForwardDiff

noncomputable section
namespace PermanentMod.Scalar
open Finset Polynomial Matrix
variable {N : ℕ}

/-- A composite modulus permits ordinary integer division after interpolation.
Every prime of the modulus divides the common interpolation step. -/
def scale (N k : ℕ) := 2*N.factorial*(2*k).factorial
def divisor (N k : ℕ) := (2*k).factorial*N.factorial*(scale N k)^N
def modulus (N k : ℕ) := divisor N k * 2^k
def rounds (N k : ℕ) := N+1+k

theorem scale_pos (N k : ℕ) : 0<scale N k := by unfold scale; positivity
theorem divisor_pos (N k : ℕ) : 0<divisor N k := by unfold divisor; positivity [scale_pos N k]
theorem modulus_pos (N k : ℕ) : 0<modulus N k := by unfold modulus; positivity [divisor_pos N k]

theorem nil_modulus (N k i : ℕ) : modulus N k ∣ (scale N k*i)^(rounds N k) := by
  let d := N.factorial*(2*k).factorial
  have eq : scale N k=2*d := by unfold scale d; ring
  refine ⟨2*d^k*i^(rounds N k),?_⟩
  rw [mul_pow]; unfold modulus divisor
  rw [show rounds N k=N+1+k from rfl,pow_add (scale N k),pow_succ (scale N k) N]
  rw [eq,mul_pow 2 d k]; dsimp [d]; ring

def kernel (N i : ℕ) : ℤ := (-1)^(N-i)*(N.choose i:ℤ)

theorem interpolate (p : Polynomial ℤ) (h : p.natDegree≤N) (s : ℕ) :
    (∑ i ∈ range (N+1), kernel N i*p.eval ((s:ℤ)*i)) = (N.factorial:ℤ)*s^N*p.coeff N := by
  let q := p.comp (C (s:ℤ)*X)
  have deg : q.natDegree ≤ N := by
    apply (natDegree_comp_le ..).trans
    have d : (C (s:ℤ)*X).natDegree ≤ 1 := (natDegree_mul_le ..).trans (by simp)
    simpa using Nat.mul_le_mul h d
  have cert : (fwdDiff (1:ℤ))^[N] q.eval 0 = (N.factorial:ℤ)*q.coeff N := by
    rcases lt_or_eq_of_le deg with small|eq
    · rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt small,coeff_eq_zero_of_natDegree_lt small]; simp
    · subst N
      have hh := congrFun q.fwdDiff_iter_degree_eq_factorial 0
      change _ = q.leadingCoeff*(q.natDegree.factorial:ℤ) at hh
      exact hh.trans (mul_comm _ _)
  rw [fwdDiff_iter_eq_sum_shift] at cert
  have cq : q.coeff N = p.coeff N*(s:ℤ)^N := comp_C_mul_X_coeff
  rw [cq] at cert
  simpa [q,kernel,eval_comp,smul_eq_mul,mul_assoc,mul_comm,mul_left_comm] using cert

theorem layer_degree (A : Square N ℤ) (a t : ℕ) : (layer (linearMatrix A) a t).natDegree≤N := by
  unfold layer
  apply natDegree_sum_le_of_forall_le
  intro F _
  unfold signedSum
  apply natDegree_sum_le_of_forall_le
  intro σ _
  split
  · have eq : (((σ.sign:ℤ):Polynomial ℤ)) = C (σ.sign:ℤ) := by simp
    rw [eq]; apply (natDegree_C_mul_le ..).trans
    apply (natDegree_prod_le ..).trans
    have bnd (i : Fin N) : (linearMatrix A i (σ i)).natDegree≤1 :=
      natDegree_add_le_of_degree_le (by simp) ((natDegree_mul_le ..).trans (by simp))
    simpa using Finset.sum_le_sum (s:=univ) (g:=fun _ => 1) (fun i _ => bnd i)
  · simp

def coeff (A : Square N ℤ) (k : ℕ) : ℤ :=
  ∑ t ∈ range k, (-2:ℤ)^t * ∑ a ∈ range (2*t+1), coeffLayer A a t

theorem coeff_correct (A : Square N ℤ) (k : ℕ) :
    (coeff A k : Residues.R k) = (A.permanent : Residues.R k) := by
  simp [coeff,mod_layers]

/-- Each summand uses a single ordinary integer matrix evaluation of a layer.
The quotient (2k)!/a! is always exact on the requested index range. -/
def numerator (A : Square N ℤ) (k : ℕ) : ℤ :=
  ∑ t ∈ range k, (-2:ℤ)^t * ∑ a ∈ range (2*t+1), (((2*k).factorial / a.factorial:ℕ):ℤ) *
    ∑ i ∈ range (N+1), kernel N i * (a.factorial:ℤ) *
      (layer (linearMatrix A) a t).eval ((scale N k:ℤ)*i)

theorem numerator_eq (A : Square N ℤ) (k : ℕ) : numerator A k=(divisor N k:ℤ)*coeff A k := by
  unfold numerator coeff
  rw [mul_sum]
  apply sum_congr rfl; intro t ht
  rw [mul_left_comm]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl; intro a ha
  have dvd := Nat.factorial_dvd_factorial (show a≤2*k by
    have := mem_range.mp ht; have := mem_range.mp ha; omega)
  have eq : (((2*k).factorial/a.factorial:ℕ):ℤ)*(a.factorial:ℤ) = ((2*k).factorial:ℤ) := by
    exact_mod_cast Nat.div_mul_cancel dvd
  have hh := interpolate (layer (linearMatrix A) a t) (layer_degree A a t) (scale N k)
  simp_rw [mul_right_comm (kernel N _) (a.factorial:ℤ),mul_comm _ (a.factorial:ℤ)]
  rw [←mul_sum,hh,←mul_assoc,eq]
  unfold divisor coeffLayer; push_cast; ring

theorem decode (A : Square N ℤ) (k : ℕ) :
    (numerator A k % (modulus N k:ℤ)) / (divisor N k:ℤ) = A.permanent % (2:ℤ)^k := by
  rw [numerator_eq,modulus,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    Int.mul_emod_mul_of_pos _ _ (by exact_mod_cast divisor_pos N k),Int.mul_ediv_cancel_left _ (by exact_mod_cast (divisor_pos N k).ne')]
  exact_mod_cast (ZMod.intCast_eq_intCast_iff' _ _ _).mp (coeff_correct A k)

end PermanentMod.Scalar
