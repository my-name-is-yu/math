import PermanentShape
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Degree

noncomputable section
namespace PermanentMod.Packing
open Finset Polynomial
variable {N a : ℕ}

theorem map_piece {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (B U : Square N R) (E : Finset (Edge a)) (π : Equiv.Perm (Fin a)) :
    φ (piece B U E π) = piece (B.map φ) (U.map φ) E π := by
  simp [piece,apply_ite]

theorem coefficient_digit (p : Polynomial ℕ) (b : ℕ) (h : ∀ j, p.coeff j<b) (i : ℕ) :
    p.eval b / b^i % b = p.coeff i := by
  have pos : 0<b := Nat.zero_lt_of_lt (h 0)
  induction i generalizing p with
  | zero =>
    have eq := congrArg (Polynomial.eval b) (divX_mul_X_add p)
    simp only [eval_add,eval_mul,eval_X,eval_C] at eq
    rw [pow_zero,Nat.div_one,←eq,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (h 0)]
  | succ i ih =>
    have eq := congrArg (Polynomial.eval b) (divX_mul_X_add p)
    simp only [eval_add,eval_mul,eval_X,eval_C] at eq
    have div : p.eval b / b = p.divX.eval b := by
      rw [← eq,Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt (h 0),Nat.zero_add]
    rw [pow_succ',←Nat.div_div_eq_div_mul,div,ih _ (by simpa [coeff_divX] using fun j => h (j+1)),coeff_divX]

theorem coeff_le_mass (p : Polynomial ℕ) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  rw [eval_eq_sum_range' (n:=max i p.natDegree+1) (by omega)]
  simpa using Finset.single_le_sum (s:=range (max i p.natDegree+1)) (f:=p.coeff)
    (fun _ _ => Nat.zero_le _) (a:=i) (by simp)

def digitBits (N a b : ℕ) := 1+2*a*(b+2*Nat.clog 2 (N+1))
def base (N a b : ℕ) := 2^digitBits N a b

def Good (P : Square N (Polynomial ℕ)) (b : ℕ) :=
  ∀ i j, (P i j).natDegree ≤ N ∧ ∀ t, (P i j).coeff t < 2^b

theorem mass_limit {p : Polynomial ℕ} (d w : ℕ) (hd : p.natDegree≤d) (hw : ∀ i,p.coeff i≤w) :
    p.eval 1 ≤ (d+1)*w := by
  rw [eval_eq_sum_range' (n:=d+1) (by omega)]
  simpa using sum_le_sum (s:=range (d+1)) (f:=p.coeff) (g:=fun _ => w) (fun i _ => hw i)

theorem piece_small (B U : Square N (Polynomial ℕ)) {b : ℕ} (hB : Good B b) (hU : Good U b)
    (E : Finset (Edge a)) (π : Equiv.Perm (Fin a)) (j : ℕ) : (piece B U E π).coeff j < base N a b := by
  apply (coeff_le_mass ..).trans_lt
  let L := Nat.clog 2 (N+1)
  have nl : N+1≤2^L := Nat.le_pow_clog (by decide) _
  have mass (P : Square N (Polynomial ℕ)) (hP : Good P b) (i j) :
      (P i j).eval 1≤2^(b+L) := by
    rw [pow_add,mul_comm]
    exact (mass_limit _ _ (hP i j).1 fun t => ((hP i j).2 t).le).trans (Nat.mul_le_mul_right _ nl)
  have mh := map_piece (evalRingHom 1) B U E π
  change (piece B U E π).eval 1 = _ at mh; rw [mh]
  have pb (P : Square N (Polynomial ℕ)) (h : Good P b) (x y : Fin a→Fin N) :
      (∏ i, (P.map (evalRingHom 1)) (x i) (y i)) ≤ (2^(b+L))^a := by
    simpa using prod_le_prod' (s:=univ) (g:=fun _ => 2^(b+L)) (fun i _ => mass P h (x i) (y i))
  have term (x y : Fin a→Fin N) : (if comparison E x y then 1 else 0)*
      (∏ i, (B.map (evalRingHom 1)) (x i) (y i))*(∏ i, (U.map (evalRingHom 1)) (y i) (x (π i))) ≤
      (2^(b+L))^a * (2^(b+L))^a := by
    split
    · rw [one_mul]; exact Nat.mul_le_mul (pb B hB x y) (pb U hU y (x ∘ π))
    · simp
  have h := sum_le_sum (s:=univ) (fun x _ => sum_le_sum (s:=univ) (fun y _ => term x y))
  apply h.trans_lt
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul]
  have nl' : N^a ≤ (2^L)^a := Nat.pow_le_pow_left (by omega) _
  calc _ ≤ (2^L)^a*((2^L)^a*((2^(b+L))^a*(2^(b+L))^a)) := by gcongr <;> exact_mod_cast nl'
       _ = 2^(2*a*(b+2*L)) := by simp only [←pow_mul,←pow_add]; congr 1; ring
       _ < _ := Nat.pow_lt_pow_right (by decide) (by dsimp [base,digitBits,L]; omega)

def intEval (s : ℕ) : Polynomial ℕ →+* ℤ := (Int.ofNatHom).comp (evalRingHom s)

theorem packed_value (B U : Square N (Polynomial ℕ)) {b : ℕ} (hB : Good B b) (hU : Good U b)
    (E : Pattern a) (π : Equiv.Perm (Fin a)) (j : ℕ) :
    let s := base N a b
    let F := Shape.tables (B.map (intEval s)) (U.map (intEval s)) E π
    (WeightedCSP.Factors.value F).toNat / s^j % s = (piece B U E.val π).coeff j := by
  intro s F
  rw [show WeightedCSP.Factors.value F = _ from Shape.value ..,← map_piece]
  exact coefficient_digit _ _ (piece_small B U hB hU E.val π) _

def tableBits (N a b : ℕ) := b+Nat.clog 2 (N+1)+N*digitBits N a b
theorem entry_bound (P : Square N (Polynomial ℕ)) {b : ℕ} (hP : Good P b) (i j) :
    |(P.map (intEval (base N a b))) i j| ≤ (2:ℤ)^tableBits N a b := by
  change |(((P i j).eval (base N a b) : ℕ):ℤ)| ≤ _
  rw [abs_of_nonneg (by positivity)]
  norm_cast
  let D := digitBits N a b
  have one : 1≤base N a b := Nat.one_le_two_pow
  have term (r : ℕ) (hr : r∈range (N+1)) :
      (P i j).coeff r*(base N a b)^r ≤ 2^b*(base N a b)^N :=
    Nat.mul_le_mul ((hP i j).2 r).le (Nat.pow_le_pow_right (by omega) (by simpa using hr))
  rw [eval_eq_sum_range' (n:=N+1) (by have := (hP i j).1; omega)]
  apply (sum_le_sum term).trans
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  calc _ ≤ 2^(Nat.clog 2 (N+1))*(2^b*(base N a b)^N) := Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
       _ = _ := by unfold base tableBits; rw [←pow_mul,←pow_add,←pow_add]; congr 1; ring

theorem polynomial_width {N a b k : ℕ} (hn : 2≤N) (hk : k≤N) (ha : a≤2*k) (hb : b≤3*k) :
    tableBits N a b ≤ (2*N)^6 := by
  have logle := Nat.clog_le_of_le_pow (Nat.le_of_lt (Nat.lt_two_pow_self (n:=N+1)))
  have l : Nat.clog 2 (N+1) ≤ 2*N := by omega
  have u : b ≤ 3*N := by omega
  have v : a ≤ 2*N := by omega
  unfold tableBits digitBits
  calc _ ≤ 3*N+2*N + N*(1+2*(2*N)*(3*N+2*(2*N))) := by gcongr
       _ ≤ _ := by
         have n3 : 1≤N^3 := Nat.one_le_pow _ _ (by omega)
         have n5 : 1≤N^5 := Nat.one_le_pow _ _ (by omega)
         nlinarith only [Nat.mul_le_mul_left (28*N^3) n3,Nat.mul_le_mul_left (6*N) n5]

end PermanentMod.Packing
