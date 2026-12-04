import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! Fourier pinning of the independent-set constraint over a ring containing
a primitive eighth root. Only the univariate activity is interpolated. -/
namespace QLineFourier
open Finset Polynomial
open Classical
noncomputable section
variable {R : Type*} [CommRing R]
abbrev BitPair := Bool × Bool
abbrev Local := Bool × (Fin 4 → BitPair)

def character (a b : Bool) : R := if a && b then -1 else 1
def fee (j : Fin 4) : ℕ := if j=3 then 1 else 7
def parity (x y z : Bool) : Fin 4 → Bool :=
  ![xor x y, xor x z, xor y z, xor (xor x y) z]

def degreeAt (x y : Bool) (l : Local) : ℕ :=
  x.toNat + y.toNat + l.1.toNat + ∑ j, fee j * (l.2 j).1.toNat
def signAt (x y : Bool) (l : Local) : R :=
  ∏ j, character (l.2 j).2 (xor (l.2 j).1 (parity x y l.1 j))

theorem degreeAt_le (x y : Bool) (l : Local) : degreeAt x y l ≤ 25 := by
  have bit (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  unfold degreeAt
  rw [Fin.sum_univ_four]
  simp [fee]
  have := bit (l.2 0).1
  have := bit (l.2 1).1
  have := bit (l.2 2).1
  have := bit (l.2 3).1
  have := bit x
  have := bit y
  have := bit l.1
  omega

private theorem charSum (t : R) (a : ℕ) (p : Bool) :
    (∑ b : BitPair, character b.2 (xor b.1 p) * t^(a*b.1.toNat)) =
      2*t^(a*p.toNat) := by
  rw [Fintype.sum_prod_type]
  cases p <;> simp [character] <;> ring

private theorem signedPower (t : R) (x y z : Bool) :
    (∑ f : Fin 4 → BitPair, signAt x y (z,f) * t ^ degreeAt x y (z,f)) =
      16*t^(x.toNat+y.toNat+z.toNat+∑ j, fee j*(parity x y z j).toNat) := by
  let a := x.toNat+y.toNat+z.toNat
  calc
    _ = t^a * ∑ f : Fin 4 → BitPair, ∏ j,
        (character (f j).2 (xor (f j).1 (parity x y z j)) * t^(fee j*(f j).1.toNat)) := by
          rw [mul_sum]; apply sum_congr rfl; intro f _
          simp only [degreeAt, signAt, pow_add, ← Finset.prod_pow_eq_pow_sum, prod_mul_distrib, a]
          ring
    _ = t^a * ∏ j, (2*t^(fee j*(parity x y z j).toNat)) := by
          congr 1
          rw [← Fintype.prod_sum (fun (j : Fin 4) (b : BitPair) => character b.2 (xor b.1 (parity x y z j)) * t^(fee j*b.1.toNat))]
          exact prod_congr rfl fun j _ => charSum t (fee j) (parity x y z j)
    _ = _ := by
          simp [prod_mul_distrib,pow_add,← Finset.prod_pow_eq_pow_sum,a]
          ring

private theorem phase (t : R) (ht : t^4 = -1) (x y z : Bool) :
    t^(x.toNat+y.toNat+z.toNat+∑ j, fee j*(parity x y z j).toNat) =
      if x && y && z then -1 else 1 := by
  have t8 : t^8=1 := by rw [show (8:ℕ)=4*2 by decide,pow_mul,ht]; ring
  let e := x.toNat+y.toNat+z.toNat+∑ j, fee j*(parity x y z j).toNat
  have mod8 : e % 8 = if x && y && z then 4 else 0 := by
    cases x <;> cases y <;> cases z <;> decide
  have hpow : t^e = t^(e%8) := by
    conv_lhs => rw [←Nat.mod_add_div e 8, pow_add,pow_mul,t8,one_pow,mul_one]
  change t^e=_
  rw [hpow,mod8]
  split <;> simp_all

/-- One physical edge has one auxiliary cubic bit and four Fourier pins. -/
theorem edge_filter (t : R) (ht : t^4= -1) (x y : Bool) :
    (∑ l : Local, signAt x y l * t^(degreeAt x y l)) =
      if x && y then 0 else 32 := by
  rw [Fintype.sum_prod_type]
  simp_rw [signedPower,phase t ht]
  cases x <;> cases y <;> norm_num [Fintype.sum_bool]

variable {V E : Type*} [Fintype V] [Fintype E]
def independentCount (u v : E → V) : ℕ :=
  (univ.filter (fun x : V → Bool => ∀ e, !(x (u e) && x (v e))=true)).card

def spinPoly (u v : E → V) : R[X] :=
  ∑ x : V → Bool, ∑ l : E → Local,
    C (∏ e, signAt (x (u e)) (x (v e)) (l e)) * X^(∑ e, degreeAt (x (u e)) (x (v e)) (l e))

theorem spinPoly_degree (u v : E → V) :
    (spinPoly (R:=R) u v).natDegree ≤ 25*Fintype.card E := by
  unfold spinPoly
  apply natDegree_sum_le_of_forall_le
  intro x _
  apply natDegree_sum_le_of_forall_le
  intro l _
  apply (natDegree_C_mul_X_pow_le _ _).trans
  calc
    _ ≤ ∑ _e : E, 25 := sum_le_sum fun e _ => degreeAt_le _ _ _
    _ = _ := by simp [Nat.mul_comm]

theorem spinPoly_recovery (u v : E → V) (t : R) (ht : t^4= -1) :
    (spinPoly u v).eval t = (32:R)^Fintype.card E * independentCount u v := by
  classical
  simp only [spinPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  simp only [← Finset.prod_pow_eq_pow_sum, ←prod_mul_distrib]
  have reduce (x : V → Bool) :
      (∑ l : E → Local, ∏ e, signAt (x (u e)) (x (v e)) (l e) * t ^ degreeAt (x (u e)) (x (v e)) (l e))
        = ∏ e, (if x (u e) && x (v e) then (0:R) else 32) := by
    rw [←Fintype.prod_sum (fun e (l : Local) => signAt (x (u e)) (x (v e)) l * t^degreeAt (x (u e)) (x (v e)) l)]
    exact prod_congr rfl fun e _ => edge_filter _ ht _ _
  simp_rw [reduce]
  have count (x : V → Bool) :
      (∏ e, (if x (u e) && x (v e) then (0:R) else 32)) =
        if (∀ e, !(x (u e) && x (v e))=true) then 32^Fintype.card E else 0 := by
    split_ifs with all
    · have h (e : E) : (x (u e) && x (v e)) = false := by
        have ae := all e
        cases h : (x (u e) && x (v e)) <;> simp_all
      simp [h]
    · push Not at all
      obtain ⟨e, he⟩ := all
      apply prod_eq_zero (mem_univ e)
      simpa using (show (if x (u e) && x (v e) then (0:R) else 32)=0 by
        cases hh : (x (u e) && x (v e)) <;> simp_all)
  simp_rw [count]
  rw [←sum_filter]
  simp [independentCount,mul_comm]
end
end QLineFourier
