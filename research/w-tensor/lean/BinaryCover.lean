import BinaryNorm

open scoped BigOperators Polynomial Kronecker
open Polynomial Matrix

namespace WTensor.BinaryCover
noncomputable section
variable {K : Type*} [Field K] {R : Type*} [CommRing R]

/-- Multiplication by z on 1,z,...,z^n modulo the monic equation
    z^(n+1) = sum a_j z^j. -/
def shift {n : ℕ} (a : Fin (n+1) → R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  fun i => Fin.lastCases (a i) (fun j => if i = j.succ then 1 else 0)

/-- a_0 times the inverse shift, defined polynomially before localization. -/
def invNum {n : ℕ} (a : Fin (n+1) → R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  fun i => Fin.cases (Fin.lastCases 1 (fun k => -a k.succ) i)
    (fun j => if i=j.castSucc then a 0 else 0)

theorem shift_clear {n : ℕ} (a : Fin (n+1) → R) :
    shift a * invNum a = a 0 • (1 : Matrix (Fin (n+1)) (Fin (n+1)) R) := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_castSucc]
  refine Fin.cases ?_ (fun j => ?_) j
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp [shift,invNum,Matrix.one_apply,Fin.succ_ne_zero,eq_comm]
    · simp [shift,invNum,Matrix.one_apply,ite_mul,Fin.succ_ne_zero]
  · simp [shift,invNum,Matrix.one_apply,mul_ite,Fin.castSucc_ne_last,eq_comm]

theorem det_shift {n : ℕ} (a : Fin (n+1) → R) : (shift a).det = (-1)^n*a 0 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_castSucc]
  have sub : (shift a).submatrix Fin.succ Fin.castSucc = 1 := by
    ext i j
    simp [shift,Matrix.submatrix,Matrix.one_apply]
  simp [shift,sub,Fin.succ_ne_zero,eq_comm]

theorem invNum_bound {n : ℕ} (a : Fin (n+1) → K[X]) (h : ∀ j, (a j).natDegree ≤ 1) :
    Bounded (invNum a) 1 := by
  intro i j
  refine Fin.cases ?_ (fun j => ?_) j
  · refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [invNum,h]
  · by_cases q : i=j.castSucc <;> simp [invNum,q,h]

/-- Powers clear without assuming commutativity of matrix multiplication. -/
theorem clear_powers {J : Type*} [Fintype J] [DecidableEq J] {A B : Matrix J J R}
    {s : R} (h : A*B=s • 1) (n : ℕ) : A^n * B^n = s^n • 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ A,pow_succ' B,← Matrix.mul_assoc (A^n*A) B,Matrix.mul_assoc (A^n) A B,h,
      Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,ih,smul_smul,pow_succ']

/-- One monic pencil and its denominator z^delta. Coefficients a_j are affine
    in t and a_0 has degree one. The numerator polynomial L is arbitrary through
    degree delta. -/
def NormData.fromPencil {n : ℕ} (a : Fin (n+1) → K[X]) (ha : ∀ j, (a j).natDegree ≤ 1)
    (h0 : (a 0).natDegree=1) (δ : ℕ) (L : Fin (δ+1) → K) : NormData K (Fin (n+1)) := by
  classical
  let Z := shift a
  let V := invNum a
  let s := a 0
  have sn : s ≠ 0 := by intro h; simp [s] at h; simp [h] at h0
  have zn : Z.det ≠ 0 := by rw [show Z=shift a from rfl,det_shift]; exact mul_ne_zero (pow_ne_zero _ (by simp)) sn
  refine {
    numerator := ∑ j, (C (L j) : K[X]) • Z^j.val
    pole := Z^δ
    regularPart := ∑ j, (C (L j) * s^j.val) • V^(δ-j.val)
    denom := s^δ
    denom_ne := pow_ne_zero _ sn
    det_ne := by rw [Matrix.det_pow]; exact pow_ne_zero _ zn
    regular := ?_
    clear := ?_
  }
  · intro i j
    rw [Matrix.sum_apply,natDegree_pow,h0,Nat.mul_one]
    apply natDegree_sum_le_of_forall_le
    intro k _
    have hV := bounded_pow (invNum_bound a ha) (δ-k.val)
    have coef := natDegree_C_mul_le (L k) (s^k.val)
    have bound := bounded_smul (C (L k)*s^k.val) hV i j
    rw [natDegree_pow,h0,Nat.mul_one] at coef
    simp only [Nat.mul_one] at bound
    exact bound.trans (by omega)
  · rw [Finset.smul_sum,Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have eqd : j.val+(δ-j.val)=δ := by omega
    have z : Z^δ*V^(δ-j.val)=s^(δ-j.val) • Z^j.val := by
      conv_lhs => lhs; rw [← eqd,pow_add]
      rw [Matrix.mul_assoc,clear_powers (shift_clear a),Matrix.mul_smul,Matrix.mul_one]
    rw [Matrix.mul_smul,z,smul_smul,smul_smul]
    congr 1
    rw [mul_assoc,←pow_add,eqd,mul_comm]

theorem NormData.fromPencil_poles {n : ℕ} (a : Fin (n+1) → K[X]) (ha : ∀ j, (a j).natDegree ≤ 1)
    (h0 : (a 0).natDegree=1) (δ : ℕ) (L : Fin (δ+1) → K) :
    (fromPencil a ha h0 δ L).pole.det.natDegree = δ := by
  change ((shift a)^δ).det.natDegree = δ
  rw [Matrix.det_pow,natDegree_pow,det_shift]
  have ne : a 0 ≠ 0 := fun z => by simp [z] at h0
  rw [natDegree_mul (pow_ne_zero _ (by simp)) ne,natDegree_pow,h0]
  simp

/-- Affine charts place a zero of the point-map denominator at infinity and
    the zero of the chosen pole factor at z=0. Thus a_0 genuinely varies in t. -/
structure Pencil (K : Type*) [Field K] where
  n : ℕ
  excess : ℕ
  a : Fin (n+1) → K[X]
  affine : ∀ j, (a j).natDegree ≤ 1
  varying : (a 0).natDegree = 1
  L : Fin (excess+1) → K

def Pencil.dim (p : Pencil K) := p.n+1
def Pencil.block (p : Pencil K) := NormData.fromPencil p.a p.affine p.varying p.excess p.L

def Fiber : List (Pencil K) → Type
  | [] => Unit
  | p::ps => Fin p.dim × Fiber ps

instance fiberFinite : (ps : List (Pencil K)) → Fintype (Fiber ps)
  | [] => inferInstanceAs (Fintype Unit)
  | p::ps => letI := fiberFinite ps; inferInstanceAs (Fintype (Fin p.dim × Fiber ps))

instance fiberEq : (ps : List (Pencil K)) → DecidableEq (Fiber ps)
  | [] => inferInstanceAs (DecidableEq Unit)
  | p::ps => letI := fiberEq ps; inferInstanceAs (DecidableEq (Fin p.dim × Fiber ps))

def dimension (ps : List (Pencil K)) := (ps.map Pencil.dim).prod

theorem card_fiber (ps : List (Pencil K)) : Fintype.card (Fiber ps)=dimension ps := by
  induction ps with
  | nil => exact Fintype.card_unit
  | cons p ps ih =>
    change Fintype.card (Fin p.dim × Fiber ps)=p.dim*dimension ps
    rw [Fintype.card_prod,Fintype.card_fin,ih]

/-- Tensor product of the actual polynomial multiplication matrices on the
    Cartesian monomial basis. Repetition of an input pencil is permitted. -/
def family : (ps : List (Pencil K)) → NormData K (Fiber ps)
  | [] => {
      numerator := 1
      pole := 1
      regularPart := 1
      denom := 1
      denom_ne := one_ne_zero
      det_ne := by simp
      regular := by intro i j; simp [Matrix.one_apply]; split <;> simp
      clear := by simp }
  | p::ps => p.block.tensor (family ps)

theorem dim_dvd_dimension (ps : List (Pencil K)) {p : Pencil K} (h : p ∈ ps) :
    p.dim ∣ dimension ps :=
  List.dvd_prod (List.mem_map_of_mem h)

theorem family_poles (ps : List (Pencil K)) :
    (family ps).pole.det.natDegree =
      (ps.map (fun p => p.excess * (dimension ps / p.dim))).sum := by
  induction ps with
  | nil => simp [family]
  | cons p ps ih =>
    change (p.block.tensor (family ps)).pole.det.natDegree = _
    rw [NormData.tensor_poles,card_fiber,Fintype.card_fin,ih]
    have pp := NormData.fromPencil_poles p.a p.affine p.varying p.excess p.L
    change p.block.pole.det.natDegree=p.excess at pp
    rw [pp,List.map_cons,List.sum_cons]
    have dim : dimension (p::ps) = p.dim*dimension ps := rfl
    have pos : 0 < p.dim := Nat.succ_pos _
    rw [dim,Nat.mul_div_cancel_left _ pos,Nat.mul_comm (dimension ps)]
    congr 1
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro q hq
    change p.dim * _ = _
    rw [Nat.mul_div_assoc _ (dim_dvd_dimension ps hq)]
    ring

/-- Degree in the common base coordinate, counting multiplicity. This norm
    does not require distinct base values for the ordered tuples. -/
theorem projected_norm_degree (ps : List (Pencil K)) {e : K} (he : e ≠ 0) :
    (family ps).eliminant e ≠ 0 ∧ ((family ps).eliminant e).natDegree =
      dimension ps + (ps.map (fun p => p.excess*(dimension ps/p.dim))).sum := by
  simpa only [card_fiber,family_poles] using (family ps).eliminant_degree he

#print axioms shift_clear
#print axioms projected_norm_degree

end
end WTensor.BinaryCover
