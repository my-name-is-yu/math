-- Row replacement proof adapted from r3-extension/PermanentMinor.lean (Mathlib only).
import Core.Cumulant
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace CumulantPins
open Finset Equiv Matrix

variable {N a : ℕ} {R : Type*} [CommRing R]
abbrev Square (N : ℕ) (R : Type*) := Matrix (Fin N) (Fin N) R

def term (A : Matrix (Fin N) (Fin N) R) (σ : Perm (Fin N)) := ∏ i, A i (σ i)
def signedSum (A : Matrix (Fin N) (Fin N) R) (p : Perm (Fin N) → Prop) [DecidablePred p] :=
  ∑ σ : Perm (Fin N), if p σ then ((σ.sign:ℤ):R)*term A σ else 0

def pick (x : Fin a → Fin N) : Matrix (Fin N) (Fin a) R :=
  (1 : Square N R).submatrix id x

def delta (B : Square N R) (x y : Fin a → Fin N) : Matrix (Fin a) (Fin N) R :=
  of fun i c => (if y i = c then B (x i) (y i) else 0) - B (x i) c

def masked (B : Square N R) (x y : Fin a → Fin N) : Square N R :=
  of fun r c => if ∀ i, x i=r → y i=c then B r c else 0

theorem masked_det (B : Square N R) (x y : Fin a → Fin N) :
    (masked B x y).det = signedSum B (fun σ => ∀ i, σ (x i)=y i) := by
  classical
  rw [← det_transpose, det_apply',signedSum]
  apply sum_congr rfl
  intro σ _
  simp only [transpose_apply]
  by_cases h : ∀ i, σ (x i)=y i
  · rw [if_pos h]
    congr 1
    unfold term
    apply prod_congr rfl; intro r _
    apply if_pos; rintro i rfl; exact (h i).symm
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    have hz : masked B x y (x i) (σ (x i))=0 := if_neg (fun hh => hi (hh i rfl).symm)
    rw [prod_eq_zero (mem_univ (x i)) hz,mul_zero]

theorem mask_update (B : Square N R) {x : Fin a → Fin N} (hx : Function.Injective x) (y : Fin a→Fin N) :
    masked B x y = B + pick x * delta B x y := by
  classical
  ext r c
  simp only [masked,of_apply,Matrix.add_apply,Matrix.mul_apply,pick,submatrix_apply,id_eq,Matrix.one_apply,
    ite_mul,one_mul,zero_mul]
  by_cases inX : ∃ i, x i=r
  · obtain ⟨i,rfl⟩ := inX
    simp only [hx.eq_iff,Finset.sum_ite_eq,mem_univ,if_true,forall_eq,delta,of_apply]
    split_ifs <;> simp_all
  · have no (i : Fin a) : r≠x i := fun e => inX ⟨i,e.symm⟩
    simp [no,fun i => Ne.symm (no i)]

theorem delta_mul (B U : Square N R) (hBU : B*U=1) (x y : Fin a→Fin N) (i : Fin a) (j : Fin N) :
    (delta B x y * U) i j = B (x i) (y i)*U (y i) j - (1 : Square N R) (x i) j := by
  have h := congrArg (fun M : Square N R => M (x i) j) hBU
  rw [←h]
  simp [delta,Matrix.mul_apply,sub_mul,sum_sub_distrib,ite_mul]

/-- Simultaneous row replacement and det(I+PQ)=det(I+QP). No ordering
of the selected indices and no injectivity of y are required. -/
theorem prescribed (B U : Square N R) (hBU : B*U=1)
    {x : Fin a→Fin N} (hx : Function.Injective x) (y : Fin a→Fin N) :
    signedSum B (fun σ => ∀ i, σ (x i)=y i) =
      B.det * (∏ i, B (x i) (y i)) * (U.submatrix y x).det := by
  classical
  let E : Matrix (Fin N) (Fin a) R := pick x
  let D := delta B x y
  have small : (1+ D*U*E) = diagonal (fun i => B (x i) (y i)) * U.submatrix y x := by
    have hh := Matrix.mul_submatrix_one (Equiv.refl (Fin N)) x (D*U)
    change D*U*E = (D*U).submatrix id x at hh
    rw [hh]
    ext i j
    simp [D,delta_mul B U hBU,Matrix.diagonal_mul,Matrix.one_apply,hx.eq_iff]
  have one : B.det*U.det=1 := by rw [←det_mul,hBU,det_one]
  rw [← masked_det,mask_update _ hx]
  change (B+E*D).det = _
  calc (B+E*D).det = B.det*((B+E*D)*U).det := by rw [det_mul, mul_left_comm,one,mul_one]
       _ = B.det*(1+(D*U)*E).det := by rw [add_mul,hBU,Matrix.mul_assoc,det_one_add_mul_comm]
       _ = _ := by rw [small,det_mul,det_diagonal,mul_assoc]

theorem duplicate_zero (U : Square N R) (x y : Fin a→Fin N)
    (h : ¬Function.Injective x ∨ ¬Function.Injective y) : (U.submatrix y x).det=0 := by
  rcases h with h|h
  · obtain ⟨i,j,hij,ne⟩ := Function.not_injective_iff.mp h
    exact det_zero_of_column_eq ne (fun k => by simp [submatrix_apply,hij])
  · obtain ⟨i,j,hij,ne⟩ := Function.not_injective_iff.mp h
    exact det_zero_of_row_eq ne (by funext k; simp [submatrix_apply,hij])

/-- A finite set of distinct cells may involve repeated rows. Its pinned moment still
equals one determinant, including incompatible prescriptions. -/
theorem moment (B U : Square N R) (hBU : B*U=1) (x y : Fin a → Fin N)
    (hxy : Function.Injective (fun i => (x i,y i))) :
    signedSum B (fun σ => ∀ i, σ (x i)=y i) =
      B.det * (diagonal (fun i => B (x i) (y i)) * U.submatrix y x).det := by
  classical
  rw [det_mul, det_diagonal, ← mul_assoc]
  by_cases hx : Function.Injective x
  · exact prescribed B U hBU hx y
  · rw [duplicate_zero U x y (Or.inl hx), mul_zero]
    obtain ⟨i,j,hij,ne⟩ := Function.not_injective_iff.mp hx
    have bad (σ : Perm (Fin N)) : ¬ ∀ l, σ (x l) = y l := by
      intro H
      exact ne (hxy (Prod.ext hij (by change y i = y j; rw [← H i, ← H j, hij])))
    simp [signedSum,bad]

end CumulantPins

namespace CumulantPins
open Matrix

/-- Connected four-pin determinant as a trace and a product of two cross-minors.
This polynomial identity works over any commutative ring, even for singular blocks. -/
theorem four_pin_trace {R : Type*} [CommRing R] (P Q S T : Matrix (Fin 2) (Fin 2) R) :
    (fromBlocks P Q S T).det - P.det*T.det =
      Q.det*S.det - (P.adjugate*Q*T.adjugate*S).trace := by
  let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 := (@finSumFinEquiv 2 2).symm
  let M : Matrix (Fin 4) (Fin 4) R :=
    !![P 0 0, P 0 1, Q 0 0, Q 0 1; P 1 0, P 1 1, Q 1 0, Q 1 1;
       S 0 0, S 0 1, T 0 0, T 0 1; S 1 0, S 1 1, T 1 0, T 1 1]
  have hm : (fromBlocks P Q S T).submatrix e e = M := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← det_submatrix_equiv_self e (fromBlocks P Q S T), hm, det_succ_row_zero]
  simp only [det_fin_three, det_fin_two, trace_fin_two, adjugate_fin_two,
    mul_apply, Fin.sum_univ_succ, submatrix_apply]
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h24 : (2 : Fin 4) ≠ 0 := by decide
  have hs2 : (2 : Fin 3).succ = 3 := rfl
  norm_num [M, h20, h24, hs2, Fin.succAbove, Fin.sum_univ_succ, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  simp (config := { decide := true }) [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  ring

end CumulantPins

namespace CumulantPins
open Finset Matrix Equiv

/-- Sum the pinned determinants over the possible images of distinct marked rows.
Every permutation occurs once in the fibre indexed by its own image vector. -/
theorem sum_pin_fibres {N a : ℕ} {R : Type*} [CommRing R] (B U : Square N R) (hBU : B*U=1)
    (x : Fin a → Fin N) (hx : Function.Injective x)
    (g : (Fin a → Fin N) → Prop) [DecidablePred g] :
    signedSum B (fun σ => g (fun i => σ (x i))) = B.det *
      ∑ y : Fin a → Fin N with g y, (diagonal (fun i => B (x i) (y i)) * U.submatrix y x).det := by
  classical
  rw [mul_sum]
  simp_rw [← moment B U hBU x _ (fun _ _ h => hx (congrArg Prod.fst h))]
  unfold signedSum
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  have eqv (y : Fin a → Fin N) : (∀ i, σ (x i) = y i) ↔ (fun i => σ (x i)) = y :=
    funext_iff.symm
  simp [eqv]

/-- A row-inversion event in the actual matrix cumulants, evaluated with the
inverse-matrix kernel. Only distinct marked rows have to be supplied. -/
theorem inversion_moment {N a : ℕ} (A U : Square N ℚ) (hAU : A*U=1) (hd : A.det ≠ 0)
    (x : Fin a → Fin N) (hx : Function.Injective x) (edges : Finset (Fin a × Fin a))
    (ho : ∀ e ∈ edges, x e.1 < x e.2) :
    Cumulant.eventMoment A (edges.image fun e => (x e.1,x e.2)) =
      ∑ y : Fin a → Fin N with (∀ e ∈ edges, y e.2 < y e.1),
        (diagonal (fun i => A (x i) (y i)) * U.submatrix y x).det := by
  classical
  let g (y : Fin a → Fin N) := ∀ e ∈ edges, y e.2 < y e.1
  have h (σ : Perm (Fin N)) : (edges.image fun e => (x e.1,x e.2)) ⊆ MarkedSign.invs σ ↔
      g (fun i => σ (x i)) := by
    simp only [image_subset_iff,MarkedSign.invs,mem_filter,mem_univ,true_and]
    exact ⟨fun h e he => (h e he).2, fun h e he => ⟨ho e he,h e he⟩⟩
  have hp : Cumulant.eventMoment A (edges.image fun e => (x e.1,x e.2)) =
      signedSum A (fun σ => g (fun i => σ (x i))) / A.det := by
    unfold Cumulant.eventMoment signedSum
    congr 1
    apply sum_congr rfl
    intro σ _
    simp [h,MarkedSign.sign_eq,term]
  rw [hp,sum_pin_fibres A U hAU x hx g]
  field_simp [hd]
  simp only [g]

end CumulantPins
