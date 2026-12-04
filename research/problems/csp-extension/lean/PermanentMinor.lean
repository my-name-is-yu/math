import PermanentInversions
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace PermanentMod
open Finset Equiv Matrix

variable {N a : ℕ} {R : Type*} [CommRing R]
abbrev Square (N : ℕ) (R : Type*) := Matrix (Fin N) (Fin N) R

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

theorem extend_all (B U : Square N R) (hBU : B*U=1) (weight : (Fin a→Fin N)→(Fin a→Fin N)→R) :
    (∑ x : Fin a→Fin N with Function.Injective x, ∑ y : Fin a→Fin N with Function.Injective y,
      weight x y*signedSum B (fun σ => ∀ i, σ (x i)=y i)) =
    ∑ x : Fin a→Fin N, ∑ y : Fin a→Fin N,
      weight x y*(B.det*(∏ i, B (x i) (y i))*(U.submatrix y x).det) := by
  classical
  simp only [Finset.sum_filter]
  apply sum_congr rfl; intro x _
  by_cases hx : Function.Injective x
  · rw [if_pos hx]; apply sum_congr rfl; intro y _
    by_cases hy : Function.Injective y
    · rw [if_pos hy,prescribed B U hBU hx y]
    · simp [hy,duplicate_zero U x y (Or.inr hy)]
  · simp [hx,fun y => duplicate_zero U x y (Or.inl hx)]

end PermanentMod
