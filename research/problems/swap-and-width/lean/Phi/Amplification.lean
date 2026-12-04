import Phi.Restriction
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace SwapBound
open Matrix Finset
open scoped Kronecker TensorProduct

theorem kronecker_rank {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I I ℚ) (B : Matrix J J ℚ) : (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let a := Pi.basisFun ℚ I
  let b := Pi.basisFun ℚ J
  let f := A.toLin a a
  let g := B.toLin b b
  rw [Matrix.rank_eq_finrank_range_toLin _ (a.tensorProduct b) (a.tensorProduct b),
    Matrix.toLin_kronecker, Matrix.rank_eq_finrank_range_toLin A a a,
    Matrix.rank_eq_finrank_range_toLin B b b]
  let incl := TensorProduct.map (LinearMap.range f).subtype (LinearMap.range g).subtype
  let onto := TensorProduct.map f.rangeRestrict g.rangeRestrict
  have eqn : TensorProduct.map f g = incl.comp onto := by
    dsimp only [incl, onto]
    rw [← TensorProduct.map_comp]
    rfl
  have sur : Function.Surjective onto := TensorProduct.map_surjective (fun ⟨_,x,h⟩ => ⟨x, Subtype.ext h⟩) (fun ⟨_,x,h⟩ => ⟨x, Subtype.ext h⟩)
  have inj : Function.Injective incl := by
    let i := (LinearMap.range f).subtype
    let j := (LinearMap.range g).subtype
    obtain ⟨l, hl⟩ := i.exists_leftInverse_of_injective (LinearMap.range f).ker_subtype
    obtain ⟨k, hk⟩ := j.exists_leftInverse_of_injective (LinearMap.range g).ker_subtype
    have h : (TensorProduct.map l k).comp incl = LinearMap.id := by
      rw [show incl = TensorProduct.map i j from rfl, ← TensorProduct.map_comp, hl, hk, TensorProduct.map_id]
    exact Function.LeftInverse.injective (f := incl) (g := TensorProduct.map l k)
      (fun x => LinearMap.congr_fun h x)
  change Module.finrank ℚ (LinearMap.range (TensorProduct.map f g)) = _
  rw [eqn, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr sur),
    LinearMap.finrank_range_of_inj inj, Module.finrank_tensorProduct]


def pull {a b} (e : Fin a → Fin b) (A : Tensor b) : Tensor a :=
  fun x y u v => A (e x) (e y) (e u) (e v)

theorem pull_represents {a b m} (e : Fin a ↪ Fin b) {A : Fin m → Tensor b} (H : Represents A) :
    Represents (fun i => pull e (A i)) := by
  intro x y u v
  simpa [pull, swap] using H (e x) (e y) (e u) (e v)

theorem pull_ranks {a b} (e : Fin a → Fin b) (A : Tensor b) :
    (row (pull e A)).rank ≤ (row A).rank ∧ (col (pull e A)).rank ≤ (col A).rank :=
  ⟨(row A).rank_submatrix_le (Prod.map e e) (Prod.map e e),
   (col A).rank_submatrix_le (Prod.map e e) (Prod.map e e)⟩

def prodTensor {a b} (A : Tensor a) (B : Tensor b) : Tensor (a*b) := fun x y u v =>
  let e := (finProdFinEquiv (m := a) (n := b)).symm
  A (e x).1 (e y).1 (e u).1 (e v).1 * B (e x).2 (e y).2 (e u).2 (e v).2

def pairShuffle (a b : ℕ) : Pair (a*b) ≃ Pair a × Pair b :=
  (finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm).trans (Equiv.prodProdProdComm ..)

theorem prod_ranks {a b} (A : Tensor a) (B : Tensor b) :
    (row (prodTensor A B)).rank = (row A).rank * (row B).rank ∧
    (col (prodTensor A B)).rank = (col A).rank * (col B).rank := by
  constructor
  · change (((row A ⊗ₖ row B).submatrix (pairShuffle a b) (pairShuffle a b))).rank = _
    rw [rank_submatrix, kronecker_rank]
  · change (((col A ⊗ₖ col B).submatrix (pairShuffle a b) (pairShuffle a b))).rank = _
    rw [rank_submatrix, kronecker_rank]

theorem prod_swap (a b : ℕ) : prodTensor (swap a) (swap b) = swap (a*b) := by
  funext x y u v
  let e := (finProdFinEquiv (m := a) (n := b)).symm
  have eqv (i j : Fin (a*b)) : i=j ↔ (e i).1=(e j).1 ∧ (e i).2=(e j).2 :=
    e.injective.eq_iff.symm.trans Prod.ext_iff
  simp only [prodTensor, swap]
  change (if (e x).1 = _ ∧ (e y).1 = _ then _ else _) * (if (e x).2 = _ ∧ (e y).2 = _ then _ else _) = _
  simp only [eqv x v, eqv y u]
  split_ifs <;> simp_all [e]

def prodFamily {a b m n} (A : Fin m → Tensor a) (B : Fin n → Tensor b) :=
  fun i : Fin (m*n) => prodTensor (A (finProdFinEquiv.symm i).1) (B (finProdFinEquiv.symm i).2)

theorem prod_represents {a b m n} {A : Fin m → Tensor a} {B : Fin n → Tensor b}
    (H : Represents A) (G : Represents B) : Represents (prodFamily A B) := by
  intro x y u v
  rw [← prod_swap a b]
  unfold prodFamily prodTensor
  rw [Equiv.sum_comp finProdFinEquiv.symm
    (fun i : Fin m × Fin n => A i.1 _ _ _ _ * B i.2 _ _ _ _)]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, ← sum_mul]
  rw [H _ _ _ _, G _ _ _ _]

noncomputable def weight {q} (A : Tensor q) : ℝ := Real.sqrt ((row A).rank * ((col A).rank : ℝ))

theorem weight_prod {a b} (A : Tensor a) (B : Tensor b) :
    weight (prodTensor A B) = weight A * weight B := by
  unfold weight
  rw [(prod_ranks A B).1, (prod_ranks A B).2]
  push_cast
  rw [show ((row A).rank:ℝ) * (row B).rank * ((col A).rank * (col B).rank) =
      ((row A).rank * ((col A).rank:ℝ)) * ((row B).rank * ((col B).rank:ℝ)) by ring,
    Real.sqrt_mul (by positivity)]

theorem cost_prod {a b m n} (A : Fin m → Tensor a) (B : Fin n → Tensor b) :
    cost (prodFamily A B) = cost A * cost B := by
  change ∑ i, weight (prodFamily A B i) = (∑ i, weight (A i)) * ∑ j, weight (B j)
  simp only [prodFamily, weight_prod]
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun i : Fin m × Fin n => weight (A i.1) * weight (B i.2)),
    Fintype.sum_prod_type, sum_mul]
  simp only [mul_sum]

private def Costs (q : ℕ) := {z | ∃ (m : ℕ) (A : Fin m → Tensor q), Represents A ∧ cost A = z}

private theorem costs_nonempty (q : ℕ) : (Costs q).Nonempty := by
  exact ⟨_, 1, fun _ => swap q, fun _ _ _ _ => by simp, rfl⟩

private theorem costs_bdd (q : ℕ) : BddBelow (Costs q) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨_, A, _, rfl⟩
  exact sum_nonneg fun _ _ => Real.sqrt_nonneg _

private theorem inf_factor {S : Set ℝ} (ne : S.Nonempty) {x b : ℝ} (hb : 0 ≤ b)
    (H : ∀ y ∈ S, x ≤ y*b) : x ≤ sInf S * b := by
  rcases hb.eq_or_lt with h | h
  · obtain ⟨y,hy⟩ := ne
    simpa [← h] using H y hy
  · exact (div_le_iff₀ h).mp (le_csInf ne fun y hy => (div_le_iff₀ h).mpr (H y hy))

theorem phi_submultiplicative (a b : ℕ) : Phi (a*b) ≤ Phi a * Phi b := by
  have nn (q) : 0 ≤ Phi q := by
    apply le_csInf (costs_nonempty q)
    rintro _ ⟨_, A, _, rfl⟩
    exact sum_nonneg fun _ _ => Real.sqrt_nonneg _
  apply inf_factor (costs_nonempty a) (nn b)
  rintro _ ⟨_, A, H, rfl⟩
  rw [mul_comm (cost A) (Phi b)]
  apply inf_factor (costs_nonempty b) (sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  rintro _ ⟨_, B, G, rfl⟩
  change Phi (a*b) ≤ cost B * cost A
  rw [mul_comm (cost B) (cost A), ← cost_prod]
  exact csInf_le (costs_bdd _) ⟨_, _, prod_represents H G, rfl⟩

theorem phi_mono {a b} (h : a ≤ b) : Phi a ≤ Phi b := by
  apply le_csInf (costs_nonempty b)
  rintro _ ⟨m,A,H,rfl⟩
  let e := Fin.castLEEmb h
  apply (csInf_le (costs_bdd a) ⟨m, fun i => pull e (A i), pull_represents e H, rfl⟩).trans
  apply sum_le_sum
  intro i _
  obtain ⟨hr,hc⟩ := pull_ranks e (A i)
  exact Real.sqrt_le_sqrt (mul_le_mul (by exact_mod_cast hr) (by exact_mod_cast hc)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end SwapBound
