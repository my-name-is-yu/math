import Laplacian
import Mathlib

/-! Deterministic recovery for a fixed weighted adjacency matrix. -/
namespace B5.Padding
open Polynomial Matrix Finset
open scoped BigOperators Polynomial
noncomputable section
variable {K V I : Type*} [Field K] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- Polynomial degree is paid once per possibly modified row. -/
theorem hc_degree (B : Matrix V V K[X]) (r : V) (rows : Finset V)
    (h : ∀ i j, (B i j).natDegree ≤ if i ∈ rows then 1 else 0) :
    (Laplacian.weightedHC B r).natDegree ≤ rows.card := by
  classical
  unfold Laplacian.weightedHC
  apply natDegree_sum_le_of_forall_le
  intro s _
  split
  · refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ i : V, (if i ∈ rows then 1 else 0 : ℕ) := sum_le_sum fun i _ => h i (s i)
      _ = _ := by simp
  · simp

theorem hc_eval (B : Matrix V V K[X]) (r : V) (t : K) :
    (Laplacian.weightedHC B r).eval t = Laplacian.weightedHC (B.map (evalRingHom t)) r := by
  classical
  change (evalRingHom t) _ = _
  simp only [Laplacian.weightedHC, map_sum]
  apply sum_congr rfl
  intro s _
  split <;> simp

/-- At least m+1 invertible samples among any 2m+1 points, for adding tI to
a crossing minor D. This is the characteristic-polynomial root bound for -D. -/
theorem good_samples [DecidableEq K] (D : Matrix I I K) (samples : Finset K)
    (hs : 2 * Fintype.card I + 1 ≤ samples.card) :
    Fintype.card I < (samples.filter (fun t => (Matrix.scalar I t + D).det ≠ 0)).card := by
  classical
  let p := (-D).charpoly
  let bad := samples.filter (fun t => (Matrix.scalar I t + D).det = 0)
  have hbad : bad.val ⊆ p.roots := by
    intro t ht
    apply (Polynomial.mem_roots ((-D).charpoly_monic.ne_zero)).2
    have ht' : t ∈ bad := ht
    simpa [p, Polynomial.IsRoot, Matrix.eval_charpoly] using (Finset.mem_filter.mp ht').2
  have bound := Polynomial.card_le_degree_of_subset_roots hbad
  have hd : p.natDegree = Fintype.card I := Matrix.charpoly_natDegree_eq_dim _
  have part := samples.card_filter_add_card_filter_not (fun t => (Matrix.scalar I t + D).det = 0)
  change bad.card + _ = _ at part
  have aux : Fintype.card I < (samples.filter (fun a => ¬ ((Matrix.scalar I a + D).det = 0))).card := by
    omega
  exact aux

theorem recover_zero [DecidableEq K] (B : Matrix V V K[X]) (r : V) (rows : Finset V) (good : Finset K)
    (h : ∀ i j, (B i j).natDegree ≤ if i ∈ rows then 1 else 0)
    (hg : rows.card < good.card) :
    Laplacian.weightedHC (B.map (evalRingHom 0)) r =
      (Lagrange.interpolate good id
        (fun t => Laplacian.weightedHC (B.map (evalRingHom t)) r)).eval 0 := by
  classical
  have hd : (Laplacian.weightedHC B r).degree < good.card :=
    (degree_le_natDegree).trans_lt (WithBot.coe_lt_coe.mpr ((hc_degree B r rows h).trans_lt hg))
  have he := Lagrange.eq_interpolate (v := id) (f := Laplacian.weightedHC B r)
    (s := good) (Set.injOn_id _) hd
  rw [← hc_eval B r 0]
  conv_lhs => rw [he]
  simp only [id_eq, hc_eval]

/-- Add a single indeterminate on the diagonal of the chosen crossing minor. -/
def perturb (A : Matrix V V K) (src dst : I ↪ V) (i j : V) : K[X] :=
  if ∃ a, src a = i ∧ dst a = j then C (A i j) + X else C (A i j)

omit [Fintype V] [DecidableEq I] in
theorem perturb_degree (A : Matrix V V K) (src dst : I ↪ V) (i j : V) :
    (perturb A src dst i j).natDegree ≤ if i ∈ univ.image src then 1 else 0 := by
  classical
  unfold perturb
  split
  · rename_i h
    obtain ⟨a, ha, _⟩ := h
    have hi : i ∈ univ.image src := mem_image.mpr ⟨a, mem_univ _, ha⟩
    rw [if_pos hi]
    exact (natDegree_add_le _ _).trans (by simp)
  · simp

omit [Fintype V] [DecidableEq I] in
theorem perturb_at_zero (A : Matrix V V K) (src dst : I ↪ V) :
    (Matrix.of (perturb A src dst)).map (evalRingHom 0) = A := by
  ext i j
  simp only [Matrix.map_apply, Matrix.of_apply, perturb]
  split <;> simp

omit [Fintype V] in
theorem perturb_minor (A : Matrix V V K) (src dst : I ↪ V) (t : K) :
    (((Matrix.of (perturb A src dst)).map (evalRingHom t)).submatrix src dst) =
      Matrix.scalar I t + A.submatrix src dst := by
  ext a b
  have h : (∃ z, src z = src a ∧ dst z = dst b) ↔ a = b := by
    constructor
    · rintro ⟨z, hz, hz'⟩
      exact (src.injective hz).symm.trans (dst.injective hz')
    · rintro rfl
      exact ⟨a, rfl, rfl⟩
  simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply, perturb, h,
    Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  split <;> simp [add_comm]

/-- On every graph, each value used in this interpolation has a nonsingular
crossing minor. Neither this formula nor the prescribed pairs require a matching. -/
theorem fixed_weight_recovery [DecidableEq K] (A : Matrix V V K) (r : V)
    (src dst : I ↪ V) (samples : Finset K) (hs : 2 * Fintype.card I + 1 ≤ samples.card) :
    let B := Matrix.of (perturb A src dst)
    let good := samples.filter fun t => ((B.map (evalRingHom t)).submatrix src dst).det ≠ 0
    Fintype.card I < good.card ∧
    Laplacian.weightedHC A r =
      (Lagrange.interpolate good id (fun t => Laplacian.weightedHC (B.map (evalRingHom t)) r)).eval 0 := by
  classical
  dsimp only
  simp_rw [perturb_minor]
  have g := good_samples (A.submatrix src dst) samples hs
  refine ⟨g, ?_⟩
  have hc : (univ.image src).card = Fintype.card I := (Finset.card_image_of_injective _ src.injective).trans Finset.card_univ
  have hz := recover_zero (Matrix.of (perturb A src dst)) r (univ.image src) _
    (perturb_degree A src dst) (hc.trans_lt g)
  simpa only [perturb_at_zero] using hz

#print axioms fixed_weight_recovery
#print axioms hc_degree
#print axioms good_samples
#print axioms recover_zero
end
end B5.Padding
