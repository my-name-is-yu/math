import OrdinaryRank
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.IsAlgClosed.Basic

open scoped BigOperators Polynomial
open Polynomial

namespace WTensor

/-- The top coefficient of the monic remainder is defined on multiple-root fibers too. -/
noncomputable def fiberCoefficient {R : Type*} [CommRing R] (n : ℕ) (p f : R[X]) : R :=
  (f %ₘ p).coeff (n-1)

/-- Coefficient extraction commutes with base change even when roots collide. -/
theorem fiberCoefficient_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (n : ℕ) (p f : R[X]) (hp : p.Monic) :
    φ (fiberCoefficient n p f) = fiberCoefficient n (p.map φ) (f.map φ) := by
  simp only [fiberCoefficient, ← coeff_map, map_modByMonic φ hp]

/-- On a simple fiber the same functional has the residue weights 1/p'(x). -/
theorem fiberCoefficient_nodes {K ι : Type*} [Field K] [DecidableEq ι]
    (s : Finset ι) (v : ι → K) (hv : Set.InjOn v s) (f : K[X]) :
    fiberCoefficient s.card (Lagrange.nodal s v) f =
      ∑ i ∈ s, f.eval (v i) / (Lagrange.nodal s v).derivative.eval (v i) := by
  let p := Lagrange.nodal s v
  have hp : p.Monic := Lagrange.nodal_monic
  have hdeg : (f %ₘ p).degree < s.card := by
    simpa [p, Lagrange.degree_nodal] using degree_modByMonic_lt f hp
  have hinter := Lagrange.eq_interpolate (f := f %ₘ p) hv hdeg
  unfold fiberCoefficient
  change (f %ₘ p).coeff _ = _
  rw [hinter, Lagrange.interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C, finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Lagrange.nodal_erase_eq_nodal_div hi, coeff_mul_C, coeff_C_mul]
  have hcoeff : (Lagrange.nodal (s.erase i) v).coeff (s.card-1) = 1 := by
    rw [← Finset.card_erase_of_mem hi, ← Lagrange.natDegree_nodal (s := s.erase i) (v := v)]
    exact Lagrange.nodal_monic
  have hroot : p.eval (v i) = 0 := Lagrange.eval_nodal_at_node hi
  have hev : (f %ₘ p).eval (v i) = f.eval (v i) := by
    simpa using (eval₂_modByMonic_eq_self_of_root (f := RingHom.id K) (p := f)
      (by exact hp) (by simpa using hroot))
  rw [hcoeff, mul_one, hev, Lagrange.nodalWeight_eq_eval_nodal_derative hi, div_eq_mul_inv,
    mul_comm]

/-- Arbitrary linear maps after grouping disjoint slots preserve an ordinary
    decomposition's length. Each input factor can vary with its own slot. -/
theorem ordinaryDecomposition_groupMap {K B : Type*} [Field K] [Fintype B] [DecidableEq B]
    {Slot : B → Type*} [∀ b, Fintype (Slot b)] [∀ b, DecidableEq (Slot b)]
    {V : (b : B) → Slot b → Type*} [∀ b i, Fintype (V b i)]
    {Out : B → Type*} {r : ℕ}
    {T : OrdinaryTensor K (fun s : Sigma Slot => V s.1 s.2)}
    (hT : HasOrdinaryDecomposition T r)
    (M : ∀ b, Out b → (∀ i, V b i) → K) :
    HasOrdinaryDecomposition (Basis := Out) (fun p =>
      ∑ x : ∀ b i, V b i, (∏ b, M b (p b) (x b)) * T (fun s => x s.1 s.2)) r := by
  classical
  obtain ⟨f,hf⟩ := hT
  refine ⟨fun s b y => ∑ x : ∀ i, V b i, M b y x * ∏ i, f s ⟨b,i⟩ (x i), ?_⟩
  intro p
  simp only [hf, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.prod_mul_distrib, Fintype.prod_sigma]

/-- A monomial test detects each nonzero remainder, including for a nonsquarefree modulus. -/
theorem fiberCoefficient_detects {K : Type*} [Field K] (p f : K[X]) (hp : p.Monic)
    (hf : f ≠ 0) (hlt : f.natDegree < p.natDegree) :
    ∃ j < p.natDegree, fiberCoefficient p.natDegree p (f * X^j) ≠ 0 := by
  let j := p.natDegree - 1 - f.natDegree
  have hj : f.natDegree + j = p.natDegree - 1 := by dsimp [j]; omega
  refine ⟨j, by omega, ?_⟩
  have hn : (f * X^j).natDegree = f.natDegree + j := natDegree_mul_X_pow j hf
  have hd : (f * X^j).degree < p.degree := by
    rw [degree_eq_natDegree (mul_ne_zero hf (pow_ne_zero _ X_ne_zero)),
      degree_eq_natDegree hp.ne_zero]
    exact_mod_cast (show (f * X^j).natDegree < p.natDegree by omega)
  rw [fiberCoefficient, (modByMonic_eq_self_iff hp).mpr hd, ← hj, coeff_mul_X_pow]
  exact leadingCoeff_ne_zero.mpr hf

/-- One scalar works for the entire family of monic equations and any specified
    extra open condition. U,V give cleared generic separability certificates. -/
theorem common_simple_fibers {K I : Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I]
    (p u v : I → K[X][X]) (d : I → K[X]) (avoid : K[X])
    (havoid : avoid ≠ 0) (hp : ∀ i, (p i).Monic) (hd : ∀ i, d i ≠ 0)
    (hbez : ∀ i, u i * p i + v i * (p i).derivative = C (d i)) :
    ∃ t : K, avoid.eval t ≠ 0 ∧ ∀ i,
      Fintype.card (((p i).map (evalRingHom t)).rootSet K) = (p i).natDegree := by
  classical
  let bad := avoid * ∏ i, d i
  have hn : bad ≠ 0 := mul_ne_zero havoid (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
  have hx : ∃ t : K, bad.eval t ≠ 0 := by
    by_contra! hall
    exact hn (Polynomial.funext (by simpa using hall))
  obtain ⟨t,ht⟩ := hx
  simp only [bad, eval_mul, eval_prod, ne_eq, mul_eq_zero, not_or] at ht
  refine ⟨t, ht.1, fun i => ?_⟩
  let φ := evalRingHom t
  have hb := congrArg (Polynomial.map φ) (hbez i)
  have hd' : (d i).eval t ≠ 0 := (Finset.prod_ne_zero_iff.mp ht.2) i (Finset.mem_univ i)
  have hsep : ((p i).map φ).Separable := by
    rw [separable_def']
    refine ⟨C ((d i).eval t)⁻¹ * (u i).map φ, C ((d i).eval t)⁻¹ * (v i).map φ, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C] at hb
    rw [derivative_map, mul_assoc, mul_assoc, ← mul_add, hb, ← C_mul]
    simp [φ, hd']
  rw [card_rootSet_eq_natDegree hsep (IsAlgClosed.splits_domain _), (hp i).natDegree_map]

/-- Equality in the length bound identifies the full kernel of the contraction
    with the sections vanishing on the candidate scheme. -/
theorem kernel_of_full_contraction {K X V Y : Type*} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup V] [Module K V]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K V] [FiniteDimensional K Y]
    (E : X →ₗ[K] V) (H : V →ₗ[K] Y) (heq : Module.finrank K V = Module.finrank K Y)
    (hs : Function.Surjective (H.comp E)) : LinearMap.ker (H.comp E) = LinearMap.ker E := by
  have hsur : Function.Surjective H := fun y => by
    obtain ⟨x,hx⟩ := hs y
    exact ⟨E x,hx⟩
  have hinj : Function.Injective H :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hsur
  ext x
  change H (E x) = 0 ↔ E x = 0
  rw [← H.map_zero, hinj.eq_iff]

/-- Rational residue summation on the parameter line. At a shared time one
    supplies the sum of the local sheet residues as the coefficient of the pole. -/
theorem proper_fraction_at_zero {K ι : Type*} [Field K] [DecidableEq ι]
    (s : Finset ι) (v : ι → K) (hv : Set.InjOn v s) (hz : ∀ i ∈ s, 0 ≠ v i)
    (f : K[X]) (hf : f.degree < s.card) :
    f.eval 0 / (Lagrange.nodal s v).eval 0 =
      -(∑ i ∈ s, f.eval (v i) / ((Lagrange.nodal s v).derivative.eval (v i) * v i)) := by
  have h := Lagrange.eval_interpolate_not_at_node (fun i => f.eval (v i)) hz
  rw [← Lagrange.eq_interpolate hv hf] at h
  apply (div_eq_iff (Lagrange.eval_nodal_not_at_node hz)).mpr
  rw [h, mul_comm _ ((Lagrange.nodal s v).eval 0), ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Lagrange.nodalWeight_eq_eval_nodal_derative hi]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

/-- The polynomial identity behind cancellation of two distinct hinge tests.
    Apply it inside the commutative algebra generated by the companion. -/
theorem distinct_hinge_minors {R I : Type*} [CommRing R] [DecidableEq I]
    (s : Finset I) (h : I → R) (n : R) {a b : I} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    (∏ i ∈ s, h i) * (n^2 * ∏ i ∈ (s.erase a).erase b, h i) =
    (n * ∏ i ∈ s.erase a, h i) * (n * ∏ i ∈ s.erase b, h i) := by
  have hba : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm,hb⟩
  have hab' : a ∈ s.erase b := Finset.mem_erase.mpr ⟨hab,ha⟩
  have e := (Finset.mul_prod_erase (s.erase b) h hab').symm
  have herase : (s.erase b).erase a = (s.erase a).erase b := by
    ext i
    simp only [Finset.mem_erase]
    tauto
  rw [herase] at e
  rw [← Finset.mul_prod_erase s h ha, e, ← Finset.mul_prod_erase (s.erase a) h hba]
  ring


/-- Tensor-product interpolation on a split simple fiber. Any element of the
    tensor product algebra is a finite sum of these separated polynomials. -/
theorem simple_product_fiber {K I A : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype A]
    {J : I → Type*} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (z : (i : I) → J i → K) (hz : ∀ i, Function.Injective (z i))
    (P : A → I → K[X]) (w : A → K) :
    let p := fun i => Lagrange.nodal Finset.univ (z i)
    (∑ a, w a * ∏ i, fiberCoefficient (Fintype.card (J i)) (p i) (P a i)) =
      ∑ node : ∀ i, J i, (∑ a, w a * ∏ i, (P a i).eval (z i (node i))) /
        ∏ i, (p i).derivative.eval (z i (node i)) := by
  classical
  dsimp only
  have h (a : A) (i : I) := fiberCoefficient_nodes Finset.univ (z i) (hz i).injOn (P a i)
  simp only [Finset.card_univ] at h
  simp_rw [h, Fintype.prod_sum, Finset.mul_sum, Finset.prod_div_distrib]
  simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Given proper rational functions for the entries and their local residues,
    partial fractions produce an ordinary decomposition. Several distinct
    atoms may be over the same base value. -/
theorem decomposition_of_fiber_residues {K M B : Type*} [Field K] [Fintype M] [DecidableEq M]
    {V : M → Type*} [Fintype B] [DecidableEq B] (base : B → K)
    (hb : Function.Injective base) (hz : ∀ b, 0 ≠ base b) (m₀ : M) {r : ℕ}
    (π : Fin r → B) (w : Fin r → K) (vec : Fin r → ∀ i, V i → K)
    (T : OrdinaryTensor K V) (num : ((i : M) → V i) → K[X])
    (hp : ∀ p, (num p).degree < Fintype.card B)
    (hzero : ∀ p, T p = (num p).eval 0 / (Lagrange.nodal Finset.univ base).eval 0)
    (hres : ∀ p b, (num p).eval (base b) /
      (Lagrange.nodal Finset.univ base).derivative.eval (base b) =
      ∑ s with π s = b, w s * ∏ i, vec s i (p i)) :
    HasOrdinaryDecomposition T r := by
  classical
  let weight := fun s => -(w s / base (π s))
  refine ⟨fun s i x => (if i = m₀ then weight s else 1) * vec s i x, fun p => ?_⟩
  have ht := proper_fraction_at_zero Finset.univ base hb.injOn (fun b _ => hz b) (num p)
    (by simpa using hp p)
  rw [hzero, ht, ← Finset.sum_neg_distrib]
  simp_rw [← div_div, hres, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib]
  have grouped :
      (∑ b, ∑ s with π s = b, -(w s * (∏ i, vec s i (p i)) / base b)) =
      ∑ s, weight s * ∏ i, vec s i (p i) := by
    rw [← Finset.sum_fiberwise Finset.univ π (fun s => weight s * ∏ i, vec s i (p i))]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro s hs
    have heq := (Finset.mem_filter.mp hs).2
    simp [weight, heq, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]
  simp only [div_eq_mul_inv] at grouped
  rw [grouped]
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]

#print axioms simple_product_fiber
#print axioms decomposition_of_fiber_residues

#print axioms proper_fraction_at_zero
#print axioms distinct_hinge_minors
#print axioms common_simple_fibers
#print axioms kernel_of_full_contraction
#print axioms fiberCoefficient_detects
#print axioms fiberCoefficient_map
#print axioms fiberCoefficient_nodes
#print axioms ordinaryDecomposition_groupMap

end WTensor
