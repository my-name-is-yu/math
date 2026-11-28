import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.FieldTheory.IsAlgClosed.Basic

open scoped Polynomial nonZeroDivisors
open Polynomial

universe u
namespace WTensor.BinaryCover
noncomputable section
open scoped Classical
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- If a polynomial incidence has no solution over any finite extension
    of K(E), a nonzero polynomial in E belongs to its ideal. Thus one
    finite exceptional set excludes every bad tuple simultaneously. -/
theorem finite_extension_eliminant {V : Type u} [Finite V] (S : Set (MvPolynomial V K[X]))
    (no : ∀ (B : Type u) [Field B] [Algebra (FractionRing K[X]) B]
      [FiniteDimensional (FractionRing K[X]) B], ∀ z : V → B,
      ¬ ∀ p ∈ S, MvPolynomial.eval₂Hom
        ((algebraMap (FractionRing K[X]) B).comp (algebraMap K[X] (FractionRing K[X]))) z p=0) :
    ∃ d : K[X], d ≠ 0 ∧ MvPolynomial.C d ∈ Ideal.span S := by
  classical
  let R := K[X]
  let F := FractionRing R
  let A := MvPolynomial V R
  let G := MvPolynomial V F
  let I : Ideal A := Ideal.span S
  let φ := algebraMap A G
  let M := (nonZeroDivisors R).map (MvPolynomial.C (σ := V))
  have unitIdeal : I.map φ=⊤ := by
    by_contra proper
    obtain ⟨m,hm,sub⟩ := Ideal.exists_le_maximal _ proper
    letI : m.IsMaximal := hm
    let B := G ⧸ m
    letI : Field B := Ideal.Quotient.field m
    letI : Module.Finite F B := finite_of_finite_type_of_isJacobsonRing F B
    let v (i : V) : B := Ideal.Quotient.mk m (MvPolynomial.X i)
    have ev : MvPolynomial.eval₂Hom ((algebraMap F B).comp (algebraMap R F)) v =
        (Ideal.Quotient.mk m).comp φ := by
      apply MvPolynomial.ringHom_ext
      · intro a
        rw [MvPolynomial.eval₂Hom_C,RingHom.comp_apply,RingHom.comp_apply]
        change _ = Ideal.Quotient.mk m (MvPolynomial.map (algebraMap R F) (MvPolynomial.C a))
        rw [MvPolynomial.map_C];rfl
      · intro i
        rw [MvPolynomial.eval₂Hom_X',RingHom.comp_apply]
        change v i = Ideal.Quotient.mk m (MvPolynomial.map (algebraMap R F) (MvPolynomial.X i))
        rw [MvPolynomial.map_X]
    apply no B v
    intro p hp
    rw [ev,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem]
    exact sub (Ideal.mem_map_of_mem φ (Ideal.subset_span hp))
  have mem : φ 1 ∈ I.map φ := by rw [unitIdeal];trivial
  obtain ⟨x,⟨d,hd,dx⟩,hx⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M G I 1).mp mem
  exact ⟨d,mem_nonZeroDivisors_iff_ne_zero.mp hd,by simpa only [mul_one,←dx] using hx⟩

theorem no_points_off_eliminant {V : Type*} (S : Set (MvPolynomial V K[X])) (d : K[X])
    (hn : d ≠ 0) (mem : MvPolynomial.C d ∈ Ideal.span S) :
    ∀ t ∉ d.roots.toFinset, ∀ z : V → K, ¬∀ p ∈ S,
      MvPolynomial.eval₂Hom (evalRingHom t) z p=0 := by
  classical
  intro t ht z h
  have sub : Ideal.span S ≤ RingHom.ker (MvPolynomial.eval₂Hom (evalRingHom t) z) :=
    Ideal.span_le.mpr h
  have root := sub mem
  change (MvPolynomial.eval₂Hom (evalRingHom t) z) (MvPolynomial.C d)=0 at root
  exact ht (Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (by simpa using root)))

#print axioms finite_extension_eliminant
#print axioms no_points_off_eliminant
end
end WTensor.BinaryCover
