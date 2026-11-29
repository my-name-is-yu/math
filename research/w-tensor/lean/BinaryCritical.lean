import BinarySpecialize
import BinaryGenericJacobian
import BinarySheets

open scoped BigOperators Polynomial
open Polynomial

universe u
namespace WTensor.BinaryCover
noncomputable section
open scoped Classical
variable {K : Type u} [Field K] {I : Type u} [Fintype I]

/-- The tests of the critical incidence in a polynomial ring. Its last
    variable inverts the product needed by the implicit velocity equations. -/
def criticalSystem {R : Type*} [CommRing R] (g q L P : I → K[X]) (φ : K →+* R)
    (e t w : R) (z v : I → R) : (I ⊕ I) ⊕ Fin 3 → R :=
  let ev := fun i (h : K[X]) => eval₂ φ (z i) h
  let dp := fun i => ev i (g i).derivative-t*ev i (q i).derivative
  let d := fun A : I → K[X] => ∑ i, (ev i (A i).derivative*v i)*∏ j ∈ Finset.univ.erase i, ev j (A j)
  fun s => match s with
  | .inl (.inl i) => ev i (g i) - t*ev i (q i)
  | .inl (.inr i) => dp i*v i - ev i (q i)
  | .inr j => ![ (∏ i,ev i (L i))-e*t*∏ i,ev i (P i),
      d L-e*((∏ i,ev i (P i))+t*d P),
      w*((t*∏ i,ev i (P i))*∏ i,dp i)-1 ] j

theorem map_criticalSystem {R S : Type*} [CommRing R] [CommRing S] (g q L P : I → K[X])
    (φ : K →+* R) (ψ : R →+* S) (e t w : R) (z v : I → R) (j) :
    ψ (criticalSystem g q L P φ e t w z v j) =
      criticalSystem g q L P (ψ.comp φ) (ψ e) (ψ t) (ψ w) (fun i => ψ (z i)) (fun i => ψ (v i)) j := by
  rcases j with (i|i)|j
  all_goals first | fin_cases j | skip
  all_goals simp [criticalSystem,hom_eval₂,map_prod,map_sum]

/-- A single finite exceptional set excludes all stationary solutions on all
    simple sheets of arbitrary input pencils. The proof constructs an
    elimination polynomial from nonexistence over finite extensions of K(E);
    it does not assume a nonzero discriminant or a separating projection. -/
theorem cofinite_transverse [CharZero K] (g q L P : I → K[X]) :
    ∃ bad : Finset K, ∀ e ∉ bad, ∀ t : K, ∀ z : I → K,
      let ev := fun i (h : K[X]) => h.eval (z i)
      let dp := fun i => ev i (g i).derivative - t*ev i (q i).derivative
      let dir := fun i => ev i (q i)/dp i
      let along := fun a : I → K[X] => ∑ i, (ev i (a i).derivative*dir i) *
        ∏ j ∈ Finset.univ.erase i, ev j (a j)
      (∀ i, ev i (g i)= t*ev i (q i)) →
      (∏ i, ev i (L i)) = e*t*∏ i, ev i (P i) →
      (∀ i, dp i ≠ 0) → t*(∏ i, ev i (P i)) ≠ 0 →
      along L - e*((∏ i, ev i (P i))+t*along P) ≠ 0 := by
  classical
  let V := (I ⊕ I) ⊕ Bool
  let A := MvPolynomial V K[X]
  let C₀ : K →+* A := MvPolynomial.C.comp C
  let var := MvPolynomial.X (R := K[X]) (σ := V)
  let system := criticalSystem g q L P C₀ (MvPolynomial.C X) (var (.inr false)) (var (.inr true))
    (fun i => var (.inl (.inl i))) (fun i => var (.inl (.inr i)))
  let S := Set.range system
  let F := FractionRing K[X]
  have specialize {B : Type u} [Field B] (base : K[X] →+* B) (coords : V → B) (j) :
      MvPolynomial.eval₂Hom base coords (system j) =
      criticalSystem g q L P (base.comp C) (base X) (coords (.inr false)) (coords (.inr true))
        (fun i => coords (.inl (.inl i))) (fun i => coords (.inl (.inr i))) j := by
    rw [show system j = _ from rfl,map_criticalSystem]
    have ce : (MvPolynomial.eval₂Hom base coords).comp C₀ = base.comp C := RingHom.ext (by simp [C₀])
    simp only [ce,MvPolynomial.eval₂Hom_C,var,MvPolynomial.eval₂Hom_X']
  obtain ⟨d,hn,member⟩ := finite_extension_eliminant S (by
    intro B _ _ _ coords hz
    let coeff := (algebraMap F B).comp (algebraMap K F)
    let base := (algebraMap F B).comp (algebraMap K[X] F)
    let e := base X
    let t := coords (.inr false)
    let w := coords (.inr true)
    let z (i : I) := coords (.inl (.inl i))
    let v (i : I) := coords (.inl (.inr i))
    let ev := fun i (h : K[X]) => eval₂ coeff (z i) h
    let dp := fun i => ev i (g i).derivative - t*ev i (q i).derivative
    have zero j : criticalSystem g q L P coeff e t w z v j=0 := by
      have h := hz _ (Set.mem_range_self j)
      rw [specialize] at h
      exact h
    have localEq (i : I) := sub_eq_zero.mp (zero (.inl (.inl i)))
    have jetEq (i : I) := sub_eq_zero.mp (zero (.inl (.inr i)))
    have fin := sub_eq_zero.mp (zero (.inr 0))
    have n := sub_eq_zero.mp (zero (.inr 2))
    change w*((t*∏ i, ev i (P i))*∏ i,dp i)=1 at n
    have nonz : (t*∏ i,ev i (P i))*∏ i,dp i ≠ 0 := fun h => by simp [h] at n
    have ns : ∀ i, dp i ≠ 0 := fun i => Finset.prod_ne_zero_iff.mp
      (right_ne_zero_of_mul nonz) i (Finset.mem_univ i)
    have vel (i : I) : v i = ev i (q i)/dp i := (eq_div_iff (ns i)).mpr (by
      have hh : dp i*v i=ev i (q i) := jetEq i
      simpa [mul_comm] using hh)
    have critical := zero (.inr 1)
    simp only [criticalSystem,Matrix.cons_val_one,Matrix.cons_val_zero] at critical
    apply generic_transverse g q L P B t z localEq fin ns (left_ne_zero_of_mul nonz)
    simpa only [vel,ev,dp] using critical)
  refine ⟨d.roots.toFinset,fun e he t z => ?_⟩
  dsimp only
  intro loc fin ns dn crit
  let ev := fun i (h : K[X]) => h.eval (z i)
  let dp := fun i => ev i (g i).derivative - t*ev i (q i).derivative
  let v := fun i => ev i (q i)/dp i
  let denom := (t*∏ i, ev i (P i))*∏ i,dp i
  have non : denom ≠ 0 := mul_ne_zero dn (Finset.prod_ne_zero_iff.mpr fun i _ => ns i)
  let coords : V → K := Sum.elim (Sum.elim z v) (fun flag => if flag then denom⁻¹ else t)
  apply no_points_off_eliminant S d hn member e he coords
  rintro _ ⟨j,rfl⟩
  rw [specialize]
  have const : (evalRingHom e).comp C = RingHom.id K := RingHom.ext (by simp)
  simp only [const,coe_evalRingHom,eval_X,coords,Sum.elim_inl,Sum.elim_inr,
    Bool.false_eq_true,if_false,if_true]
  rcases j with (i|i)|j
  · exact sub_eq_zero.mpr (loc i)
  · change dp i*(ev i (q i)/dp i)-ev i (q i)=0
    have hi : dp i ≠ 0 := ns i
    field_simp [hi]
  · fin_cases j
    · exact sub_eq_zero.mpr fin
    · exact crit
    · exact sub_eq_zero.mpr (inv_mul_cancel₀ non)

#print axioms cofinite_transverse
end
end WTensor.BinaryCover
