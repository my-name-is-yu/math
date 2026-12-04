import Core.DCLadderJetBound
import Core.DCLadderLower
namespace DCLadder
noncomputable section
open Matrix Module LinearMap DCAudit MvPolynomial
variable {k : Type*} [Field k] [Infinite k] {n m : ℕ}

/-- Comparing *all* two-transverse-variable jets in one kernel direction.
If the kernel contains no point of corank two, its codimension already
supplies the other branch of the minimum. -/
theorem regular_growth (hn : 3≤n) (A : Sq m k) (F : Sq n k →ₗ[k] Sq m k)
    (rep : ∀ x,(A+F x).det=x.det) (reg : m-A.rank≤1) :
    min (3*n+1) (4*n-5) ≤ m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  let N := 3+d
  have corr : 3 ≤ N-(0:Sq N k).rank := by simp [N]
  obtain ⟨r,G,c,hm,nz,hg⟩ := translated_data 0 corr A F rep (by simpa using reg)
  have tests := boundary_tests 0 corr G c nz hg
  let T := boundary G
  let H := ker T
  have lo (h : Sq N k) (hh : h∈H) : h.rank≤d+1 := by
    have z := tests.2.2 h hh; simp only [zero_add] at z; dsimp [N] at *; omega
  have dim := T.finrank_range_add_finrank_ker
  have ambient : finrank k (Sq N k)=N*N := by simp [ModFourDC.Sq,finrank_matrix]
  rw [ambient] at dim
  have ranknull := ModFourDC.row_column_bound T tests.2.1
  simp only [Module.finrank_fin_fun] at ranknull
  by_cases has : ∃ h∈H,h.rank=d+1
  · obtain ⟨h,hh,rk⟩ := has
    have rank : N-h.rank=2 := by simp [N,rk]; omega
    obtain ⟨J⟩ := jet_at_zero h rank
    rw [rk] at J
    have jet := jet_bound 0 h corr G c nz hg hh J
    have less := bounded_space H (d+1) lo
    change finrank k (ker T) ≤ N*(d+1) at less
    change 2*finrank k (range T)+4*d ≤ 2*r at jet
    have count : N*N=N*(d+1)+2*N := by dsimp [N]; ring
    rw [count] at dim
    apply le_trans (min_le_right _ _); dsimp [N] at *; omega
  · have less := bounded_space H d (fun h hh => by
      have hle := lo h hh; have ne : h.rank≠d+1 := fun eqn => has ⟨h,hh,eqn⟩; omega)
    change finrank k (ker T) ≤ N*d at less
    have count : N*N=N*d+3*N := by dsimp [N]; ring
    rw [count] at dim
    apply le_trans (min_le_left _ _); dsimp [N] at *; omega

/-- For four rows this specializes to eleven as soon as regularity at the
origin is available. No higher-jet hypotheses remain. -/
theorem growth_of_dichotomy (hn : 3≤n)
    (geom : Dichotomy (AlgebraicClosure Two) n m)
    (has : ModFourDC.HasSize (ModFourDC.generic Four n).permanent m) :
    min (3*n+1) (4*n-5) ≤ m := by
  classical
  let K := AlgebraicClosure Two
  let f : Two →+* K := algebraMap _ _
  let g := f.comp ModFourDC.reduce4
  obtain ⟨M,hM,hdet⟩ := has
  obtain ⟨A,F,pencil⟩ := affine_pencil M hM g
  have eval_rep {S : Type} [CommRing S] (e : Four →+* S) (x : Sq n S) :
      (M.map (eval₂Hom e (fun p => x p.1 p.2))).det=x.permanent := by
    let ev := eval₂Hom e (fun p : ModFourDC.Ix n => x p.1 p.2)
    have hg : (ModFourDC.generic Four n).map ev=x := by ext; simp [ev,ModFourDC.generic]
    calc (M.map ev).det=ev M.det := (ev.map_det _).symm
         _=_ := by rw [hdet,←map_permanent,hg]
  have rep (x) : (A+F x).det=x.det := (congrArg Matrix.det (pencil x)).trans
    ((eval_rep g x).trans (per_char_two x))
  rcases geom A F rep with good|all
  · exact regular_growth hn A F rep (by have h := good 0; simp at h; omega)
  · -- Specialize a fixed corank-two witness with permanent equal to two.
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
    let ones := ModFourDC.ones Four 3
    let x := slice s ones
    have hp : x.permanent=2 := (slice_per _ _).trans (by simp [ones,ModFourDC.ones,ModFourDC.per_three]; decide)
    let xk := x.map g
    let B := M.map (eval₂Hom (RingHom.id Four) (fun p => x p.1 p.2))
    have hB : B.det=2 := (eval_rep _ x).trans hp
    have hm : 0 < m := by
      by_contra! z; obtain rfl := Nat.eq_zero_of_le_zero z
      have e : (1:Four)=2 := by simpa using hB
      exact (by decide : (1:Four)≠2) e
    have good := ModFourDC.bad_point B hm hB
    have eqn : A+F xk=(B.map ModFourDC.reduce4).map f := by
      rw [pencil]; ext i j
      change eval₂Hom g (fun p : ModFourDC.Ix (3+s) => g (x p.1 p.2)) (M i j)=
        g (eval₂Hom (RingHom.id _) (fun p => x p.1 p.2) (M i j))
      rw [MvPolynomial.map_eval₂Hom,RingHom.comp_id]
    have rank : 2 ≤ 3+s-xk.rank := by
      let b : Matrix (Fin 3 ⊕ Fin s) (Fin 1 ⊕ Fin s) K := fromBlocks (of fun _ _ => 1) 0 0 1
      let v : Matrix (Fin 1 ⊕ Fin s) (Fin 3 ⊕ Fin s) K := fromBlocks (of fun _ _ => 1) 0 0 1
      have eq' : fromBlocks (ones.map g) 0 0 (1:Sq s K)=b*v := by
        simp [b,v,fromBlocks_multiply]
        ext; simp [ones,ModFourDC.ones,Matrix.mul_apply]
      change 2 ≤ 3+s-((slice s ones).map g).rank
      rw [slice_map]; unfold slice; rw [rank_submatrix,eq']
      have ub := (rank_mul_le_left b v).trans b.rank_le_card_width
      simp only [Fintype.card_sum,Fintype.card_fin] at ub; omega
    have bad := (all xk).mpr rank
    rw [eqn,rank_extend] at bad
    unfold DeterminantImage.defect at good; omega

#print axioms regular_growth
#print axioms growth_of_dichotomy
end
end DCLadder
