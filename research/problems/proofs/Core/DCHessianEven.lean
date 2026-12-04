import Core.DCHessianArrow
namespace DCHessian
noncomputable section
open Matrix Polynomial Finset ModFourGrowth
variable {l : ℕ}
def halfQ (w : Fin (l+1) → Ring4) (Y : Mat (Fin (l+1)) Ring4) :=
  (halfMinors (C ∘ w) (line 1 Y)).coeff 2

theorem internalQ (w : Fin (l+1) → Ring4) (Y : Mat (Fin (l+1)) Ring4) :
    perQ (point w) (wrap w (insertBlock Y))=2*halfQ w Y := by
  unfold perQ halfQ
  rw [internal_line,per_same,arrow_permanent (show (4:Ring4[X])=0 by
    rw [show (4:Ring4[X])=C (4:Ring4) from (map_ofNat C 4).symm,four_zero,map_zero])]
  change ((C 2)*_).coeff 2=_
  rw [coeff_C_mul]

theorem quadratic_map {R S : Type*} [CommRing R] [CommRing S] {k : ℕ} (f : R →+* S)
    (w : Fin k → R) (Y : Mat (Fin k) R) :
    f (arrowQuadratic w Y)=arrowQuadratic (f ∘ w) (Y.map f) := by
  have hh : (diagonal w).map f=diagonal (f ∘ w) := diagonal_map f.map_zero
  unfold arrowQuadratic; rw [AddMonoidHom.map_trace,Matrix.map_mul,hh,pow_two,Matrix.map_mul,pow_two]

theorem internal_half (w : Fin (l+1) → Ring4) (Y : Mat (Fin (l+1)) Ring4)
    (diag : ∀ i, Y i i=0) : red (halfQ w Y)=arrowQuadratic (red ∘ w) (Y.map red) := by
  letI : Nontrivial (Jet Fld) := AdjoinRoot.nontrivial _ (by simp)
  letI : CharP (Jet Fld) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    change ((2:ℕ):Jet Fld)=0; rw [← map_natCast (const Fld), CharP.cast_eq_zero Fld 2,map_zero])
  unfold halfQ
  rw [←coeff_map]
  apply read_degree_two (a:=0)
  simp only [map_zero,mul_zero,zero_add]
  let f := (trunc Fld).comp (Polynomial.mapRingHom red)
  let g := (const Fld).comp red
  change f (halfMinors (C ∘ w) (line 1 Y))=_
  rw [reduce_halfMinors]
  have wf : f ∘ (C ∘ w)=g ∘ w := by funext i; simp [Function.comp_def,f,g,AdjoinRoot.mk_C]
  have yf : (line (1:Mat (Fin (l+1)) Ring4) Y).map f=1+eps Fld • Y.map g := by
    change (((line 1 Y).map (Polynomial.mapRingHom red)).map (trunc Fld))=_
    rw [line_map,jet_line]
    simp only [Matrix.map_one _ red.map_zero red.map_one,Matrix.map_one _ (const Fld).map_zero (const Fld).map_one]; rfl
  rw [wf,yf,halfBorder_jet _ _ (fun i => by change g (Y i i)=0; rw [diag,map_zero]) _ cube]
  congr 1
  exact (quadratic_map (const Fld) (red ∘ w) (Y.map red)).symm

theorem insert_add {k : ℕ} {R : Type*} [CommRing R] (Y Z : Mat (Fin k) R) :
    insertBlock (Y+Z)=insertBlock Y+insertBlock Z := by
  ext (i|i) (j|j) : 2 <;> simp [insertBlock]

def offDir (i : Off (Fin (l+1))) : Mat (Fin (l+1)) Ring4 := single i.val.1 i.val.2 1

theorem off_diag (i : Off (Fin (l+1))) (j) : offDir i j j=0 := by
  have ne := (mem_offDiag.mp i.property).2.2
  simp [offDir,Matrix.single_apply]; aesop

theorem off_map (i : Off (Fin (l+1))) : (offDir i).map red=unitDir i := by
  ext a b : 1; simp [offDir,unitDir,Matrix.single_apply,Matrix.map_apply,apply_ite] <;> split_ifs <;> simp_all

def halfMatrix (w : Fin (l+1) → Ring4) : Mat (Off (Fin (l+1))) Ring4 :=
  Matrix.of (fun i j => polar (halfQ w) (offDir i) (offDir j))

theorem off_even (w : Fin (l+1) → Ring4) (i j : Off (Fin (l+1))) :
    polar (perQ (point w)) (wrap w (insertBlock (offDir i))) (wrap w (insertBlock (offDir j)))=
      2*halfMatrix w i j := by
  simp only [polar,←wrap_add,←insert_add,internalQ,halfMatrix,of_apply]; ring

theorem half_invert (w : Fin (l+1) → Ring4) (inj : Function.Injective (red ∘ w)) :
    ((halfMatrix w).map red).det≠0 := by
  have eqn : (halfMatrix w).map red=Matrix.of (fun i j : Off (Fin (l+1)) =>
    arrowQuadratic (red ∘ w) (unitDir i+unitDir j)-arrowQuadratic (red ∘ w) (unitDir i)-arrowQuadratic (red ∘ w) (unitDir j)) := by
    ext i j : 1
    change red (halfQ w (offDir i+offDir j)-halfQ w (offDir i)-halfQ w (offDir j))=_
    rw [map_sub,map_sub,internal_half _ _ (fun t => by simp [Matrix.add_apply,off_diag]),internal_half _ _ (off_diag i),internal_half _ _ (off_diag j)]
    simp [Matrix.map_add _ red.map_add,off_map]
  have rank := arrow_offdiag_rank _ inj
  rw [←eqn] at rank
  by_contra zero
  let A := (halfMatrix w).map red
  let e := Fintype.equivFin (Off (Fin (l+1)))
  have drop := DCAudit.det_rank_drop (A.submatrix e.symm e.symm) (by rw [det_submatrix_equiv_self]; exact zero)
  rw [rank_submatrix] at drop
  change ((halfMatrix w).map red).rank < _ at drop
  rw [rank] at drop
  have card : Fintype.card (Off (Fin (l+1)))=Fintype.card (Fin (l+1))*Fintype.card (Fin (l+1))-Fintype.card (Fin (l+1)) := by
    simp only [Off,Fintype.card_coe,Finset.offDiag_card,card_univ]
  rw [card] at drop; exact (lt_irrefl _ drop)
end
end DCHessian
