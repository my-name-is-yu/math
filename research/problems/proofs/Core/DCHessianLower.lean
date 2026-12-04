import Core.DCHessianUnit
import Core.DCHessianPencil
namespace DCHessian
noncomputable section
open Matrix Finset ModFourGrowth

/-- Affine determinantal complexity of the formal permanent over Z/4.
The sole structural hypothesis is the determinantal representation itself. -/
theorem modFour_quadratic {n m : ℕ} (hn : 2≤n)
    (has : ModFourDC.HasSize (ModFourDC.generic (ZMod 4) n).permanent m) :
    n+(n-1).choose 2 ≤ m := by
  classical
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hn
  have en : n=l+2 := by omega
  clear hl; subst n
  let I := UnitsDir l
  let J := Off (Fin (l+1))
  let f : ℕ ↪ Fld := Infinite.natEmbedding Fld
  let w (i : Fin (l+1)) : Ring4 := (red_surj (f i.val)).choose
  have wp (i : Fin (l+1)) : red (w i)=f i.val := (red_surj _).choose_spec
  have inj : Function.Injective (red ∘ w) := by
    intro i j h; change red (w i)=red (w j) at h; rw [wp,wp] at h; exact Fin.ext (f.injective h)
  let Z : I ⊕ J → Mat (Pivot l) Ring4 := Sum.elim axis (fun p => insertBlock (offDir p))
  let Y (p) := wrap w (Z p)
  let a := point w
  let H : Mat (I ⊕ J) Ring4 := Matrix.of (fun i j => polar (perQ a) (Y i) (Y j))
  let e : Pivot l ≃ Fin (l+2) := Fintype.equivFinOfCardEq (by simp [Pivot,Border,Fintype.card_sum] <;> omega)
  obtain ⟨T,inst,dim,U,V,rep⟩ := smooth_width e has a (point_zero w) _ (point_smooth w) Y
  letI : Fintype T := inst
  letI : DecidableEq T := Classical.decEq T
  have unitA : ((H.submatrix Sum.inl Sum.inl).map red).det≠0 := by
    have eqn : (H.submatrix Sum.inl Sum.inl).map red=(1:Mat I Fld).submatrix id (swapAxis l) := by
      ext i j : 1
      change red (polar (perQ (point w)) (wrap w (axis i)) (wrap w (axis j)))=_
      rw [axis_gram]; simp [Matrix.one_apply]
    rw [eqn, det_permute',det_one,mul_one]; rcases Int.units_eq_one_or (Equiv.Perm.sign (swapAxis l)) with h|h <;> simp [h]
  have bound := both_width H (halfMatrix w) unitA (half_invert w inj) (cross_zero w) (off_even w) U V
    (by ext i j : 1; exact rep i j)
  have cardJ : Fintype.card J=(l+1)*(l+1)-(l+1) := by
    simp only [J,Off,Fintype.card_coe,Finset.offDiag_card,card_univ,Fintype.card_fin]
  have cardI : Fintype.card I=2*(l+2) := by simp [I,UnitsDir,Pivot,Border,Fintype.card_sum] <;> omega
  rw [cardI,cardJ,dim] at bound
  rw [Nat.choose_two_right,show l+2-1=l+1 by omega,show l+1-1=l by omega]
  have eqn : (l+1)*(l+1)-(l+1)=(l+1)*l := by rw [Nat.mul_succ]; omega
  rw [eqn] at bound; omega

#print axioms modFour_quadratic
end
end DCHessian
