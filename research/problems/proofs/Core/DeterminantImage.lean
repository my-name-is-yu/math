import Core.CharacteristicTwo
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Rank

namespace DeterminantImage
open Matrix Finset
variable {n : ℕ}
abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev reduce : Mat n ℤ →+* Mat n (ZMod 2) := (Int.castRingHom (ZMod 2)).mapMatrix
noncomputable def defect (B : Mat n (ZMod 2)) := n-B.rank

private def liftT (t : TransvectionStruct (Fin n) (ZMod 2)) : TransvectionStruct (Fin n) ℤ :=
  ⟨t.i,t.j,t.hij,t.c.val⟩
private def lifts (L : List (TransvectionStruct (Fin n) (ZMod 2))) : Mat n ℤ :=
  ((L.map liftT).map TransvectionStruct.toMatrix).prod
private theorem lifts_det (L : List (TransvectionStruct (Fin n) (ZMod 2))) :
    (lifts L).det=1 := TransvectionStruct.det_toMatrix_prod _
private theorem lifts_mod (L : List (TransvectionStruct (Fin n) (ZMod 2))) :
    reduce (lifts L)=(L.map TransvectionStruct.toMatrix).prod := by
  have ht (t : TransvectionStruct (Fin n) (ZMod 2)) : reduce (liftT t).toMatrix=t.toMatrix := by
    change reduce (1+single t.i t.j ((t.c.val:ℕ):ℤ))=1+single t.i t.j t.c
    rw [map_add,map_one]; congr 1
    change (single t.i t.j _).map (Int.castRingHom (ZMod 2))=_
    rw [Matrix.map_single]; simp
  induction L with
  | nil => simp [lifts]
  | cons t l ih =>
    change reduce ((liftT t).toMatrix*lifts l)=t.toMatrix*(l.map TransvectionStruct.toMatrix).prod
    rw [map_mul,ht,ih]

private def zeros (v : Fin n → ZMod 2) := (univ.filter fun i => v i=0).card
private theorem defect_diag (v : Fin n → ZMod 2) : defect (diagonal v)=zeros v := by
  have h := univ.card_filter_add_card_filter_not (fun i => v i=0)
  simp [defect,rank_diagonal,Fintype.card_subtype,zeros]
  simp at h; omega

private theorem rank_reduce_left_right (L R : List (TransvectionStruct (Fin n) (ZMod 2)))
    (B : Mat n (ZMod 2)) :
    defect ((L.map TransvectionStruct.toMatrix).prod*B*(R.map TransvectionStruct.toMatrix).prod)=defect B := by
  unfold defect; simp [rank_mul_eq_left_of_isUnit_det,rank_mul_eq_right_of_isUnit_det]

private def base (v : Fin n → ZMod 2) (i : Fin n) : ℤ := if v i=0 then 2 else 1
private theorem base_prod (v : Fin n → ZMod 2) : (∏ i,base v i)=2^zeros v := by
  simp [base,prod_ite,zeros]
private theorem nonzero_one (b : ZMod 2) (h : b≠0) : b=1 := by revert b; decide
private theorem mod_base (v : Fin n → ZMod 2) (i : Fin n) : (base v i : ZMod 2)=v i := by
  by_cases h : v i=0
  · simp [base,h]; decide
  · simp [base,nonzero_one _ h]

private theorem diag_needed (v : Fin n → ZMod 2) (C : Mat n ℤ) (hC : reduce C=diagonal v) :
    (2:ℤ)^zeros v ∣ C.det := by
  rw [← base_prod,← det_transpose C,det_apply']
  apply Finset.dvd_sum; intro σ _
  apply dvd_mul_of_dvd_right
  apply prod_dvd_prod_of_dvd; intro i _
  by_cases h : v i=0
  · rw [base,if_pos h]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    have e := congrFun (congrFun hC i) (σ i)
    change (C i (σ i):ZMod 2)=(diagonal v) i (σ i) at e
    change (C i (σ i):ZMod 2)=0
    rw [e]; simp [diagonal_apply,h]
  · simp [base,h]

private theorem diag_exists (hn : 0<n) (v : Fin n → ZMod 2) (z : ℤ)
    (good : if zeros v=0 then Odd z else (2:ℤ)^zeros v ∣ z) :
    ∃ C : Mat n ℤ, reduce C=diagonal v ∧ C.det=z := by
  classical
  have make (a : Fin n) (w : ℤ) (hw : (w:ZMod 2)=1 ∨ v a=0) (eqn : 2^zeros v*w=z) :
      ∃ C : Mat n ℤ, reduce C=diagonal v ∧ C.det=z := by
    let v' (i : Fin n) := base v i*(if a=i then w else 1)
    use diagonal v'
    constructor
    · ext i j
      change (((diagonal v') i j : ℤ):ZMod 2)=diagonal v i j
      by_cases hij : i=j
      · subst j; simp only [diagonal_apply_eq,v',Int.cast_mul,mod_base]
        by_cases ha : a=i
        · subst i; rw [if_pos rfl]; rcases hw with h|h <;> simp [h]
        · simp [ha]
      · simp [hij]
    · rw [det_diagonal,show (∏ i,v' i) = (∏ i,base v i)*(∏ i,if a=i then w else 1) from prod_mul_distrib,base_prod,prod_ite_eq]
      simpa using eqn
  by_cases h : zeros v=0
  · rw [if_pos h] at good
    exact make ⟨0,hn⟩ z (Or.inl (ZMod.intCast_eq_one_iff_odd.mpr good)) (by simp [h])
  · rw [if_neg h] at good
    obtain ⟨w,hw⟩ := good
    have ne : (univ.filter (fun i => v i=0)).Nonempty := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨i,hi⟩ := ne
    exact make i w (Or.inr (mem_filter.mp hi).2) hw.symm

theorem exact_image (B : Mat n (ZMod 2)) (hn : 0<n) (z : ℤ) :
    (∃ C : Mat n ℤ, reduce C=B ∧ C.det=z) ↔
      if defect B=0 then Odd z else (2:ℤ)^defect B ∣ z := by
  constructor
  · rintro ⟨C,hC,rfl⟩
    obtain ⟨L,R,v,eqn⟩ := Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal B
    have h := rank_reduce_left_right L R B
    rw [eqn,defect_diag] at h
    let T := lifts L*C*lifts R
    have hc : reduce T=diagonal v := by simp only [T,map_mul,lifts_mod,hC,eqn]
    have hd : T.det=C.det := by simp [T,lifts_det]
    rw [← h,← hd]
    by_cases hv : zeros v=0
    · rw [if_pos hv,← ZMod.intCast_eq_one_iff_odd]
      have hf : ∀ i,v i ≠ 0 := by
        intro i hi; have := card_pos.mpr (show (univ.filter (fun l => v l=0)).Nonempty from ⟨i,by simp [hi]⟩)
        change zeros v>0 at this; omega
      have hm := (Int.castRingHom (ZMod 2)).map_det T
      change (T.det : ZMod 2)=(reduce T).det at hm
      rw [hm,hc,det_diagonal]; simp [fun i => nonzero_one _ (hf i)]
    · rw [if_neg hv]; exact diag_needed _ _ hc
  · intro good
    obtain ⟨L,R,v,eqn⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec B
    have h := rank_reduce_left_right L R (diagonal v)
    rw [← eqn,defect_diag] at h
    rw [h] at good
    obtain ⟨T,ht,hd⟩ := diag_exists hn v z good
    exact ⟨lifts L*T*lifts R,by simp only [map_mul,lifts_mod,ht,← eqn],by simp [lifts_det,hd]⟩

private theorem per_parity (A : Mat n ℤ) : (A.permanent : ZMod 2)=(A.det : ZMod 2) := by
  have hd := (Int.castRingHom (ZMod 2)).map_det A
  change (A.det : ZMod 2)=(reduce A).det at hd
  rw [hd,← PerCharacter.per_eq_det_two,Matrix.permanent,Matrix.permanent]
  push_cast; rfl

theorem precision_image (A : Mat n ℤ) (hn : 0<n) (k : ℕ) :
    (∃ C : Mat n ℤ, reduce C=reduce A ∧ C.det ≡ A.permanent [ZMOD (2:ℤ)^k]) ↔
    (2:ℤ)^min k (defect (reduce A)) ∣ A.permanent := by
  let B := reduce A
  let d := defect B
  change (∃ C : Mat n ℤ, reduce C=B ∧ _) ↔ (2:ℤ)^min k d ∣ _
  by_cases hd : d=0
  · have hz := (exact_image B hn A.det).mp ⟨A,rfl,rfl⟩
    change (if d=0 then _ else _) at hz
    rw [if_pos hd] at hz
    have hp : Odd A.permanent := ZMod.intCast_eq_one_iff_odd.mp
      ((per_parity A).trans (ZMod.intCast_eq_one_iff_odd.mpr hz))
    have can := (exact_image B hn A.permanent).mpr (by change (if d=0 then _ else _); simpa [hd] using hp)
    obtain ⟨C,hc,hv⟩ := can
    simp only [hd,Nat.min_zero,pow_zero,one_dvd,iff_true]
    exact ⟨C,hc,by rw [hv]⟩
  · constructor
    · rintro ⟨C,hc,hv⟩
      have hz := (exact_image B hn C.det).mp ⟨C,hc,rfl⟩
      change (if d=0 then _ else _) at hz; rw [if_neg hd] at hz
      have h₁ := (pow_dvd_pow (2:ℤ) (Nat.min_le_right k d)).trans hz
      have h₂ := (pow_dvd_pow (2:ℤ) (Nat.min_le_left k d)).trans (Int.modEq_iff_dvd.mp hv)
      simpa using dvd_add h₂ h₁
    · intro p
      by_cases hk : k≤d
      · rw [Nat.min_eq_left hk] at p
        obtain ⟨C,hC,z⟩ := (exact_image B hn 0).mpr (by change (if d=0 then _ else _); simp [hd])
        exact ⟨C,hC,by rw [z,Int.modEq_iff_dvd,sub_zero]; exact p⟩
      · rw [Nat.min_eq_right (by omega)] at p
        obtain ⟨C,hC,z⟩ := (exact_image B hn A.permanent).mpr (by change (if d=0 then _ else _); simpa [hd] using p)
        exact ⟨C,hC,by rw [z]⟩

theorem ones_three_obstruction (T : Mat 3 (ZMod 4)) :
    (Matrix.of (fun i j => 1+2*T i j)).det ≠ (Matrix.of (fun _ _ : Fin 3 => (1:ZMod 4))).permanent := by
  have hp : (Matrix.of (fun _ _ : Fin 3 => (1:ZMod 4))).permanent=2 := by
    simp [Matrix.permanent,Fintype.card_perm]; decide
  rw [hp,Matrix.det_fin_three]; simp only [Matrix.of_apply]
  ring_nf
  simp [show (4:ZMod 4)=0 by decide,show (8:ZMod 4)=0 by decide]; decide

end DeterminantImage
