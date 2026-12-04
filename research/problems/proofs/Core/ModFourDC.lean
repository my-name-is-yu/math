import Mathlib
import Core.DeterminantImage

namespace ModFourDC
open Matrix Finset MvPolynomial
noncomputable section
variable {R : Type*} [CommRing R]
abbrev Ix (n : ℕ) := Fin n × Fin n
abbrev Sq (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R
def generic (R : Type*) [CommRing R] (n : ℕ) : Sq n (MvPolynomial (Ix n) R) :=
  Matrix.of fun i j => X (i,j)
/-- Affine entries (including arbitrary constants); equality in the formal polynomial ring. -/
def HasSize {σ : Type*} (f : MvPolynomial σ R) (m : ℕ) :=
  ∃ M : Sq m (MvPolynomial σ R), (∀ i j,(M i j).totalDegree ≤ 1) ∧ M.det=f

theorem per_two (A : Sq 2 R) : A.permanent=A 0 0*A 1 1+A 0 1*A 1 0 := by
  have enum : (univ : Finset (Equiv.Perm (Fin 2)))={1,Equiv.swap 0 1} := by decide
  rw [Matrix.permanent,enum]
  simp [Fin.prod_univ_two,show (1:Equiv.Perm (Fin 2))≠Equiv.swap 0 1 by decide,mul_comm]

theorem two_witness [Nontrivial R] : HasSize (generic R 2).permanent 2 := by
  let A := generic R 2
  refine ⟨!![A 0 0,-A 0 1; A 1 0,A 1 1],?_,?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [A,generic]
  · rw [per_two,Matrix.det_fin_two]; simp [A]

theorem two_lower [Nontrivial R] (m : ℕ) (hm : HasSize (generic R 2).permanent m) : 2 ≤ m := by
  obtain ⟨M,hM,eq⟩ := hm
  -- The diagonal monomial has coefficient one even over a ring with zero divisors.
  let s : Ix 2 →₀ ℕ := Finsupp.single (0,0) 1+Finsupp.single (1,1) 1
  have hc : coeff s (generic R 2).permanent=1 := by
    rw [per_two]; simp only [generic, Matrix.of_apply, X, monomial_mul,one_mul,coeff_add,coeff_monomial]
    rw [if_pos (by rfl),if_neg (by intro he; have z := DFunLike.congr_fun he (0,0); simp [s] at z : Finsupp.single ((0,1):Ix 2) 1+Finsupp.single (1,0) 1≠s),add_zero]
  have deg := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (hc.trans_ne one_ne_zero))
  have wt : s.sum (fun _ v => v)=2 := by simp [s,Finsupp.sum_add_index]
  rw [wt,←eq] at deg
  by_contra! h
  interval_cases m
  · simp at deg
  · rw [Matrix.det_fin_one] at deg; have := hM 0 0; omega

theorem two_exact (K : ℕ) (hK : 0<K) :
    HasSize (generic (ZMod (2^K)) 2).permanent 2 ∧
    ∀ m,HasSize (generic (ZMod (2^K)) 2).permanent m → 2 ≤ m := by
  have : Fact (1<2^K) := ⟨Nat.one_lt_pow (by omega) (by decide)⟩
  exact ⟨two_witness,two_lower⟩

abbrev Perm3 := Equiv.Perm (Fin 3)
private abbrev s01 : Perm3 := Equiv.swap 0 1
private abbrev s02 : Perm3 := Equiv.swap 0 2
private abbrev s12 : Perm3 := Equiv.swap 1 2
theorem per_three (A : Sq 3 R) : A.permanent=
    A 0 0*(A 1 1*A 2 2+A 1 2*A 2 1)+A 0 1*(A 1 0*A 2 2+A 1 2*A 2 0)+
    A 0 2*(A 1 0*A 2 1+A 1 1*A 2 0) := by
  have enum : (univ : Finset Perm3)={1,s01,s02,s12,s01*s12,s12*s01} := by decide
  rw [Matrix.permanent,enum]
  simp only [sum_insert (by decide : (1:Perm3)∉{s01,s02,s12,s01*s12,s12*s01}),
    sum_insert (by decide : s01∉{s02,s12,s01*s12,s12*s01}),
    sum_insert (by decide : s02∉{s12,s01*s12,s12*s01}),
    sum_insert (by decide : s12∉{s01*s12,s12*s01}),
    sum_insert (by decide : s01*s12∉{s12*s01}),sum_singleton,Fin.prod_univ_three]
  change A 0 0*A 1 1*A 2 2+(A 1 0*A 0 1*A 2 2+(A 2 0*A 1 1*A 0 2+
    (A 0 0*A 2 1*A 1 2+(A 1 0*A 2 1*A 0 2+A 2 0*A 0 1*A 1 2))))=_
  ring

-- The six states record nonempty proper subsets; pair states are indexed by the missing column.
abbrev States := (Fin 1 ⊕ Fin 3) ⊕ Fin 3
def firstRow (A : Sq 3 R) : Matrix (Fin 1) (Fin 3) R := of fun _ j => A 0 j
def middle (A : Sq 3 R) : Sq 3 R := !![0,A 1 2,A 1 1;A 1 2,0,A 1 0;A 1 1,A 1 0,0]
def lastCol (A : Sq 3 R) : Matrix (Fin 3) (Fin 1) R := of fun i _ => A 2 i
def grenet (A : Sq 3 R) : Matrix States States R :=
  fromBlocks (fromBlocks 0 (firstRow A) 0 1) (fromRows 0 (middle A)) (fromCols (lastCol A) 0) 1

theorem grenet_det (A : Sq 3 R) : (grenet A).det=A.permanent := by
  unfold grenet
  rw [det_fromBlocks_one₂₂]
  have block : fromBlocks 0 (firstRow A) 0 1-fromRows 0 (middle A)*fromCols (lastCol A) 0=
      fromBlocks 0 (firstRow A) (-(middle A*lastCol A)) 1 := by
    ext i j; cases i <;> cases j <;> simp [Matrix.mul_apply,fromRows,fromCols,fromBlocks,Sum.elim,Matrix.of_apply]
  rw [block,det_fromBlocks_one₂₂,Matrix.mul_neg,zero_sub,neg_neg,Matrix.det_fin_one,per_three]
  simp [Matrix.mul_apply,firstRow,middle,lastCol,Fin.sum_univ_three,Matrix.vecHead,Matrix.vecTail]
  ring

theorem seven_witness [Nontrivial R] : HasSize (generic R 3).permanent 7 := by
  let e : States ≃ Fin 7 := Fintype.equivFinOfCardEq (by decide)
  refine ⟨(grenet (generic R 3)).reindex e e,?_,by rw [det_reindex_self,grenet_det]⟩
  intro i j
  change ((grenet (generic R 3)) (e.symm i) (e.symm j)).totalDegree ≤ 1
  generalize e.symm i=k; generalize e.symm j=l
  rcases k with (k|k)|k <;> rcases l with (l|l)|l <;>
    fin_cases k <;> fin_cases l <;>
    simp [grenet,firstRow,lastCol,middle,generic,fromBlocks,fromRows_apply_inl,fromRows_apply_inr,fromCols_apply_inl,fromCols_apply_inr]

def reduce4 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2∣4) _

/-- The evaluated matrix of any size at a point where the desired value is 2 mod 4. -/
theorem bad_point {m : ℕ} (M : Sq m (ZMod 4)) (hm : 0 < m) (hd : M.det=2) :
    DeterminantImage.defect (M.map reduce4)=1 := by
  let T : Sq m ℤ := Matrix.of (fun i j => ((M i j).val:ℤ))
  have lift : T.map (Int.castRingHom (ZMod 4))=M := by ext i j; simp [T]
  have red : DeterminantImage.reduce T=M.map reduce4 := by
    ext i j; change ((↑(M i j).val:ℤ):ZMod 2)=reduce4 (M i j)
    exact (by decide : ∀ a : ZMod 4,((↑a.val:ℤ):ZMod 2)=reduce4 a) _
  have val : (T.det:ZMod 4)=2 := by
    have mapdet := (Int.castRingHom (ZMod 4)).map_det T
    change (T.det:ZMod 4)=(T.map _).det at mapdet
    rwa [lift,hd] at mapdet
  have cong : T.det ≡ 2 [ZMOD 4] := (ZMod.intCast_eq_intCast_iff _ _ 4).mp (by simpa using val)
  let d := DeterminantImage.defect (M.map reduce4)
  have image := (DeterminantImage.exact_image (M.map reduce4) hm T.det).mp ⟨T,red,rfl⟩
  change (if d=0 then Odd T.det else (2:ℤ)^d ∣ T.det) at image
  have dif := Int.modEq_iff_dvd.mp cong
  change d=1
  by_cases z : d=0
  · rw [if_pos z] at image; obtain ⟨a,ha⟩ := image; omega
  · rw [if_neg z] at image
    by_contra h
    have div := (pow_dvd_pow (2:ℤ) (show 2≤d by omega)).trans image
    norm_num at div; omega

def ones (R : Type*) [One R] (n : ℕ) : Sq n R := of fun _ _ => 1
theorem no_pq_at_ones (M : Sq 3 (ZMod 4)) (P Q : Sq 3 (ZMod 2))
    (h : M.map reduce4=P*ones _ 3*Q) : M.det≠(ones (ZMod 4) 3).permanent := by
  intro eq
  have hp : (ones (ZMod 4) 3).permanent=2 := by rw [per_three]; decide
  have bad := bad_point M (by decide) (eq.trans hp)
  have low : (ones (ZMod 2) 3).rank ≤ 1 := by
    convert! Matrix.rank_vecMulVec_le (fun _ : Fin 3 => (1:ZMod 2)) (fun _ : Fin 3 => (1:ZMod 2)) using 1
  have r := ((rank_mul_le_left (P*ones _ 3) Q).trans (rank_mul_le_right P (ones _ 3))).trans low
  unfold DeterminantImage.defect at bad; rw [h] at bad; omega

/-- This excludes arbitrary polynomial lifts once their mod-2 value at the all-ones input has the given form.
It therefore covers both ordinary and transposed affine changes of input. -/
theorem no_pq_pencil (M : Sq 3 (MvPolynomial (Ix 3) (ZMod 4))) (P Q : Sq 3 (ZMod 2))
    (h : (M.map (eval (fun _ => (1:ZMod 4)))).map reduce4=P*ones _ 3*Q) :
    M.det≠(generic (ZMod 4) 3).permanent := by
  intro eq
  apply no_pq_at_ones _ P Q h
  let ev := eval (fun _ : Ix 3 => (1:ZMod 4))
  change (ev.mapMatrix M).det=_
  rw [←RingHom.map_det,eq,per_three,per_three]
  dsimp [ev]
  simp [ones,generic]

#print axioms seven_witness
#print axioms bad_point
#print axioms no_pq_pencil
#print axioms two_exact
#print axioms grenet_det
end
end ModFourDC
