import HafnianWick
namespace HafnianMod
open Finset Matrix
variable {N : ℕ} {R : Type*} [CommRing R]
def ambientSign (T : Finset (Vertex N)) : R := ∏ i∈T,rankSign i univ
theorem ambientSign_sq (T : Finset (Vertex N)) : ambientSign T * ambientSign T=(1:R) := by
  simp only [ambientSign,←prod_mul_distrib,rankSign_sq,prod_const_one]
theorem rankSign_compl (i : Vertex N) (T : Finset (Vertex N)) :
    rankSign i (univ\T) = (rankSign i univ * rankSign i T : R) := by
  have hh : (rankSign i (univ\T) * rankSign i T : R)=rankSign i univ := prod_sdiff (subset_univ T)
  rw [←hh,mul_assoc,rankSign_sq,mul_one]
def dualPf (A : Matrix (Vertex N) (Vertex N) R) (T : Finset (Vertex N)) :=
  ambientSign T * pfOn A (univ\T)
theorem dual_insert (A U : Matrix (Vertex N) (Vertex N) R) (hu : U*skew A=1)
    {T : Finset (Vertex N)} {i : Vertex N} (hi : i∉T) :
    rankSign i T * dualPf A (insert i T) =
      ∑ j∈T,U i j * rankSign j T * dualPf A (T.erase j) := by
  have hs : i∈univ\T := by simp [hi]
  have hh := inverse_step A U hu (univ\T) hs
  have si : (univ\T).erase i=univ\insert i T := by ext v; simp [not_or]
  have sj (j : Vertex N) : insert j (univ\T) = univ\T.erase j := by
    ext v
    simp
    tauto
  have st : univ\(univ\T)=T := by ext v; simp
  rw [si,st] at hh
  simp only [rankSign_compl,sj] at hh
  calc _ = ambientSign T * ((rankSign i univ * rankSign i T) * pfOn A (univ\insert i T)) := by
             simp only [dualPf,ambientSign,prod_insert hi]; ring
       _ = _ := by
             rw [hh,mul_sum]
             apply sum_congr rfl
             intro j hj
             unfold dualPf
             have splitT : (ambientSign T : R)=rankSign j univ * ambientSign (T.erase j) :=
               (mul_prod_erase T _ hj).symm
             rw [splitT]
             linear_combination (norm := ring_nf)
               (ambientSign (T.erase j) * U i j * rankSign j T * pfOn A (univ\T.erase j)) * rankSign_sq (R:=R) j univ

/-- Principal complementary-minor Pfaffian identity in the fixed ambient ordering.
The proof takes the smallest missing vertex, so only the upper triangle of U enters. -/
theorem jacobi (A U : Matrix (Vertex N) (Vertex N) R) (hu : U*skew A=1)
    (T : Finset (Vertex N)) : dualPf A T = pfOn A univ * pfOn U T := by
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases ht : T.Nonempty
    · let i := T.min' ht
      have hi : i∈T := min'_mem T ht
      let D := T.erase i
      have hid : i∉D := notMem_erase i T
      have ins : insert i D=T := insert_erase hi
      have h₁ := dual_insert A U hu hid
      have h₂ := pf_insert U hid
      rw [ins] at h₁ h₂
      have recur (j : Vertex N) (hj : j∈D) : dualPf A (D.erase j) = pfOn A univ * pfOn U (D.erase j) :=
        ih _ (Finset.ssubset_of_subset_of_ssubset (erase_subset ..) (erase_ssubset hi))
      have upperU (j : Vertex N) (hj : j∈D) : skew U i j=U i j := by
        have ltij : i < j := lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm
        simp [skew,ltij]
      have hh : rankSign i D * dualPf A T = pfOn A univ * (rankSign i D * pfOn U T) := by
        rw [h₁,h₂,mul_sum]
        apply sum_congr rfl
        intro j hj
        rw [recur j hj,upperU j hj]
        ring
      calc _ = rankSign i D * (rankSign i D * dualPf A T) := by rw [←mul_assoc,rankSign_sq,one_mul]
           _ = _ := by rw [hh]; linear_combination (norm := ring_nf) (pfOn A univ * pfOn U T) * rankSign_sq (R:=R) i D
    · have he := not_nonempty_iff_eq_empty.mp ht
      simp [he,dualPf,ambientSign,pf_empty]

theorem common_host (A U : Matrix (Vertex N) (Vertex N) R) (hu : U*skew A=1)
    (F : Finset (Collision N)) (hg : ∀ p∈F,cross p) (hp : Partial univ (fixedEdges F)) :
    signedLayer A univ F =
      let K := fixedEdges F
      let T := ends K
      sign K * mass A K * compSign K (univ\T) * ambientSign T * pfOn A univ * pfOn U T := by
  let T := ends (fixedEdges F)
  have hh := jacobi A U hu T
  unfold dualPf at hh
  have replace : pfOn A (univ\T) = ambientSign T * (pfOn A univ * pfOn U T) := by
    rw [←hh,←mul_assoc,ambientSign_sq,one_mul]
  rw [layer_complement A univ F hg hp]
  change _ * pfOn A (univ\T) = _
  rw [replace]
  ring
end HafnianMod
