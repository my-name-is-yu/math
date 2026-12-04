import HafnianLaplace
namespace HafnianMod
open Finset Matrix
variable {N : ℕ} {R : Type*} [CommRing R]
theorem rankSign_erase (i : Vertex N) {j : Vertex N} {S : Finset (Vertex N)} (hj : j∈S) :
    rankSign i (S.erase j) = (rankSign i S * pre i j : R) := by
  have hh := mul_prod_erase S (fun v => (pre i v : R)) hj
  change _ = _ * pre i j
  unfold rankSign
  rw [←hh]
  rw [mul_comm (pre i j),mul_assoc,pre_sq,mul_one]
theorem pf_erase_expand (A : Matrix (Vertex N) (Vertex N) R) {S : Finset (Vertex N)}
    {i : Vertex N} (hi : i∈S) : pfOn A S =
    rankSign i (S.erase i) * ∑ l∈S.erase i,skew A i l * rankSign l (S.erase i) * pfOn A ((S.erase i).erase l) := by
  have hh := pf_insert A (S:=S.erase i) (notMem_erase i S)
  rw [insert_erase hi] at hh
  rw [←hh,←mul_assoc,rankSign_sq,one_mul]
def coTerm (A : Matrix (Vertex N) (Vertex N) R) (S : Finset (Vertex N)) (i j l : Vertex N) :=
  let T := (S.erase j).erase i
  skew A i j * rankSign j S * rankSign i T * (skew A i l * rankSign l T * pfOn A (T.erase l))
theorem pair_cancel (A : Matrix (Vertex N) (Vertex N) R) (S : Finset (Vertex N))
    {i j l : Vertex N} (hi : i∈S) (hj : j∈S) (hl : l∈S)
    (hij : i≠j) (hil : i≠l) (hjl : j≠l) :
    coTerm A S i j l + coTerm A S i l j=0 := by
  have ss : (((S.erase j).erase i).erase l)=(((S.erase l).erase i).erase j) := by
    ext x
    simp only [mem_erase]
    tauto
  have v : (pre i j * (pre l j * pre l i) : R) = -(pre i l * (pre j l * pre j i)) := by
    rcases lt_or_gt_of_ne hij with h₁|h₁ <;> rcases lt_or_gt_of_ne hil with h₂|h₂ <;>
      rcases lt_or_gt_of_ne hjl with h₃|h₃ <;> simp [pre,h₁,h₁.not_gt,h₂,h₂.not_gt,h₃,h₃.not_gt]
  have hii : (pre i i : R)=1 := by simp [pre]
  unfold coTerm
  simp only [ss,rankSign_erase _ (mem_erase.mpr ⟨hij,hi⟩),rankSign_erase _ (mem_erase.mpr ⟨hil,hi⟩),
    rankSign_erase _ hj,rankSign_erase _ hl,hii,mul_one]
  linear_combination (norm := ring_nf)
    (skew A i j * skew A i l * rankSign j S * rankSign l S * rankSign i S *
      pfOn A (((S.erase l).erase i).erase j)) * v

theorem repeated_row (A : Matrix (Vertex N) (Vertex N) R) (S : Finset (Vertex N))
    (i : Vertex N) (hi : i∈S) : ∑ j∈S,skew A i j * rankSign j S * pfOn A (S.erase j) = 0 := by
  let P := (S ×ˢ S).filter (fun p => p.1≠i ∧ p.2≠i ∧ p.1≠p.2)
  have exchange : ∑ p∈P,coTerm A S i p.1 p.2 = 0 := by
    apply sum_involution (fun p _ => p.swap)
    · intro p hp
      obtain ⟨⟨ja,la⟩,ji,li,jl⟩ := (show (p.1∈S ∧ p.2∈S) ∧ p.1≠i ∧ p.2≠i ∧ p.1≠p.2 from by simpa [P] using hp)
      exact pair_cancel A S hi ja la ji.symm li.symm jl
    · intro p hp _ h
      have hh := (mem_filter.mp hp).2.2.2
      exact hh (congrArg Prod.snd h)
    · intro _ _
      rfl
    · intro p hp
      obtain ⟨⟨a,b⟩,c,d,e⟩ := (show (p.1∈S ∧ p.2∈S) ∧ p.1≠i ∧ p.2≠i ∧ p.1≠p.2 from by simpa [P] using hp)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨b,a⟩,d,c,Ne.symm e⟩
  rw [←exchange]
  unfold P
  rw [sum_filter,Finset.sum_product]
  apply sum_congr rfl
  intro j hj
  by_cases ji : j=i
  · subst j
    simp [skew]
  · have h₀ : i∈S.erase j := mem_erase.mpr ⟨Ne.symm ji,hi⟩
    rw [pf_erase_expand A h₀,←mul_assoc,mul_sum]
    change ∑ l∈(S.erase j).erase i,coTerm A S i j l = _
    have same : (S.erase j).erase i = S.filter (fun l => l≠i ∧ j≠l) := by
      ext v
      simp [and_assoc,and_comm,ne_comm]
    rw [same,sum_filter]
    apply sum_congr rfl
    intro l _
    simp [ji]

def leftVec (A : Matrix (Vertex N) (Vertex N) R) (S : Finset (Vertex N)) (i : Vertex N) :=
  if i∈S then 0 else rankSign i S * pfOn A (insert i S)
def rightVec (A : Matrix (Vertex N) (Vertex N) R) (S : Finset (Vertex N)) (j : Vertex N) :=
  if j∈S then rankSign j S * pfOn A (S.erase j) else 0
theorem gaussian (A : Matrix (Vertex N) (Vertex N) R) (S : Finset (Vertex N)) :
    leftVec A S = (skew A : Matrix (Vertex N) (Vertex N) R) *ᵥ rightVec A S := by
  funext i
  simp only [Matrix.mulVec,dotProduct,rightVec,mul_ite,mul_zero,←mul_assoc]
  rw [sum_ite_mem_eq]
  by_cases h : i∈S
  · simpa only [leftVec,if_pos h] using (repeated_row A S i h).symm
  · simpa only [leftVec,if_neg h] using pf_insert A h

/-- Inverse contraction recovers a complementary Pfaffian from the next smaller
deletions. The same U works for every deletion set. -/
theorem inverse_step (A U : Matrix (Vertex N) (Vertex N) R) (hU : U * skew A=1)
    (S : Finset (Vertex N)) {i : Vertex N} (hi : i∈S) :
    rankSign i S * pfOn A (S.erase i) =
      ∑ j∈univ\S,U i j * (rankSign j S * pfOn A (insert j S)) := by
  have hh := congrArg (fun v => U *ᵥ v) (gaussian A S)
  rw [Matrix.mulVec_mulVec,hU,Matrix.one_mulVec] at hh
  have e := congrFun hh.symm i
  simp only [rightVec,if_pos hi,Matrix.mulVec,dotProduct,leftVec,mul_ite,mul_zero] at e
  rw [e]
  have ss : univ\S = univ.filter (fun j => j∉S) := by ext j; simp
  rw [ss,sum_filter]
  exact sum_congr rfl fun j _ => by by_cases h : j∈S <;> simp [h]
end HafnianMod
