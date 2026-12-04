import Core.LocalSignExpansion
set_option backward.isDefEq.respectTransparency false
namespace LocalSignMatching
open Finset Equiv
noncomputable section
variable {n : ℕ}
/-- A sign for each row strictly between the two endpoints. -/
def inside (p : Fin n) (e : E n) : ℤ := if e.1<p ∧ p<e.2 then -1 else 1
def gap (s : Finset (Fin n)) (e : E n) : ℤ := ∏ p ∈ s,inside p e
/-- Future edges have larger left endpoints. Such an edge crosses the
current edge iff it contains its right endpoint strictly inside. -/
def crosses (p : Fin n) (es : List (E n)) : ℤ := (es.map (inside p)).prod
def epsilon (s : Finset (Fin n)) : List (E n) → ℤ
  | [] => 1
  | e::es => gap s e*crosses e.2 es*epsilon s es
private theorem cross_square (p : Fin n) (es : List (E n)) :
    crosses p es*crosses p es=1 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (inside p e*crosses p es)*(inside p e*crosses p es)=1
    unfold inside; split_ifs <;> nlinarith

private theorem eps_insert (p : Fin n) (s : Finset (Fin n)) (hp : p∉s) (es : List (E n)) :
    epsilon (insert p s) es=crosses p es*epsilon s es := by
  induction es with
  | nil => simp [epsilon,crosses]
  | cons e es ih =>
    simp only [epsilon,gap,prod_insert hp,ih]
    change _=(inside p e*crosses p es)*_
    ring

private theorem crosses_before (p : Fin n) (es : List (E n))
    (least : ∀ e∈es,p<e.1) : crosses p es=1 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change inside p e*crosses p es=1
    rw [ih (fun f hf => least f (by simp [hf]))]
    simp [inside,(least e (by simp)).not_gt]

private theorem gap_at_min (s : Finset (Fin n)) (a j : Fin n) (am : a∈s)
    (least : ∀ p∈s,a≤p) : gap s (a,j)=pref (s.erase a) id j := by
  unfold gap
  conv_lhs => rw [←insert_erase am]
  rw [prod_insert (notMem_erase _ _)]
  simp only [inside,lt_irrefl,false_and,if_false,one_mul,pref]
  apply prod_congr rfl; intro p hp
  have lt := lt_of_le_of_ne (least p (mem_erase.mp hp).2) (mem_erase.mp hp).1.symm
  simp [lt,below]

/-- The recursion produces precisely the gap and crossing signs in the question. -/
theorem coefficient (l : ℕ) (s : Finset (Fin n)) (t : Term n) (ht : t∈terms l s) :
    t.1=epsilon s t.2 := by
  induction l generalizing s t with
  | zero => simp [terms] at ht; subst t; rfl
  | succ l ih =>
    by_cases ne : s.Nonempty
    · let a := s.min' ne
      let u := s.erase a
      have am : a∈s := min'_mem s ne
      have su : insert a u=s := insert_erase am
      have left (p : Fin n) (hp : p∈u) : a<p :=
        lt_of_le_of_ne (min'_le s p (mem_erase.mp hp).2) (mem_erase.mp hp).1.symm
      have small_cross (es : List (E n)) (supp : ∀ p∈endpoints es,p∈u) : crosses a es=1 :=
        crosses_before a es (fun e he => left _ (supp _ (List.mem_flatMap.mpr ⟨e,he,by simp⟩)))
      have erase_a (es : List (E n)) (supp : ∀ p∈endpoints es,p∈u) : epsilon s es=epsilon u es := by
        rw [←su,eps_insert _ _ (notMem_erase _ _),small_cross es supp,one_mul]
      rw [terms,dif_pos ne] at ht
      rcases List.mem_append.mp ht with old|added
      · rw [erase_a _ (terms_matching l u t old).2.1]; exact ih u t old
      · obtain ⟨j,hj,inMap⟩ := List.mem_flatMap.mp added
        have ju : j∈u := mem_toList.mp hj
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp inMap
        have sub := (terms_matching l (u.erase j) z hz).2.1
        change pref u id j*z.1=gap s (a,j)*crosses j z.2*epsilon s z.2
        rw [gap_at_min s a j am (fun p hp => min'_le s p hp),erase_a _ (fun p hp => (mem_erase.mp (sub _ hp)).2)]
        have ej := eps_insert j (u.erase j) (notMem_erase j u) z.2
        rw [insert_erase ju] at ej
        rw [ej,ih _ z hz]
        have sq := cross_square j z.2
        linear_combination -(pref u id j * epsilon (u.erase j) z.2)*sq
    · simp [terms,ne] at ht; subst t; rfl

theorem sorted_edges (l : ℕ) (s : Finset (Fin n)) (t : Term n) (ht : t∈terms l s) :
    t.2.Pairwise (fun e f => e.1<f.1) := by
  induction l generalizing s t with
  | zero => simp [terms] at ht; subst t; simp
  | succ l ih =>
    by_cases ne : s.Nonempty
    · let a := s.min' ne
      let u := s.erase a
      rw [terms,dif_pos ne] at ht
      rcases List.mem_append.mp ht with old|added
      · exact ih u t old
      · obtain ⟨j,hj,inMap⟩ := List.mem_flatMap.mp added
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp inMap
        change ((a,j)::z.2).Pairwise _
        apply List.pairwise_cons.mpr
        refine ⟨?_,ih _ _ hz⟩
        intro f hf
        have h := (terms_matching l (u.erase j) z hz).2.1 f.1 (List.mem_flatMap.mpr ⟨f,hf,by simp⟩)
        have h' := mem_erase.mp (mem_erase.mp h).2
        exact lt_of_le_of_ne (min'_le s _ h'.2) h'.1.symm
    · simp [terms,ne] at ht; subst t; simp

theorem full_gap (e : E n) : gap univ e=(-1:ℤ)^(e.2.val-e.1.val-1) := by
  classical
  simp only [gap,inside,Finset.prod_ite,prod_const,one_pow,mul_one]
  congr 1
  have eq : univ.filter (fun p : Fin n => e.1<p ∧ p<e.2)=Ioo e.1 e.2 := by ext p; simp
  rw [eq,Fin.card_Ioo]

/-- Count geometrical crossings once, using the canonical order of left endpoints. -/
def crossingCount : List (E n) → ℕ
  | [] => 0
  | e::es => (es.filter (fun f => decide (e.1<f.1 ∧ f.1<e.2 ∧ e.2<f.2))).length + crossingCount es

def gapCount (es : List (E n)) : ℕ := (es.map (fun e => e.2.val-e.1.val-1)).sum

private theorem crossings_power (e : E n) (es : List (E n)) (left : ∀ f∈es,e.1<f.1) :
    crosses e.2 es=(-1:ℤ)^(es.filter (fun f => decide (e.1<f.1 ∧ f.1<e.2 ∧ e.2<f.2))).length := by
  induction es with
  | nil => simp [crosses]
  | cons f es ih =>
    have lt := left f (by simp)
    have sub := ih (fun g hg => left g (by simp [hg]))
    change inside e.2 f*crosses e.2 es=_
    by_cases inside' : f.1<e.2 ∧ e.2<f.2
    · simp [inside,lt,inside',sub,pow_succ]
    · simp [inside,lt,inside',sub]

theorem epsilon_closed (es : List (E n)) (h : es.Pairwise (fun e f => e.1<f.1)) :
    epsilon univ es=(-1:ℤ)^(crossingCount es+gapCount es) := by
  induction es with
  | nil => simp [epsilon,crossingCount,gapCount]
  | cons e es ih =>
    obtain ⟨left,sorted⟩ := List.pairwise_cons.mp h
    rw [epsilon,full_gap,crossings_power e es left,ih sorted]
    simp only [crossingCount,gapCount,List.map_cons,List.sum_cons,←pow_add]
    congr 1; omega

/-- Mathlib's permanent indexes its products by columns. Transposition gives the
row-image convention A(i,σ(i)) without changing the permanent. -/
theorem permanent_rows (A : Matrix (Fin n) (Fin n) ℤ) :
    A.permanent=∑ j : Fin (terms n univ).length,
      let t := (terms n univ).get j
      t.1*(-2:ℤ)^t.2.length*∑ σ:P n,selected t.2 σ*(σ.sign:ℤ)*∏ i,A i (σ i) := by
  simpa [pinnedDet,Matrix.transpose_apply] using permanent_exact A.transpose

#print axioms coefficient
#print axioms sorted_edges
#print axioms epsilon_closed
#print axioms full_gap
#print axioms permanent_rows
end
end LocalSignMatching
