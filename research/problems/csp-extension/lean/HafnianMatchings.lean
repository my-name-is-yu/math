import HafnianExpansion

namespace HafnianMod
open Finset
variable {N : ℕ}
theorem mem_upper {S : Finset (Vertex N)} {e : Edge N} :
    e∈upper S ↔ e.1∈S ∧ e.2∈S ∧ e.1<e.2 := by simp [upper,and_assoc]
theorem mem_ends {K : Finset (Edge N)} {v : Vertex N} :
    v∈ends K ↔ ∃ e∈K,inc v e := by
  simp only [ends,mem_union,mem_image,inc]
  grind
theorem each_end {K : Finset (Edge N)} {e : Edge N} (he : e∈K) :
    e.1∈ends K ∧ e.2∈ends K :=
  ⟨mem_ends.mpr ⟨e,he,Or.inl rfl⟩,mem_ends.mpr ⟨e,he,Or.inr rfl⟩⟩
theorem sum_endpoints {S : Finset (Vertex N)} {M : Finset (Edge N)}
    (hM : M ⊆ upper S) {R : Type*} [AddCommMonoid R] (f : Vertex N → R) :
    ∑ v ∈ S, ∑ _e ∈ M.filter (inc v), f v = ∑ e ∈ M,(f e.1 + f e.2) := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨h₁,h₂,hlt⟩ := mem_upper.mp (hM he)
  have step (v : Vertex N) : (if inc v e then f v else 0) =
      (if v=e.1 then f v else 0)+(if v=e.2 then f v else 0) := by
    unfold inc
    split_ifs <;> grind
  simp [step,sum_add_distrib,h₁,h₂]
theorem twice_card_matching {S : Finset (Vertex N)} {M : Finset (Edge N)}
    (h : M∈matchings S) : S.card=2*M.card := by
  obtain ⟨hM,hc⟩ := (matching_iff ..).mp h
  have he := sum_endpoints hM (fun _ => (1:ℕ))
  simpa [Nat.mul_comm] using (show ∑ _v ∈ S,(1:ℕ) = ∑ _e ∈ M,(1+1:ℕ) from
    (sum_congr rfl (fun v hv => by simp [hc v hv])).symm.trans he)
theorem hafOn_odd {R : Type*} [CommSemiring R] (A : Matrix (Vertex N) (Vertex N) R)
    (S : Finset (Vertex N)) (ho : Odd S.card) : hafOn A S=0 := by
  apply Finset.sum_eq_zero
  intro M hm
  obtain ⟨j,hj⟩ := ho
  have hh := twice_card_matching hm
  omega
theorem haf_congr_upper {R : Type*} [CommSemiring R] {A B : Matrix (Vertex N) (Vertex N) R}
    (h : ∀ i j,i<j → A i j=B i j) : haf A=haf B := by
  apply sum_congr rfl
  intro M hM
  apply prod_congr rfl
  intro e he
  exact h _ _ (mem_upper.mp (((matching_iff ..).mp hM).1 he)).2.2

/-- Each collision names exactly the two oriented edges that must occur. -/
theorem layer_condition {F : Finset (Collision N)} {M : Finset (Edge N)} :
    F ⊆ crossings M ↔ (∀ p∈F,cross p) ∧ fixedEdges F⊆M := by
  simp only [crossings,fixedEdges,subset_iff,mem_filter,mem_product]
  grind

def Partial (S : Finset (Vertex N)) (K : Finset (Edge N)) :=
  K⊆upper S ∧ ∀ v,(K.filter (inc v)).card≤1
theorem partial_of_subset {S : Finset (Vertex N)} {K M : Finset (Edge N)}
    (hm : M∈matchings S) (hk : K⊆M) : Partial S K := by
  obtain ⟨hM,hc⟩ := (matching_iff ..).mp hm
  refine ⟨hk.trans hM,fun v => ?_⟩
  by_cases hv : v∈S
  · exact (card_le_card (filter_subset_filter _ hk)).trans (hc v hv).le
  · have hz : K.filter (inc v)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he,hi⟩ := mem_filter.mp he
      obtain ⟨h₁,h₂,_⟩ := mem_upper.mp (hM (hk he))
      rcases hi with h|h <;> grind
    simp [hz]
theorem card_inc_on {S : Finset (Vertex N)} {K : Finset (Edge N)}
    (hp : Partial S K) {v : Vertex N} (hv : v∈ends K) : (K.filter (inc v)).card=1 := by
  obtain ⟨e,he,hi⟩ := mem_ends.mp hv
  have := card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hi⟩⟩
  have := hp.2 v
  omega
theorem inc_off {K : Finset (Edge N)} {v : Vertex N} (hv : v∉ends K) :
    K.filter (inc v)=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  exact hv (mem_ends.mpr ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩)

theorem restrict_matching {S : Finset (Vertex N)} {K M : Finset (Edge N)}
    (hm : M∈matchings S) (hk : K⊆M) : M\K∈matchings (S\ends K) := by
  obtain ⟨hM,hc⟩ := (matching_iff ..).mp hm
  have hp := partial_of_subset hm hk
  have hon {v : Vertex N} (hv : v∈ends K) (hs : v∈S) :
      K.filter (inc v)=M.filter (inc v) :=
    eq_of_subset_of_card_le (filter_subset_filter _ hk) (by rw [card_inc_on hp hv,hc v hs])
  refine (matching_iff ..).mpr ⟨?_,?_⟩
  · intro e he
    obtain ⟨em,ek⟩ := mem_sdiff.mp he
    obtain ⟨ha,hb,hab⟩ := mem_upper.mp (hM em)
    have free (v : Vertex N) (hs : v∈S) (hi : inc v e) : v∉ends K := by
      intro hv
      have hh : e ∈ K.filter (inc v) := (hon hv hs) ▸ mem_filter.mpr ⟨em,hi⟩
      exact ek (mem_filter.mp hh).1
    exact mem_upper.mpr ⟨mem_sdiff.mpr ⟨ha,free _ ha (Or.inl rfl)⟩,
      mem_sdiff.mpr ⟨hb,free _ hb (Or.inr rfl)⟩,hab⟩
  · intro v hv
    obtain ⟨vs,vk⟩ := mem_sdiff.mp hv
    have same : (M\K).filter (inc v)=M.filter (inc v) := by
      ext e
      simp only [mem_filter,mem_sdiff]
      have nh (hi : inc v e) (he : e∈K) := vk (mem_ends.mpr ⟨e,he,hi⟩)
      tauto
    rw [same,hc v vs]

theorem extend_matching {S : Finset (Vertex N)} {K L : Finset (Edge N)}
    (hp : Partial S K) (hl : L∈matchings (S\ends K)) : K∪L∈matchings S := by
  obtain ⟨hL,hc⟩ := (matching_iff ..).mp hl
  refine (matching_iff ..).mpr ⟨union_subset hp.1 (fun e he => ?_),?_⟩
  · obtain ⟨ha,hb,hab⟩ := mem_upper.mp (hL he)
    exact mem_upper.mpr ⟨(mem_sdiff.mp ha).1,(mem_sdiff.mp hb).1,hab⟩
  · intro v hv
    rw [filter_union]
    by_cases vk : v∈ends K
    · have hh : v∉ends L := by
        rintro h
        obtain ⟨e,he,hi⟩ := mem_ends.mp h
        obtain ⟨ha,hb,_⟩ := mem_upper.mp (hL he)
        rcases hi with h|h
        · exact (mem_sdiff.mp ha).2 (h ▸ vk)
        · exact (mem_sdiff.mp hb).2 (h ▸ vk)
      simp [inc_off hh,card_inc_on hp vk]
    · simp [inc_off vk,hc v (mem_sdiff.mpr ⟨hv,vk⟩)]
theorem separate {S : Finset (Vertex N)} {K L : Finset (Edge N)}
    (hl : L∈matchings (S\ends K)) : Disjoint K L := by
  refine disjoint_left.mpr fun e ek el => ?_
  have h := mem_upper.mp (((matching_iff ..).mp hl).1 el)
  exact (mem_sdiff.mp h.1).2 (each_end ek).1
end HafnianMod
