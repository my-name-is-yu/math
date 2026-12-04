import GraphHomStatement

noncomputable section
namespace GraphHomCount
open WeightedCSP WeightedCSP.Factors Groundwork Finset
variable {v n m : ℕ}
def tables (H : Pattern v m) (A : Fin n → Fin n → ℤ) : Tables v n m :=
  fun j => ⟨(H.edge j).1,(H.edge j).2,(H.increasing j).le,A⟩

def partition (H : Pattern v m) (A : Fin n→Fin n→ℤ) :=
  ∑ f : Fin v→Fin n, ∏ j, A (f (H.edge j).1) (f (H.edge j).2)
theorem table_value (H : Pattern v m) (A : Fin n→Fin n→ℤ) :
    Factors.value (tables H A)=partition H A := rfl

def preserves (H : Pattern v m) (G : SimpleGraph (Fin n)) (f : Fin v→Fin n) :=
  ∀ j,G.Adj (f (H.edge j).1) (f (H.edge j).2)

def homEquiv (H : Pattern v m) (G : SimpleGraph (Fin n)) :
    {f : Fin v→Fin n // preserves H G f} ≃ (graph H).Hom G where
  toFun f := ⟨f.1,by
    rintro a b ⟨j,h|h⟩
    · simpa [h] using f.2 j
    · simpa [h] using (f.2 j).symm⟩
  invFun g := ⟨g,fun j => g.map_rel' (show (graph H).Adj (H.edge j).1 (H.edge j).2 from ⟨j,Or.inl rfl⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem count_eq (H : Pattern v m) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Factors.value (tables H (matrix G)) = (count H G:ℤ) := by
  classical
  rw [table_value,count,←Nat.card_congr (homEquiv H G),Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype]
  simp only [partition,Finset.card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro f _
  by_cases ok : preserves H G f
  · simp [matrix,ok,show ∀ j,G.Adj (f (H.edge j).1) (f (H.edge j).2) from ok]
  · have bad : ∃ j,¬G.Adj (f (H.edge j).1) (f (H.edge j).2) := Classical.not_forall.mp ok
    obtain ⟨j,hj⟩ := bad
    simp only [if_neg ok,Nat.cast_zero]
    exact prod_eq_zero (mem_univ j) (by simp [matrix,hj])

theorem occurrence (H : Pattern v m) (A : Fin n→Fin n→ℤ) {d : ℕ}
    (h : ∀ i, degree H i≤d) : OccurrenceLE (tables H A) d := h

end GraphHomCount
