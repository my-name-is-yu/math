import PermanentChains

noncomputable section
namespace PermanentMod.Shape
open Finset Equiv WeightedCSP.Factors
variable {a N : ℕ}

abbrev Vars (a : ℕ) := Fin a ⊕ Fin a
abbrev Checks (E : Pattern a) := ↥E.val ⊕ ↥E.val
def endpoint (E : Pattern a) : Checks E × Bool → Vars a
  | (.inl e,false) => .inl e.val.1
  | (.inl e,true) => .inl e.val.2
  | (.inr e,false) => .inr e.val.1
  | (.inr e,true) => .inr e.val.2

theorem covers (E : Pattern a) : Function.Surjective (endpoint E) := by
  have has (i : Fin a) : (∃ p ∈ E.val, p.1=i) ∨ (∃ p ∈ E.val,p.2=i) := by
    have h : i ∈ vertices E.val := by rw [E.property]; exact mem_univ i
    simpa [vertices] using h
  rintro (i|i)
  all_goals rcases has i with ⟨p,hp,rfl⟩|⟨p,hp,rfl⟩
  · exact ⟨(.inl ⟨p,hp⟩,false),rfl⟩
  · exact ⟨(.inl ⟨p,hp⟩,true),rfl⟩
  · exact ⟨(.inr ⟨p,hp⟩,false),rfl⟩
  · exact ⟨(.inr ⟨p,hp⟩,true),rfl⟩

def extra (E : Pattern a) (v : Vars a) := Fintype.card {p // endpoint E p=v} - 1

def slots (E : Pattern a) : Checks E × Bool ≃ Chain.Port (extra E) :=
  (sigmaFiberEquiv (endpoint E)).symm.trans (sigmaCongrRight (fun i =>
    Fintype.equivFinOfCardEq (by
      obtain ⟨p,h⟩ := covers E i
      have pos := Fintype.card_pos_iff.mpr (show Nonempty {p // endpoint E p=i} from ⟨p,h⟩)
      dsimp [extra]; omega)))

@[simp] theorem slots_vertex (E : Pattern a) (p) : (slots E p).1=endpoint E p := rfl

def turn (π : Perm (Fin a)) : Perm (Vars a) where
  toFun | .inl i => .inr i | .inr i => .inl (π i)
  invFun | .inr i => .inl i | .inl i => .inr (π.symm i)
  left_inv := by rintro (i|i) <;> simp
  right_inv := by rintro (i|i) <;> simp

def unaryPair (B U : Square N ℤ) : Vars a → Fin N → Fin N → ℤ
  | .inl _ => B
  | .inr _ => U

def order (E : Pattern a) : Checks E → Fin N → Fin N → ℤ
  | .inl _, x,y => if x<y then 1 else 0
  | .inr _, x,y => if y<x then 1 else 0

def tables (B U : Square N ℤ) (E : Pattern a) (π : Perm (Fin a)) :=
  Chain.tables (extra E) (turn π) (slots E) (unaryPair B U) (order E)

theorem var_count (E : Pattern a) : Chain.nVar (extra E)=4*E.val.card := by
  rw [Chain.nVar,←Fintype.card_congr (slots E)]
  simp [Checks]; omega

theorem fac_count (E : Pattern a) : Chain.nFac (C:=Checks E) (extra E)=6*E.val.card := by
  have h := Fintype.card_congr (Chain.tailPort (extra E))
  change Fintype.card (Chain.Arc (extra E) ⊕ Checks E)=_
  rw [Fintype.card_sum,h,← Chain.nVar, var_count]
  simp [Checks]; omega

theorem occurrence (B U : Square N ℤ) (E : Pattern a) (π : Perm (Fin a)) :
    OccurrenceLE (tables B U E π) 3 := Chain.degree _ _ _ _ _

theorem width (B U : Square N ℤ) (E : Pattern a) (π : Perm (Fin a)) {w : ℕ}
    (hB : ∀ i j, |B i j|≤(2:ℤ)^w) (hU : ∀ i j, |U i j|≤(2:ℤ)^w) :
    BitsLE (tables B U E π) w := by
  apply Chain.bits
  · rintro (i|i) <;> assumption
  · rintro (e|e) i j <;> dsimp [order] <;> split <;> simp [one_le_pow₀ (by norm_num : (1:ℤ)≤2)]

def assignments : ((Fin a→Fin N) × (Fin a→Fin N)) ≃ (Vars a→Fin N) where
  toFun p := Sum.elim p.1 p.2
  invFun z := (z ∘ Sum.inl,z ∘ Sum.inr)
  left_inv _ := rfl
  right_inv _ := funext (by rintro (i|i) <;> rfl)

theorem value (B U : Square N ℤ) (E : Pattern a) (π : Perm (Fin a)) :
    WeightedCSP.Factors.value (tables B U E π) = piece B U E.val π := by
  rw [tables,Chain.value_eq,← Equiv.sum_comp assignments,Fintype.sum_prod_type]
  unfold piece
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  unfold Chain.original
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  change ((∏ i, B (x i) (y i))*(∏ i, U (y i) (x (π i))))*
    ((∏ e : ↥E.val, if x e.val.1 < x e.val.2 then (1:ℤ) else 0)*
     ∏ e : ↥E.val, if y e.val.2 < y e.val.1 then (1:ℤ) else 0)=_
  by_cases h : comparison E.val x y
  · simp [h,fun e : ↥E.val => (h e.val e.property).1,fun e : ↥E.val => (h e.val e.property).2]
  · rw [if_neg h]; unfold comparison at h; push Not at h
    obtain ⟨e,he,hh⟩ := h
    by_cases le : x e.1<x e.2
    · have zero : (∏ p : ↥E.val, if y p.val.2 < y p.val.1 then (1:ℤ) else 0)=0 :=
        prod_eq_zero (mem_univ (⟨e,he⟩ : ↥E.val)) (if_neg (not_lt.mpr (hh le)))
      rw [zero]; simp
    · have zero : (∏ p : ↥E.val, if x p.val.1 < x p.val.2 then (1:ℤ) else 0)=0 :=
        prod_eq_zero (mem_univ (⟨e,he⟩ : ↥E.val)) (if_neg le)
      rw [zero]; simp

end PermanentMod.Shape
