import ClassesPad40
import ClassesSpiral39
namespace PermanentMod.Event40
open Equiv Finset
noncomputable section
open scoped Classical
variable {n : ℕ}

def binaryUnion (p q : Perm (Fin n)) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  if j=p i ∨ j=q i then 1 else 0

def SparseBinary (A : Matrix (Fin n) (Fin n) ℤ) := (∀ i j,A i j=0 ∨ A i j=1) ∧
  (∀ i,(univ.filter fun j => A i j≠0).card ≤2) ∧ (∀ j,(univ.filter fun i => A i j≠0).card ≤2)

theorem union_sparse (p q : Perm (Fin n)) : SparseBinary (binaryUnion p q) := by
  classical
  refine ⟨fun i j => ?_,fun i => ?_,fun j => ?_⟩
  · unfold binaryUnion; split <;> simp
  · apply (card_le_card (t:={p i,q i}) _).trans card_le_two
    intro j h; have := (mem_filter.mp h).2
    by_cases z : j=p i <;> simp_all [binaryUnion]
  · apply (card_le_card (t:={p.symm j,q.symm j}) _).trans card_le_two
    intro i h; have h := (mem_filter.mp h).2
    have z : j=p i ∨ j=q i := by by_cases z : j=p i <;> simp_all [binaryUnion]
    rcases z with rfl|rfl <;> simp

def perAvoid (good : Perm (Fin n) → Prop) (A : Matrix (Fin n) (Fin n) ℤ) :=
  ∑ p,if good p then ∏ i,A i (p i) else 0

def detAvoid (good : Perm (Fin n) → Prop) (A : Matrix (Fin n) (Fin n) ℤ) :=
  ∑ p,if good p then (p.sign : ℤ)*∏ i,A i (p i) else 0

private theorem union_prod (p q r : Perm (Fin n)) :
    (∏ i,binaryUnion p q i (r i))=if Pad.union p q r then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one (fun i _ => if_pos (h i))
  · change ¬∀ i,_ at h
    push_neg at h; obtain ⟨i,a,b⟩ := h
    exact prod_eq_zero (mem_univ i) (if_neg (not_or.mpr ⟨a,b⟩))

theorem count_union {α : Type*} [Fintype α] (f : α → Perm (Fin n)) (p q : Perm (Fin n))
    (good : Perm (Fin n) → Prop) (ok : α → Prop) [Fintype {x // ok x}]
    (inj : Function.Injective f) (decode : ∀ r, Pad.union p q r ↔ ∃ x, f x=r)
    (accept : ∀ x, good (f x) ↔ ok x) (sign : ∀ x,(f x).sign=1) :
    SparseBinary (binaryUnion p q) ∧ perAvoid good (binaryUnion p q)=(Fintype.card {x // ok x}:ℤ) ∧
    detAvoid good (binaryUnion p q)=(Fintype.card {x // ok x}:ℤ) := by
  refine ⟨union_sparse ..,?_,?_⟩
  all_goals
    let emb (x : {x // ok x}) := f x.val
    have hinj : Function.Injective emb := fun _ _ e => Subtype.ext (inj e)
    have card : (∑ _x : {x // ok x}, (1:ℤ))=(Fintype.card {x // ok x}:ℤ) := by simp
    rw [←card]
    symm
    apply Fintype.sum_of_injective emb hinj
    · intro r hr
      by_cases g : good r
      · have no : ¬Pad.union p q r := by
          rintro u; obtain ⟨x,rfl⟩ := (decode _).mp u
          exact hr ⟨⟨x,(accept x).mp g⟩,rfl⟩
        simp [g,union_prod,no]
      · simp [g]
    · intro x
      have yes : Pad.union p q (f x.val) := (decode _).mpr ⟨x.val,rfl⟩
      simp [emb,(accept _).mpr x.property,union_prod,yes,sign]

namespace Schedule
variable {v m : ℕ} (s : Schedule v m)
def lifted (x : Fin v → Bool) := Pad.lift (s.ordered x) (Pad.tail s.N)
def matrix1234 := binaryUnion (s.lifted zeroBit) (s.lifted (fun _=>true))

theorem reduction1234 :
    SparseBinary s.matrix1234 ∧ perAvoid Pad.avoids1234 s.matrix1234=(s.count:ℤ) ∧
    detAvoid Pad.avoids1234 s.matrix1234=(s.count:ℤ) := by
  apply count_union s.lifted _ _ _ s.independent
  · intro x y h
    apply s.ordered_injective
    apply Equiv.ext; intro i
    have eq := Equiv.congr_fun h (Pad.left i)
    change Pad.lift _ _ (Pad.left i)=Pad.lift _ _ (Pad.left i) at eq
    simp only [Pad.at_left] at eq
    exact Fin.rev_inj.mp (Sum.inl.inj (finSumFinEquiv.injective eq))
  · intro r; unfold lifted
    rw [Pad.union_lift]
    constructor
    · rintro ⟨u,ok,rfl⟩; obtain ⟨x,rfl⟩ := (s.respects_iff _).mp ok
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩; exact ⟨_,s.ordered_respects x,rfl⟩
  · intro x; exact (Pad.avoid_lift _ (Pad.tail_pos _)).trans (s.free_iff x)
  · intro x; exact (Pad.sign_lift _).trans (s.positive x)
end Schedule

theorem Bars.reduction1234 {v e w : ℕ} (b : Bars v e w) :
    SparseBinary b.schedule.matrix1234 ∧
    perAvoid Pad.avoids1234 b.schedule.matrix1234=(b.count:ℤ) ∧
    detAvoid Pad.avoids1234 b.schedule.matrix1234=(b.count:ℤ) := by
  simpa only [b.count_eq] using b.schedule.reduction1234

#print axioms Bars.reduction1234
end
end PermanentMod.Event40
