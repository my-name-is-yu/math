import Core.ForestColor
import Mathlib.Data.Prod.Lex
namespace ForestMerge
open Finset Equiv
noncomputable section
open Classical
variable {n : ℕ}
def below (T : Finset (Fin n)) (f : Fin n → ℕ) (i : Fin n) := T.filter (fun j=>f j < f i)

/-- Amalgamate two strict orders that agree on their overlap. Both orders are
preserved exactly, including old points on different already assembled strips. -/
theorem merge (S T : Finset (Fin n)) (f g : Fin n → ℕ)
    (agree : ∀ i∈S∩T,∀ j∈S∩T,f i < f j ↔ g i < g j) :
    ∃ h : Fin n → ℕ, Function.Injective h ∧
      (∀ i∈S,∀ j∈S,f i < f j → h i < h j) ∧
      (∀ i∈T,∀ j∈T,g i < g j → h i < h j) := by
  let K:=S∩T
  let cut (i : Fin n):=if i∈S then (below K f i).card else (below K g i).card
  let side (i : Fin n):=if i∈K then 2 else if i∈S then 0 else 1
  let pos (i : Fin n):=if i∈S then f i else g i
  let key (i : Fin n) : ℕ ×ₗ (ℕ ×ₗ ℕ) := toLex (cut i,toLex (side i,pos i))
  have cf (i) (m:i∈S) : cut i=(below K f i).card := by simp [cut,m]
  have cg (i) (m:i∈T) : cut i=(below K g i).card := by
    by_cases e:i∈S
    · rw [cf i e];congr 1;ext j;simp only [below,mem_filter]
      exact and_congr_right (fun z=> agree j z i (mem_inter.mpr ⟨e,m⟩))
    · simp [cut,e]
  have weak (l : Fin n → ℕ) {i j} (z:l i < l j) : below K l i⊆below K l j :=
    fun _ h=>mem_filter.mpr ⟨(mem_filter.mp h).1,((mem_filter.mp h).2.trans z)⟩
  have strict (l : Fin n → ℕ) {i j} (iK:i∈K) (z:l i < l j) :
      (below K l i).card < (below K l j).card := by
    apply card_lt_card;apply ssubset_iff_subset_ne.mpr;refine ⟨weak l z,?_⟩
    intro e;have m:i∈below K l j:=mem_filter.mpr ⟨iK,z⟩
    rw [←e] at m;exact (lt_irrefl _) (mem_filter.mp m).2
  have sf (i) (m:i∈S) : pos i=f i := by simp [pos,m]
  have sg (i) (m:i∈T) (k:i∉K) : pos i=g i := by
    have no:i∉S:=fun h=>k (mem_inter.mpr ⟨h,m⟩);simp [pos,no]
  have monoF {i j} (si:i∈S) (sj:j∈S) (l:f i < f j) : key i < key j := by
    simp only [key,Prod.Lex.toLex_lt_toLex,cf i si,cf j sj,sf i si,sf j sj]
    by_cases ik:i∈K
    · exact Or.inl (strict f ik l)
    · have u:=card_le_card (weak f l)
      rcases u.lt_or_eq with h|h
      · exact Or.inl h
      · refine Or.inr ⟨h,?_⟩;by_cases jk:j∈K <;> simp [side,ik,jk,si,sj,l]
  have monoG {i j} (ti:i∈T) (tj:j∈T) (l:g i < g j) : key i < key j := by
    simp only [key,Prod.Lex.toLex_lt_toLex,cg i ti,cg j tj]
    by_cases ik:i∈K
    · exact Or.inl (strict g ik l)
    · have u:=card_le_card (weak g l)
      rcases u.lt_or_eq with h|h
      · exact Or.inl h
      · refine Or.inr ⟨h,?_⟩
        have si:i∉S:=fun h=>ik (mem_inter.mpr ⟨h,ti⟩)
        by_cases jk:j∈K
        · simp [side,ik,jk,si]
        · have sj:j∉S:=fun h=>jk (mem_inter.mpr ⟨h,tj⟩)
          simp [side,ik,jk,si,sj,pos,l]
  let finer (i : Fin n) : (ℕ ×ₗ (ℕ ×ₗ ℕ)) ×ₗ Fin n := toLex (key i,i)
  let r:=(Tuple.sort finer).symm
  have inj : Function.Injective finer:=fun i j h=>congrArg (fun k=> (ofLex k).2) h
  have mono:=(Tuple.monotone_sort finer).strictMono_of_injective (inj.comp (Tuple.sort finer).injective)
  have compare {i j} (h:key i < key j) : r i < r j := by
    apply mono.lt_iff_lt.mp;simpa [r,finer,Prod.Lex.toLex_lt_toLex] using (Or.inl h : key i < key j ∨ key i=key j ∧ i < j)
  exact ⟨fun i=>(r i).val,Fin.val_injective.comp r.injective,fun _ i _ j h=>compare (monoF i j h),
    fun _ i _ j h=>compare (monoG i j h)⟩
end
end ForestMerge
