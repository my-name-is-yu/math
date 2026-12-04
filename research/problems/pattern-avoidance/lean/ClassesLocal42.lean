import ClassesTarget41
namespace PermanentMod.Cycle42
open Equiv Finset PermanentMod.Frame41
noncomputable section
open scoped Classical

/-- An inversion crosses every nontrivial bipartition of the positions. -/
def Connected {k : ℕ} (τ : Perm (Fin k)) :=
  ∀ S : Finset (Fin k), S.Nonempty → (∃ j, j ∉ S) →
    ∃ i j, i<j ∧ τ j<τ i ∧ ((i∈S ∧ j∉S) ∨ (j∈S ∧ i∉S))

theorem local_span {k : ℕ} (τ : Perm (Fin k)) (con : Connected τ) (c : Fin k → ℕ)
    (near : ∀ i j, i<j → τ j<τ i → c i ≤ c j+1 ∧ c j ≤ c i+1)
    (a b : Fin k) : c b < c a+k := by
  have fill (x : ℕ) (lo : c a ≤ x) (hi : x ≤ c b) : x ∈ univ.image c := by
    by_contra miss
    have ne (j) : c j ≠ x := fun eq => miss (mem_image.mpr ⟨j,mem_univ _,eq⟩)
    let S := univ.filter fun j => c j < x
    have ha : a∈S := mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne lo (ne a)⟩
    have hb : b∉S := fun h => (not_lt_of_ge hi) (mem_filter.mp h).2
    obtain ⟨i,j,ij,inv,h⟩ := con S ⟨a,ha⟩ ⟨b,hb⟩
    have h1:=ne i; have h2:=ne j
    have bd:=near i j ij inv
    simp only [S,mem_filter,mem_univ,true_and] at h
    omega
  have sub : Icc (c a) (c b) ⊆ univ.image c := fun x hx => fill x (mem_Icc.mp hx).1 (mem_Icc.mp hx).2
  have z := (card_le_card sub).trans (card_image_le (s:=univ) (f:=c))
  simp only [Nat.card_Icc,card_univ,Fintype.card_fin] at z
  have := a.isLt
  omega

/-- The two inversions in 2143 can lie in arbitrarily distant cells. -/
theorem split_span (D : ℕ) :
    ∃ (τ : Perm (Fin 4)) (c : Fin 4 → ℕ), Cert.word τ = [1,0,3,2] ∧
      (∀ i j, i<j → τ j<τ i → c i=c j) ∧ c 0+D<c 3 := by
  let τ : Perm (Fin 4) := Cert.mkPerm (![1,0,3,2]) (![1,0,3,2]) (by decide) (by decide)
  have block : ∀ i j : Fin 4, i<j → τ j<τ i → (i.val<2 ↔ j.val<2) := by decide
  refine ⟨τ,fun i => if i.val<2 then 0 else D+1,by decide,?_,?_⟩
  · intro i j h g
    dsimp only
    simp only [propext (block i j h g)]
  · change (if 0<2 then 0 else D+1)+D < (if 3<2 then 0 else D+1)
    norm_num

def easyWords : List (List ℕ) := [[0],[0,1],[1,0],[0,2,1],[1,0,2],[1,2,0],[2,0,1]]
def easy {k} (τ : Perm (Fin k)) := Cert.word τ ∈ easyWords
def hard {k} (τ : Perm (Fin k)) := 3 ≤ k ∧ Cert.word τ ∉ easyWords

theorem dichotomy {k : ℕ} (τ : Perm (Fin k)) (hk : 0<k) :
    (easy τ ∨ hard τ) ∧ ¬(easy τ ∧ hard τ) := by
  have small : k<3 → easy τ := by
    intro h; have hk' : k=1 ∨ k=2 := by omega
    rcases hk' with rfl|rfl
    · exact (show (List.range 1).permutations' ⊆ easyWords by decide) (List.mem_permutations'.mpr (Cert.word_perm τ))
    · exact (show (List.range 2).permutations' ⊆ easyWords by decide) (List.mem_permutations'.mpr (Cert.word_perm τ))
  unfold hard easy at *
  by_cases e : Cert.word τ ∈ easyWords
  · simp [e]
  · have := le_of_not_gt (fun h => e (small h)); simp [e,this]
#print axioms local_span
#print axioms dichotomy
end
end PermanentMod.Cycle42
