import Core.GridCycleSandwich

namespace CyclicGrid
open Equiv Finset AvoidanceClasses GridCycleWalls
noncomputable section
open Classical
universe u

/-- Removing wholly empty strips preserves the ungridded family in both
directions. Boundary maps may skip strips and may be constant. -/
theorem trim {a b a' b' n : ℕ} {M : Fin a → Fin b → Option Bool}
    {N : Fin a' → Fin b' → Option Bool}
    (r : Fin a ↪o Fin a') (c : Fin b ↪o Fin b')
    (keep : ∀ i j,N (r i) (c j)=M i j)
    (only : ∀ i j s,N i j=some s → (∃ u,r u=i) ∧ (∃ v,c v=j)) :
    grid N n=grid M n := by
  apply Finset.Subset.antisymm _ (grid_inclusion r c (fun i j s h => (keep i j).trans h))
  intro p hp;obtain ⟨x,y,h⟩ := (mem_filter.mp hp).2
  have occ (i) := h.2.2 i i rfl rfl
  have xs (i) : ∃ z,r z=x i := by
    obtain ⟨s,e,_⟩ := occ i;exact (only _ _ s e).1
  have ys (j) : ∃ z,c z=y j := by
    obtain ⟨i,rfl⟩ := p.surjective j;obtain ⟨s,e,_⟩ := occ i;exact (only _ _ s e).2
  choose u ux using xs;choose v vy using ys
  refine mem_filter.mpr ⟨mem_univ _,u,v,?_,?_,?_⟩
  · intro i j ij;apply r.le_iff_le.mp;rw [ux,ux];exact h.1 ij
  · intro i j ij;apply c.le_iff_le.mp;rw [vy,vy];exact h.2.1 ij
  · intro i j x' y'
    obtain ⟨s,cell,ord⟩ := h.2.2 i j (by rw [←ux,←ux,x']) (by rw [←vy,←vy,y'])
    refine ⟨s,?_,ord⟩;rw [←keep,ux,vy];exact cell

private theorem square_literals {n : ℕ} (m : Fin 16) (i j) :
    SignedSquare.compiled m (inputVars n) i j∈literals n ∧
    SignedSquare.signedBoard m (inputVars n) i j∈literals n := by
  let A := inputVars n
  let B := Av321Compiler.board A
  have pad {d r c : ℕ} (hr : r≤d) (hc : c≤d) (D : Matrix (Fin d) (Fin d) (Poly n))
      (l : ∀ i j,D i j∈literals n) (i j) : SignedSquare.board hr hc m D i j∈literals n := by
    change SignedSquare.block m D ((MonotoneSquare.place hr).symm i) ((MonotoneSquare.place hc).symm j) ∈ _
    cases (MonotoneSquare.place hr).symm i <;> cases (MonotoneSquare.place hc).symm j <;> simp only [SignedSquare.block]
    all_goals first | apply l | exact zero_lit n | split <;> first | exact zero_lit n | exact unit_lit n false
  constructor
  · apply pad;intro x y;exact base_lit n _ _
  · apply normalize_lit;apply pad;intro x y;exact twist_lit B (base_lit n) _ _

theorem square_target (m : Fin 16) (n : ℕ) : Target.{u} (squareMask m) n := by
  obtain ⟨v,w⟩ := square_reduction m (inputVars n)
  refine ⟨_,?_,project _ _ _ (fun i j => (square_literals m i j).1)
    (fun i j => (square_literals m i j).2) v w⟩
  have size := base_size (inputVars n)
  change Av321Compiler.boardSize (inputVars n)+8 ≤ _
  calc
    _ ≤ 15*(n+1)^7+8 := by omega
    _ ≤ 5000*(2+2+1)*(n+1)^14 := by
      have h : 1≤(n+1)^7 := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have u := Nat.mul_le_mul_left ((n+1)^7) h
      simp only [mul_one,←pow_add] at u
      norm_num at u ⊢
      omega

theorem padded_square_target {a b : ℕ} (N : Fin a → Fin b → Option Bool)
    (r : Fin 2 ↪o Fin a) (c : Fin 2 ↪o Fin b) (m : Fin 16)
    (keep : ∀ i j,N (r i) (c j)=squareMask m i j)
    (only : ∀ i j s,N i j=some s → (∃ u,r u=i) ∧ (∃ v,c v=j)) (n : ℕ) :
    Target.{u} N n := by
  obtain ⟨d,sz,B,D,h⟩ := square_target.{u} m n
  have ra := Fintype.card_le_of_injective r r.injective
  have cb := Fintype.card_le_of_injective c c.injective
  simp only [Fintype.card_fin] at ra cb
  refine ⟨d,sz.trans (by gcongr <;> omega),B,D,?_⟩
  rw [trim r c keep only];exact h

end
end CyclicGrid
