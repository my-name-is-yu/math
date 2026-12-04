import Core.GridFramePureLock
import Core.GridCycleExamples

namespace CyclicGrid
open Equiv AvoidanceClasses GridCycleWalls
open Classical
noncomputable section
universe u

/-- A uniform polynomial bound, allowing a fixed finite frame quadratic in
the number of strips. Both templates precede all coefficient data. -/
def PolynomialTarget {a b : ℕ} (M : Fin a → Fin b → Option Bool) (n : ℕ) : Prop :=
  ∃ d ≤ 5000*(a+b+1)^2*(n+1)^14,
    ∃ B D : Matrix (Fin d) (Fin d) (Entry n),
    ∀ (R : Type u) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
      perC (grid M d) (B.map (Entry.eval A))=A.permanent ∧
      detC (grid M d) (D.map (Entry.eval A))=A.permanent

theorem polynomial_of_target {a b n : ℕ} {M : Fin a → Fin b → Option Bool} (z : Target.{u} M n) :
    PolynomialTarget.{u} M n := by
  obtain ⟨d,le,h⟩ := z
  exact ⟨d,le.trans (by gcongr; nlinarith),h⟩

/-- All pure cycles, arbitrary cyclic order and arbitrary edge signs. -/
theorem pure_cycle_reduction {k : ℕ} {M : Fin k → Fin k → Option Bool}
    (P : Frame.Pure M) (n : ℕ) :
    ∃ d ≤ 15*(n+1)^7+k*(8*(2*k+1)), ∃ B D : Matrix (Fin d) (Fin d) (Entry n),
      ∀ (R : Type u) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
        perC (grid M d) (B.map (Entry.eval A))=A.permanent ∧
        detC (grid M d) (D.map (Entry.eval A))=A.permanent := by
  have hk:=P.two
  exact ⟨_,Nat.add_le_add_right (base_size (inputVars n)) _,Pins.literal_frame P.cycle P.frame n
    (by
      change 0<k*(8*(2*k+1))
      exact Nat.mul_pos (by omega) (by positivity))⟩

theorem padded_pure_reduction {k a b : ℕ} {M : Fin k → Fin k → Option Bool}
    (P : Frame.Pure M) (N : Fin a → Fin b → Option Bool)
    (r : Fin k ↪o Fin a) (c : Fin k ↪o Fin b)
    (keep : ∀ i j,N (r i) (c j)=M i j)
    (only : ∀ i j s,N i j=some s → (∃ u,r u=i) ∧ (∃ v,c v=j)) (n : ℕ) :
    PolynomialTarget.{u} N n := by
  obtain ⟨d,sz,B,D,h⟩ := pure_cycle_reduction.{u} P n
  have ra := Fintype.card_le_of_injective r r.injective
  have cb := Fintype.card_le_of_injective c c.injective
  simp only [Fintype.card_fin] at ra cb
  refine ⟨d,sz.trans ?_,B,D,?_⟩
  · have h1 : 1≤(n+1)^7 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h2 := Nat.mul_le_mul_left ((n+1)^7) h1
    simp only [mul_one,←pow_add] at h2
    norm_num at h2
    have h3 : k*(8*(2*k+1))≤32*(a+b+1)^2 := by
      calc _ ≤ a*(8*(2*a+1)) := by gcongr
           _ ≤ _ := by nlinarith
    have h4 : 1≤(a+b+1)^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have t1 := Nat.mul_le_mul_right ((n+1)^14) h4
    have t2 := Nat.mul_le_mul_left ((a+b+1)^2) (h1.trans h2)
    simp only [one_mul,mul_one] at t1 t2
    rw [Nat.mul_assoc]
    omega
  · rw [trim r c keep only];exact h
end
end CyclicGrid
