import ClassesSimple41
import ClassesCert441
import ClassesCert541
import ClassesCert641
import ClassesCert741
import ClassesCert841
import ClassesCert941

namespace PermanentMod.Frame41
open Equiv Event40

/-- Testable hypotheses on the forbidden word; no drawing or board occurs here. -/
def Classified {k : ℕ} (τ : Perm (Fin k)) : Prop :=
  9 < k ∨ HasDescent τ 4 ∨ HasDescent (flip τ) 4 ∨
  (k = 3 ∧ Cert.word τ ∈ [[2,1,0], [0,1,2]]) ∨ k = 4 ∨ k = 5 ∨
  (k = 6 ∧ Cert.word τ ∉ Cert.excluded6) ∨
  (k = 7 ∧ Cert.word τ ∈ Cert.low7) ∨
  (k = 8 ∧ Cert.word τ ∈ Cert.low8) ∨
  (k = 9 ∧ Cert.word τ ∈ Cert.low9)

theorem classified_reached {k : ℕ} {τ : Perm (Fin k)} (h : Classified τ) : Reached τ := by
  rcases h with big | down | up | ⟨rfl,small⟩ | rfl | rfl | ⟨rfl,ex⟩ |
      ⟨rfl,seven⟩ | ⟨rfl,eight⟩ | ⟨rfl,nine⟩
  · exact Reached.of_long τ big
  · exact .tall down
  · have inv : flip (flip τ)=τ := by ext i; simp [flip]
    exact inv ▸ Reached.reflect (Reached.tall up)
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at small
    rcases small with left|right
    · apply Cert.rename Reached.triple; rw [left]; decide
    · apply Cert.rename (Reached.reflect Reached.triple); rw [right]; decide
  · exact Cert.length4 τ
  · exact Cert.length5 τ
  · exact Cert.length6 τ ex
  · exact Cert.length7 τ seven
  · exact Cert.length8 τ eight
  · exact Cert.length9 τ nine

/-- Every accepted forbidden word gives the same two integer counts. -/
theorem hard_reduction {k : ℕ} (τ : Perm (Fin k)) (h : Classified τ)
    {X : Type*} [LinearOrder X] {v e : ℕ} (d : Drawing X v e) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
      n ≤ (2*k+1)*budget v e + k + 2 ∧ SparseBinary A ∧
      perAvoid (Avoid τ) A = (d.count : ℤ) ∧ detAvoid (Avoid τ) A = (d.count : ℤ) :=
  reduction (classified_reached h) d

private theorem no_four {τ : Perm (Fin 6)}
    (h : ∀ a b c d : Fin 6, a<b → b<c → c<d →
      ¬(τ d<τ c ∧ τ c<τ b ∧ τ b<τ a)) : ¬HasDescent τ 4 := by
  rintro ⟨u,mu,au⟩
  exact h (u 0) (u 1) (u 2) (u 3) (mu (by decide)) (mu (by decide)) (mu (by decide))
    ⟨au (show (2:Fin 4)<3 by decide),au (show (1:Fin 4)<2 by decide),au (show (0:Fin 4)<1 by decide)⟩

theorem firstGap_outside : ¬ Classified firstGap := by
  have down : ¬HasDescent firstGap 4 := no_four (by decide)
  have up : ¬HasDescent (flip firstGap) 4 := no_four (by decide)
  have ex : Cert.word firstGap ∈ Cert.excluded6 := by decide
  simp [Classified,down,up,ex]

#print axioms firstGap_outside
#print axioms hard_reduction
end PermanentMod.Frame41
