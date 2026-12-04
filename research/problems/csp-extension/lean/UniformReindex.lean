import PermanentChains

namespace PermanentMod.Uniform
open WeightedCSP.Factors Finset
variable {V I : Type} [Fintype V] [Fintype I] {v n m : ℕ}

def numbered (vi : V ≃ Fin v) (fi : I ≃ Fin m) (edge : I → V × V)
    (w : I → Fin n → Fin n → ℤ) : Tables v n m :=
  fun j => let r := fi.symm j
           binary (vi (edge r).1) (vi (edge r).2) (w r)

theorem numbered_value [DecidableEq V] (vi : V ≃ Fin v) (fi : I ≃ Fin m) (edge : I → V × V)
    (w : I → Fin n → Fin n → ℤ) :
    value (numbered vi fi edge w) = ∑ z : V→Fin n, ∏ r : I,w r (z (edge r).1) (z (edge r).2) := by
  let lift := Equiv.arrowCongr vi (Equiv.refl (Fin n))
  unfold value
  rw [←Equiv.sum_comp lift]
  apply sum_congr rfl; intro z _
  rw [←Equiv.prod_comp fi]
  apply prod_congr rfl; intro r _
  simp [numbered,eval_binary,lift,Equiv.arrowCongr]

omit [Fintype V] [Fintype I] in
theorem numbered_width (vi : V ≃ Fin v) (fi : I ≃ Fin m) (edge : I → V × V)
    (w : I → Fin n → Fin n → ℤ) {b : ℕ}
    (hw : ∀ r i j,|w r i j|≤(2:ℤ)^b) : BitsLE (numbered vi fi edge w) b := by
  intro r i j; dsimp only [numbered,binary]; split <;> apply hw

end PermanentMod.Uniform
