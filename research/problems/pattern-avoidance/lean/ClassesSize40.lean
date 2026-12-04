import ClassesFinal40
namespace PermanentMod.Event40.Schedule
open Finset
variable {v m : ℕ} (s : Schedule v m)

/-- The 321 matrix includes the two compulsory sign positions. -/
theorem size321 : s.N=(∑ a : Fin v, (8*(s.last a-s.first a)+7))+8*m+2 := by
  simp [N,size,Slot,len,Fintype.card_sigma]
theorem size2143 : s.nTw+2=s.N+2 := by simp [nTw,Carrier,N]
theorem size1234 : s.N+Pad.tail s.N ≤ s.N+2 := by unfold Pad.tail; split <;> omega

theorem polynomial_size : s.N+2 ≤ v*(8*m+7)+8*m+4 := by
  have bound (a : Fin v) : 8*(s.last a-s.first a)+7 ≤ 8*m+7 := by have := s.bounded a; omega
  have z := Finset.sum_le_sum (s:=univ) (fun a _ => bound a)
  rw [s.size321]
  simp at z
  omega

#print axioms size321
#print axioms polynomial_size
end PermanentMod.Event40.Schedule
