import Core.GridFrameFinite
namespace CyclicGrid.Pins.FiniteTest
open Equiv
theorem lab0 {r s i : ℕ} (h : i<r) : label r s i=0 := by simp [label,h]
theorem lab1 {r s i : ℕ} (h : r ≤ i) (g : i<s) : label r s i=1 := by simp [label,not_lt.mpr h,g]
theorem lab2 {r s i : ℕ} (h : r ≤ i) (g : s ≤ i) : label r s i=2 := by simp [label,not_lt.mpr h,not_lt.mpr g]

theorem obstruct {a b t : ℕ} {M : Fin a → Fin b → Option Bool} {p : Fin t → Fin t}
    {x : Fin t → Fin a} {y : Fin t → Fin b} (h : ok M p x y=true)
    (i j : Fin t) (u : Fin a) (v : Fin b)
    (xi : x i=u) (xj : x j=u) (yi : y (p i)=v) (yj : y (p j)=v)
    (bad : (match M u v with | none => false | some s => (decide (i<j)==false || (decide (p j<p i)==s)))=false) : False := by
  simp only [ok,List.all_eq_true,List.mem_finRange,forall_const] at h
  have z := h i j
  simp only [xi,xj,yi,yj,and_self,↓reduceIte] at z
  exact Bool.noConfusion (bad.symm.trans z)

theorem center {r s : ℕ} (r0 : 2<r) (r1 : r<6) (s0 : 6<s) (s1 : s<10) :
    pinnedPoint (t:=12) (![2,6,10] : Fin 3 → ℕ) (fun i => label r s i.val)=true := by
  simp only [pinnedPoint,List.all_eq_true,List.mem_finRange,forall_const,Bool.and_eq_true,List.any_eq_true,
    decide_eq_true_eq,true_and]
  intro v;fin_cases v
  · exact ⟨⟨1,by decide,lab0 (i:=1) (by omega)⟩,⟨2,by decide,lab0 (i:=2) (by omega)⟩⟩
  · exact ⟨⟨5,by decide,lab1 (i:=5) (by omega) (by omega)⟩,⟨6,by decide,lab1 (i:=6) (by omega) (by omega)⟩⟩
  · exact ⟨⟨9,by decide,lab2 (i:=9) (by omega) (by omega)⟩,⟨10,by decide,lab2 (i:=10) (by omega) (by omega)⟩⟩
end CyclicGrid.Pins.FiniteTest
