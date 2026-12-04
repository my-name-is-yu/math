import Core.GridFrameAddresses
namespace CyclicGrid.Frame
open Equiv GridCycleWalls AvoidanceClasses Pins
noncomputable section
variable {a b t k q : ℕ}
theorem fits_inv {M : Fin a → Fin b → Option Bool} {p : PermN t} {u : Fin t → Fin a} {v : Fin t → Fin b}
    (h : Fits M p u v) : Fits (fun i j => M j i) p.symm v u := by
  refine ⟨h.2.1,h.1,?_⟩
  intro i j hc hr
  obtain ⟨s,occ,ord⟩ := h.2.2 (p.symm i) (p.symm j) hr (by simpa using hc)
  refine ⟨s,(by simpa using occ),?_⟩
  intro lt
  rcases lt_or_gt_of_ne (p.symm.injective.ne lt.ne) with f|f
  · have x := ord f; simp only [Equiv.apply_symm_apply] at x
    cases s <;> simp_all [lt.not_gt]
  · obtain ⟨s',oc,rev⟩ := h.2.2 (p.symm j) (p.symm i) hr.symm (by simpa using hc.symm)
    have ss : s'=s := Option.some.inj (oc.symm.trans (by simpa [←hr,←hc] using occ))
    subst s'
    have x := rev f
    simp only [Equiv.apply_symm_apply] at x
    cases s <;> simp_all [lt.not_gt]
theorem middle {M : Fin a → Fin b → Option Bool} {p : PermN t} {u : Fin t → Fin a} {v : Fin t → Fin b}
    (h : Fits M p u v) (old : Fin t → Fin k) (mono : Monotone old) {i j l : Fin t}
    (ij : i<j) (jl : j<l) (row : u i=u j) (row' : u j=u l)
    (col : v (p i)=v (p j)) (col' : v (p j)=v (p l)) (eq : old (p i)=old (p l)) :
    old (p i)=old (p j) := by
  obtain ⟨s,oc,one⟩ := h.2.2 i j row col
  obtain ⟨z,oc',two⟩ := h.2.2 j l row' col'
  have same : s=z := Option.some.inj (oc.symm.trans (by simpa only [←row,←col] using oc'))
  subst z
  have f:=one ij;have g:=two jl
  cases s <;> simp only [Bool.false_eq_true,↓reduceIte] at f g
  · exact le_antisymm (mono f.le) ((mono g.le).trans_eq eq.symm)
  · exact le_antisymm (eq ▸ mono g.le) (mono f.le)
theorem between_addr (e : Ends k) (i : Fin q) :
    (addr e i 0<addr e i 1 ∧ addr e i 1<addr e i 2) ∨ (addr e i 2<addr e i 1 ∧ addr e i 1<addr e i 0) := by
  simp only [same_strip rfl]
  have h:=i.isLt
  cases s : e.2
  · left;constructor <;> change (off false _ _).val < (off false _ _).val <;> simp [off]
  · right;constructor <;> change (off true _ _).val < (off true _ _).val <;> simp [off] <;> omega

/-- Three alternating visits to two distinct physical strips cannot occupy one free cell. -/
theorem apart {M : Fin a → Fin b → Option Bool} {p : PermN (Count k q)} {u : Fin (Count k q) → Fin a} {v : Fin (Count k q) → Fin b}
    (h : Fits M p u v) (e : Ends k) (i : Fin q)
    (row : ∀ z,u (addr e i z)=u (addr e i 0))
    (dest : ∀ z,v (p (addr e i z))=v (p (addr e i 0)))
    (same : (slots k q).band (p (addr e i 0))=(slots k q).band (p (addr e i 2)))
    (diff : (slots k q).band (p (addr e i 0))≠(slots k q).band (p (addr e i 1))) : False := by
  rcases between_addr e i with ⟨xy,yz⟩|⟨zy,yx⟩
  · exact diff (middle h _ (slots k q).mono xy yz (row 1).symm ((row 1).trans (row 2).symm)
      (dest 1).symm ((dest 1).trans (dest 2).symm) same)
  · exact diff (same.trans (middle h _ (slots k q).mono zy yx ((row 2).trans (row 1).symm) (row 1)
      ((dest 2).trans (dest 1).symm) (dest 1) same.symm))
end
end CyclicGrid.Frame
