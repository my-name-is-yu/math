import ClassesRead41

namespace PermanentMod.Frame41
open Equiv

/-- Among two or more consecutive rows, all values occupy a consecutive block of the same size. -/
def ProperBox {n : ℕ} (p : Perm (Fin n)) : Prop :=
  ∃ l a b : Fin (n+1), 2 ≤ l.val ∧ l.val < n ∧ a.val+l.val ≤ n ∧ b.val+l.val ≤ n ∧
    ∀ i : Fin n, a.val ≤ i.val → i.val < a.val+l.val →
      b.val ≤ (p i).val ∧ (p i).val < b.val+l.val

theorem enclosed_has_box {k f : ℕ} (F : Frame f) (τ : Perm (Fin k))
    (large : 2 ≤ k) (outside : 0 < f) : ProperBox (F.fill τ) := by
  have row := F.row.bound
  have col := F.col.bound
  refine ⟨⟨k,by omega⟩,⟨F.row.cut,by omega⟩,⟨F.col.cut,by omega⟩,large,by change k<k+f; omega,by change F.row.cut+k≤k+f; omega,by change F.col.cut+k≤k+f; omega,?_⟩
  intro i hi lo
  change F.row.cut ≤ i.val at hi
  change i.val < F.row.cut+k at lo
  let j : Fin k := ⟨i.val-F.row.cut,by omega⟩
  have eq : F.row.inn j=i := by apply Fin.ext; change F.row.cut+(i.val-F.row.cut)=i.val; omega
  rw [←eq,F.inner]
  change F.col.cut ≤ F.col.cut+(τ j).val ∧ F.col.cut+(τ j).val<F.col.cut+k
  have := (τ j).isLt
  omega

def firstGap : Perm (Fin 6) :=
  Cert.mkPerm ![1,3,0,5,2,4] ![2,0,4,1,5,3] (by decide) (by decide)

theorem firstGap_simple : ¬ ProperBox firstGap := by
  unfold ProperBox
  decide

#print axioms enclosed_has_box
#print axioms firstGap_simple
end PermanentMod.Frame41
