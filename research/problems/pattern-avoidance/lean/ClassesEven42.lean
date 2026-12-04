import ClassesBounds42
namespace PermanentMod.Cycle42.Geo
open Equiv Event40 Event40.Schedule
noncomputable section
open scoped Classical
variable {v m : ℕ} (s : Schedule v m)

/-- For an even pin cell both axes induce the very same order, including pins. -/
def code (T : Template) (t : ℕ) (w : Fin v) (d : ℕ) :=
  match s.edge (t/8) with
  | none => 16*w.val+d
  | some (a,b) => wireKey T (decide (t%8=4)) a b w d

def pinCode (T : Template) (t : ℕ) (l : Fin 3) :=
   16*(match s.edge (t/8) with | none => v | some (a,_) => a.val) +
    (T.key (decide (t%8=4)) ⟨12+l.val,by have := l.isLt; omega⟩).val

theorem even_wire (T x r) (w : Fin v) (h : Fin (6*half s w+1)) {t : ℕ}
    (tm : arc s x (.inl ⟨w,h⟩)=t) (ev : eventCell t) :
    inner s T x r (.inl ⟨w,h⟩)=code s T t w (2*(Walk.trace (start s w) (half s w) h (x w)).lane+(x w).toNat) := by
  have ae := axis_event ev r
  change (Walk.trace _ _ _ _).t=t at tm
  have ph := (wire_info s x w h).2.2.2.1
  have tt : t%2≠1 := by unfold eventCell at ev; omega
  rw [tm] at ph; simp only [tt,decide_false,Bool.xor_false] at ph
  unfold inner; dsimp only
  rw [tm,uncap s w ae.1,on_group s T ae.1,ph,ae.2.1,show decide (4≤(axis r t)%8)=decide (t%8=4) from by simp only [ae.2.2]]
  rfl

theorem pin_data (x) (j : Fin m) (b : Bool) (l : Fin 3) {t : ℕ}
    (h : arc s x (.inr (j,b,l))=t) :
    eventCell t ∧ t/8=j.val ∧ decide (t%8=4)=b := by
  cases b <;> dsimp [arc] at h <;> subst t <;> simp [eventCell] <;> omega

theorem even_pin (T x r) (j : Fin m) (b : Bool) (l : Fin 3) {t : ℕ}
    (h : arc s x (.inr (j,b,l))=t) : inner s T x r (.inr (j,b,l))=pinCode s T t l := by
  obtain ⟨_,j',b'⟩ := pin_data s _ _ _ _ h
  unfold pinCode; rw [j',b']; cases e : s.edge j.val with
  | none => simp [inner,pinKey,e]
  | some pair => cases pair; simp [inner,pinKey,e]

theorem code_inj (T : Template) (inj : ∀ r,Function.Injective (T.key r))
    (t : ℕ) (w z : Fin v) (p q : ℕ) (hp : p<6) (hq : q<6)
    (eq : code s T t w p=code s T t z q) : w=z ∧ p=q := by
  unfold code at eq; cases e : s.edge (t/8) with
  | none =>
    simp only [e] at eq; change 16*w.val+p=16*z.val+q at eq; exact ⟨Fin.ext (by omega),by omega⟩
  | some pair =>
    obtain ⟨a,b⟩ := pair; simp only [e] at eq
    have ab := (s.valid _ _ _ e).1
    have h := wire_inj T inj _ (show a.val<b.val from ab) hp hq eq
    exact ⟨Fin.ext h.1,h.2⟩

theorem mixed_ne (T : Template) (inj : ∀ r,Function.Injective (T.key r))
    (t : ℕ) (w : Fin v) (p : ℕ) (hp : p<6) (l : Fin 3) :
    code s T t w p≠pinCode s T t l := by
  unfold code pinCode; cases e : s.edge (t/8) with
  | none =>
    dsimp only; intro eq; change 16*w.val+p=16*v+_ at eq; have := w.isLt
    have := (T.key (decide (t%8=4)) ⟨12+l.val,by have := l.isLt; omega⟩).isLt; omega
  | some e' =>
    obtain ⟨a,b⟩ := e'; dsimp only
    exact pin_ne T inj _ (show a.val<b.val from (s.valid _ _ _ e).1) hp l

private theorem movement_bd (l : ℕ) (b : Bool) (h : l<3) : 2*l+b.toNat<6 := by
  cases b <;> simp <;> omega

theorem same_even (T : Template) (inj : ∀ r,Function.Injective (T.key r))
    (x) {p q : Slot s} (ne : p≠q) {t : ℕ} (ev : eventCell t)
    (tp : arc s x p=t) (tq : arc s x q=t) :
    (∀ r,inner s T x r p < inner s T x r q) ∨ (∀ r,inner s T x r q < inner s T x r p) := by
  have choose {a b : ℕ} (ea : ∀ r,inner s T x r p=a) (eb : ∀ r,inner s T x r q=b) (diff : a≠b) :
      (∀ r,inner s T x r p < inner s T x r q) ∨ (∀ r,inner s T x r q < inner s T x r p) := by
    rcases lt_or_gt_of_ne diff with lt|gt
    · left; intro r; rwa [ea,eb]
    · right; intro r; rwa [ea,eb]
  rcases p with ⟨w,h⟩|⟨j,b,l⟩ <;> rcases q with ⟨z,i⟩|⟨j',b',l'⟩
  · apply choose (fun r=>even_wire s T x r w h tp ev) (fun r=>even_wire s T x r z i tq ev)
    intro eq
    have bd w (h : Fin (6*half s w+1)) := movement_bd _ (x w) (wire_info s x w h).2.2.1
    obtain ⟨rfl,d⟩ := code_inj s T inj t w z _ _ (bd w h) (bd z i) eq
    have pt := wire_unique s x w (tp.trans tq.symm) (by omega)
    exact ne (by rw [pt])
  · exact choose (fun r=>even_wire s T x r w h tp ev) (fun r=>even_pin s T x r _ _ _ tq)
      (mixed_ne s T inj _ _ _ (movement_bd _ _ (wire_info s x w h).2.2.1) _)
  · exact choose (fun r=>even_pin s T x r _ _ _ tp) (fun r=>even_wire s T x r z i tq ev)
      (mixed_ne s T inj _ _ _ (movement_bd _ _ (wire_info s x z i).2.2.1) _).symm
  · apply choose (fun r=>even_pin s T x r _ _ _ tp) (fun r=>even_pin s T x r _ _ _ tq)
    have hj : j=j' := Fin.ext ((pin_data s _ _ _ _ tp).2.1.symm.trans (pin_data s _ _ _ _ tq).2.1)
    have hb := (pin_data s _ _ _ _ tp).2.2.symm.trans (pin_data s _ _ _ _ tq).2.2
    subst j'; subst b'
    intro eq
    unfold pinCode at eq
    have z := congrArg Fin.val (inj _ (Fin.ext (Nat.add_left_cancel eq)))
    have he : l=l' := Fin.ext (by dsimp only at z; omega)
    exact ne (by rw [he])
end
end PermanentMod.Cycle42.Geo
