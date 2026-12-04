import ClassesLocal42

namespace PermanentMod.Cycle42
/-- Each side of a test compares twelve live ports (two bars, three lanes,
two rails) and three compulsory pins. Both ranks use the same port names. -/
abbrev Port := Fin 15
structure Template where
  key : Bool → Port → Fin 15

def moving (who lane : ℕ) (rail : Bool) : ℕ := who*6+2*lane+rail.toNat

/-- A partial matching through the middle cell visits the same rail on all
lanes of each bar. At most one bar uses rail zero in a valid test. -/
def monotonePorts (T : Template) : Prop :=
  ∀ (x y : Bool), (x || y)=true → ∀ (i j : Fin 6), i<j →
    ∀ r, T.key r ⟨moving (i.val/3) (i.val%3) (if i.val<3 then x else y), by
      have := i.isLt; unfold moving; split <;> cases x <;> cases y <;> simp <;> omega⟩ <
    T.key r ⟨moving (j.val/3) (j.val%3) (if j.val<3 then x else y), by
      have := j.isLt; unfold moving; split <;> cases x <;> cases y <;> simp <;> omega⟩

/-- Twelve witness letters: left pins, true rails of both bars, right pins. -/
def localCoordinate (T : Template) (row : Bool) (p : Fin 12) : ℕ :=
  if h : p.val<3 then
    (if row then 2 else 3)*16 + (T.key false ⟨12+p.val,by omega⟩).val
  else if h' : p.val<9 then
    (if row then 4 else 3)*16 + (T.key row ⟨2*(p.val-3),by omega⟩).val
  else (if row then 4 else 5)*16 + (T.key true ⟨12+(p.val-9),by have := p.isLt; omega⟩).val

/-- Fully local certificate. Entries in the two arrays are ranks on their
axis, and the witness array is listed in increasing order of row position. -/
def works {k} (T : Template) (w : Fin k → Fin 12) (τ : Fin k → ℕ) : Prop :=
  (∀ r, Function.Injective (T.key r)) ∧ monotonePorts T ∧
  StrictMono (localCoordinate T true ∘ w) ∧
  ∀ i j, τ i < τ j ↔ localCoordinate T false (w i) < localCoordinate T false (w j)
instance (T : Template) : Decidable (monotonePorts T) := by unfold monotonePorts; infer_instance
instance (T : Template) {k} (w : Fin k → Fin 12) (τ : Fin k → ℕ) : Decidable (works T w τ) := by
  unfold works StrictMono Function.Injective; infer_instance

structure Record where
  k : ℕ
  pattern : ℕ
  leftRank : ℕ
  rightRank : ℕ
  points : ℕ
deriving Repr, DecidableEq

def nibble (a i : ℕ) := (a >>> (4*i)) % 16
def Record.word (c : Record) (i : Fin c.k) := nibble c.pattern i
def Record.point (c : Record) (i : Fin c.k) : Fin 12 := Fin.ofNat' 12 (nibble c.points i)
def Record.template (c : Record) : Template :=
  ⟨fun r i => Fin.ofNat' 15 (nibble (if r then c.rightRank else c.leftRank) i)⟩
def Record.valid (c : Record) := decide (works c.template c.point c.word)
theorem Record.sound {c : Record} (hc : c.valid=true) :
    works c.template c.point c.word := of_decide_eq_true hc
end PermanentMod.Cycle42
