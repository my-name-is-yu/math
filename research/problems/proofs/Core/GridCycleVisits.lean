import Core.SignedSquareSort

namespace GridCycleVisits
open SignedSquare

/-- Wall t is the interval between times t and t+1. The low and high physical
coordinate bands can point either way around the cycle. -/
def timeAt (t : ℕ) (atEnd : Bool) := t+atEnd.toNat

/-- Within a fixed physical strip the primary local key is time. Within one
time the secondary key is the port number. -/
def rawLT (t x u y : ℕ) : Bool := decide (t<u ∨ t=u ∧ x<y)

def ordered (t x u y : ℕ) (a b : Bool) := earlier a b (rawLT t x u y)

/-- The relative order of two visits to one physical cell depends on the
port comparisons only when the two wall times coincide. The sign on this
cell is arbitrary. For a simple even cycle each occurrence of the same cell
has the same row-first / column-first orientation. -/
theorem comparison (t u r r' c c' : ℕ) (endRow s a b : Bool)
    (sheet : t=u → a=b) :
    ((ordered (timeAt t endRow) r (timeAt u endRow) r' a b ^^
      ordered (timeAt t (!endRow)) c (timeAt u (!endRow)) c' (a ^^ s) (b ^^ s))=s)
    ↔ (t=u → (r<r' ↔ c<c')) := by
  have logic : ∀ x y a b s : Bool,
      ((earlier a b x ^^ earlier (a ^^ s) (b ^^ s) y)=s) ↔ (a=b → x=y) := by decide
  unfold ordered
  rw [logic]
  by_cases tu : t=u
  · subst u; simp [rawLT,timeAt,sheet rfl]
  · have same (z : Bool) (i j : ℕ) :
        rawLT (timeAt t z) i (timeAt u z) j = decide (t<u) := by
      simp [rawLT,timeAt,tu]
    simp [same,tu]

/-- Track the sheet along an arbitrary walk independently of the period or
the numbers of increases and decreases. -/
def sheet (flips : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => sheet flips n ^^ flips n

theorem row_col_sheet (flips : ℕ → Bool) (t : ℕ) (endRow : Bool) :
    sheet flips (timeAt t (!endRow)) = (sheet flips (timeAt t endRow) ^^ flips t) := by
  cases endRow <;> simp [timeAt,sheet]

end GridCycleVisits
