import Mathlib

namespace H4.Counter

/-- The first digit is least significant. Each pair stores (radix, digit). -/
abbrev Word := List (ℕ × ℕ)
def valid (w : Word) := ∀ p ∈ w, p.2 < p.1
def size : Word → ℕ
  | [] => 1
  | (b,_) :: w => b * size w
def rank : Word → ℕ
  | [] => 0
  | (b,j) :: w => j + b * rank w
def advance : Word → Bool × Word
  | [] => (true, [])
  | (b,j) :: w =>
    if j+1 < b then (false,(b,j+1)::w) else
      let z := advance w
      (z.1,(b,0)::z.2)
def inspected : Word → ℕ
  | [] => 0
  | (b,j) :: w => 1 + if j+1 < b then 0 else inspected w

theorem inspection_bound (w : Word) : inspected w ≤ w.length := by
  induction w with
  | nil => decide
  | cons p w ih => rcases p with ⟨b,j⟩; simp [inspected]; split <;> omega

theorem step (w : Word) (hw : valid w) :
    valid (advance w).2 ∧ ((advance w).2.map Prod.fst = w.map Prod.fst) ∧
    rank (advance w).2 + (if (advance w).1 then size w else 0) = rank w + 1 := by
  induction w with
  | nil => simp [valid, advance, size, rank]
  | cons p w ih =>
    rcases p with ⟨b,j⟩
    have hj := hw (b,j) (by simp)
    have hw' : valid w := fun q hq => hw q (by simp [hq])
    obtain ⟨hv,hm,hr⟩ := ih hw'
    by_cases h : j+1 < b
    · simp [advance,h,valid,rank]
      exact ⟨fun a l hl => hw' (a,l) hl, by omega⟩
    · have he : j + 1 = b := by change j < b at hj; omega
      simp only [advance,h,if_false, List.map_cons]
      refine ⟨?_, by simp [hm], ?_⟩
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · change 0 < b; omega
        · exact hv q hq
      · cases hcarry : (advance w).1 <;> simp [hcarry, size, rank] at hr ⊢ <;>
          nlinarith [congrArg (b * ·) hr]

/-- True means overflow. The initial all-zero word has rank zero and
the next word has rank one higher at every nonterminal call. -/
theorem rank_lt_size (w : Word) (hw : valid w) : rank w < size w := by
  induction w with
  | nil => decide
  | cons p w ih =>
    rcases p with ⟨b,j⟩
    have hj : j < b := hw (b,j) (by simp)
    have ih' := ih (fun q hq => hw q (by simp [hq]))
    have h := Nat.mul_le_mul_left b (Nat.succ_le_of_lt ih')
    simp only [size,rank]
    nlinarith

private theorem size_by_radices (w : Word) : size w = (w.map Prod.fst).prod := by
  induction w with
  | nil => rfl
  | cons p w ih => cases p; simp [size,ih]

theorem overflow_iff (w : Word) (hw : valid w) :
    (advance w).1 = true ↔ rank w + 1 = size w := by
  obtain ⟨hv,hm,hr⟩ := step w hw
  have hs : size (advance w).2 = size w := by rw [size_by_radices,hm,← size_by_radices]
  have hi := rank_lt_size w hw
  have ho := rank_lt_size (advance w).2 hv
  cases hc : (advance w).1 <;> simp [hc] at hr ⊢ <;> omega

theorem capacity (m extra : ℕ) :
    size (List.replicate m (3,0) ++ List.replicate extra (2,0)) = 3^m*2^extra := by
  have app (a b : Word) : size (a++b) = size a * size b := by
    induction a with
    | nil => simp [size]
    | cons p a ih => cases p; simp [size,ih,Nat.mul_assoc]
  have one (k b : ℕ) : size (List.replicate k (b,0)) = b^k := by
    induction k with
    | zero => simp [size]
    | succ k ih => simp [List.replicate_succ,size,ih,pow_succ']
  rw [app, one, one]

end H4.Counter
