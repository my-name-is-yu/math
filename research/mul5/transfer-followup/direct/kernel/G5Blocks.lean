import PrivatePair

/-! Explicit unrestricted XOR–AND programs for direct sums of the five-output gap. -/
namespace G5Blocks

open PrivatePair

private def carry (p : Prog J X) (old : I → Lin X) : Prog (Sum I J) X :=
  match p with
  | .done o => .done (Sum.elim old o)
  | .gate a b t =>
    .gate a b (carry t (fun i => (old i).sub (fun x => .var (some x))))

private theorem carry_size (p : Prog J X) (old : I → Lin X) : (carry p old).size = p.size := by
  induction p <;> simp [carry, Prog.size, *]

private theorem carry_eval (p : Prog J X) (old : I → Lin X) (s : X → Bool) :
    (carry p old).eval s = Sum.elim (fun i => (old i).eval s) (p.eval s) := by
  induction p with
  | done => funext i; cases i <;> rfl
  | gate a b t ih =>
    funext i
    cases i <;> simp [carry, Prog.eval, ih, Lin.eval_sub, Lin.eval, put]

/-- Run two circuits on the same available pool, retaining both readouts. -/
private def parallel (p : Prog I X) (q : Prog J X) : Prog (Sum I J) X :=
  match p with
  | .done o => carry q o
  | .gate a b t => .gate a b (parallel t (q.sub (fun x => .var (some x))))

private theorem parallel_size (p : Prog I X) (q : Prog J X) :
    (parallel p q).size = p.size + q.size := by
  induction p with
  | done => simp [parallel, Prog.size, carry_size]
  | gate a b t ih =>
    simp only [parallel, Prog.size, ih, Prog.size_sub]
    omega

private theorem parallel_eval (p : Prog I X) (q : Prog J X) (s : X → Bool) :
    (parallel p q).eval s = Sum.elim (p.eval s) (q.eval s) := by
  induction p with
  | done => exact carry_eval ..
  | gate a b t ih =>
    funext i
    cases i <;> simp [parallel, Prog.eval, ih, Prog.eval_sub, Lin.eval, put]

private def select (p : Prog I X) (sel : J → I) : Prog J X :=
  match p with
  | .done o => .done (fun j => o (sel j))
  | .gate a b t => .gate a b (select t sel)

private theorem select_size (p : Prog I X) (sel : J → I) : (select p sel).size = p.size := by
  induction p <;> simp [select, Prog.size, *]

private theorem select_eval (p : Prog I X) (sel : J → I) (s : X → Bool) (i : J) :
    (select p sel).eval s i = p.eval s (sel i) := by
  induction p <;> simp [select, Prog.eval, *]

private def choose {k : Nat} (i : Fin (k+1) × I) : Sum I (Fin k × I) :=
  Fin.cases (.inl i.2) (fun j => .inr (j, i.2)) i.1

/-- Independent copies, indexed by block for inputs and outputs. -/
def copies (p : Prog I X) : (k : Nat) → Prog (Fin k × I) (Fin k × X)
  | 0 => .done (fun i => Fin.elim0 i.1)
  | k+1 =>
    let first := p.sub (fun x => .var ((0 : Fin (k+1)), x))
    let rest := (copies p k).sub (fun x => .var (x.1.succ, x.2))
    select (parallel first rest) choose

theorem copies_size (p : Prog I X) (k : Nat) : (copies p k).size = p.size * k := by
  induction k with
  | zero => simp [copies, Prog.size]
  | succ k ih =>
    simp [copies, select_size, parallel_size, Prog.size_sub, ih, Nat.mul_succ, Nat.add_comm]

theorem copies_eval (p : Prog I X) (k : Nat) (s : Fin k × X → Bool) (j : Fin k) (i : I) :
    (copies p k).eval s (j,i) = p.eval (fun x => s (j,x)) i := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    refine Fin.cases ?_ (fun b => ?_) j
    · simp [copies, select_eval, parallel_eval, choose, Prog.eval_sub, Lin.eval]
    · simp [copies, select_eval, parallel_eval, choose, Prog.eval_sub, Lin.eval, ih]

private def Pool : Nat → Type
  | 0 => Fin 6
  | j+1 => Option (Pool j)

private def arg : (n : Nat) → Fin 6 → Pool n
  | 0, i => i
  | n+1, i => some (arg n i)

/-- Gate number counted backwards from the last AND. -/
private def recent : (n : Nat) → Fin n → Pool n
  | 0, i => Fin.elim0 i
  | n+1, i => Fin.cases none (fun j => some (recent n j)) i

private def x (n : Nat) (i : Fin 6) : Lin (Pool n) := .var (arg n i)
private def g (n : Nat) (i : Fin n) : Lin (Pool n) := .var (recent n i)

local infixl:65 " +ₗ " => Lin.add

/-- The six successive coefficient rows in transfer-gap/certificate.json. -/
def block : Prog (Fin 5) (Fin 6) :=
  .gate (x 0 0) (x 0 1) <|
  .gate (x 1 2) (x 1 3) <|
  .gate (x 2 0 +ₗ x 2 3) (x 2 1 +ₗ x 2 2) <|
  .gate (g 3 2 +ₗ g 3 1 +ₗ x 3 4) (g 3 1 +ₗ g 3 0 +ₗ x 3 5) <|
  .gate (g 4 3 +ₗ g 4 2 +ₗ x 4 4 +ₗ x 4 0) (g 4 2 +ₗ g 4 1 +ₗ x 4 5 +ₗ x 4 3) <|
  .gate (g 5 4 +ₗ g 5 3 +ₗ x 5 4 +ₗ x 5 1) (g 5 3 +ₗ g 5 2 +ₗ x 5 5 +ₗ x 5 2) <|
  .done (fun i => match i.val with
    | 0 => g 6 5
    | 1 => g 6 4
    | 2 => g 6 3
    | 3 => g 6 2 +ₗ g 6 1
    | _ => g 6 2 +ₗ g 6 0)

private def components (a b c d e f : Bool) (i : Fin 5) : Bool :=
  match i.val with
  | 0 => a && b
  | 1 => c && d
  | 2 => (a && b) ^^ (a && c) ^^ (b && d) ^^ (c && d)
  | 3 => (a && b) ^^ (a && c) ^^ (a && d) ^^ (c && d) ^^ (d && e) ^^ (a && f)
  | _ => (a && b) ^^ (b && c) ^^ (b && d) ^^ (c && d) ^^ (c && e) ^^ (b && f)

/-- The five sparse squarefree forms of the transfer-gap certificate. -/
def target (s : Fin 6 → Bool) := components (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)

private def assignment (a b c d e f : Bool) (i : Fin 6) : Bool :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block_table : ∀ (a b c d e f : Bool) (i : Fin 5),
    block.eval (assignment a b c d e f) i = components a b c d e f i := by decide

private theorem block_eval (s : Fin 6 → Bool) (i : Fin 5) : block.eval s i = target s i := by
  have h : assignment (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) = s := by
    funext j
    match j with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ => rfl
  exact h ▸ block_table (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) i

/-- At all block counts, an explicit circuit of size 6k computes every one of the 5k outputs. -/
theorem unrestricted_blocks (k : Nat) :
    (copies block k).size = 6*k ∧
    ∀ (s : Fin k × Fin 6 → Bool) (j : Fin k) (i : Fin 5),
      (copies block k).eval s (j,i) = target (fun x => s (j,x)) i := by
  constructor
  · rw [copies_size]; rfl
  · intro s j i
    rw [copies_eval, block_eval]

#print axioms unrestricted_blocks
end G5Blocks
