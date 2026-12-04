import Core.QLineSwapSplice

/-! Iteration transports every remaining edge mark, including a repeated edge. -/

namespace QLineSwap

variable {n : ℕ}

def uses (p : Equiv.Perm (Fin n)) (e : Fin n × Fin n) : Bool := decide (p e.1 = e.2)

theorem count_liftMark (A : Fin n → Fin n → Prop) (a b : Fin n) (edge : A a b)
    (p : Matching (splice A a b false)) (marks : List (Fin n × Fin n)) :
    (marks.map (liftMark a b)).countP (uses p.val) =
      marks.countP (uses (spliceCollapse A a b false edge p).val) := by
  rw [List.countP_map]
  apply List.countP_congr
  rintro ⟨r, c⟩ _
  simpa [uses] using splice_mark_iff A a b false edge p r c

/-- Replace each listed edge by one positive-activity gadget, with multiplicity. -/
theorem iterate_positive {n : ℕ} (A : Fin n → Fin n → Prop) [DecidableRel A]
    (bounded : Degree A 3) (marks : List (Fin n × Fin n))
    (supported : ∀ e ∈ marks, A e.1 e.2) :
    ∃ (N : ℕ) (B : Fin N → Fin N → Prop) (decB : DecidableRel B),
      N = n + 4 * marks.length ∧ @Degree _ _ _ _ B decB 3 ∧
      weightedValue B (fun _ => 1) =
        weightedValue A (fun p => (1 + Complex.I) ^ marks.countP (uses p.val)) := by
  cases marks with
  | nil => exact ⟨n, A, inferInstance, by simp, bounded, by simp⟩
  | cons e tail =>
    obtain ⟨a, b⟩ := e
    have edge : A a b := supported (a, b) (by simp)
    have htail : ∀ e ∈ tail.map (liftMark a b),
        splice A a b false e.1 e.2 := by
      intro e he
      obtain ⟨⟨r, c⟩, hm, rfl⟩ := List.mem_map.mp he
      exact splice_supported A a b false r c (supported (r, c) (by simp [hm]))
    obtain ⟨N, B, decB, size, deg, value⟩ :=
      iterate_positive (splice A a b false) (splice_degree A a b false edge bounded)
        (tail.map (liftMark a b)) htail
    refine ⟨N, B, decB, ?_, deg, ?_⟩
    · rw [size, List.length_map, List.length_cons]
      omega
    · rw [value]
      have hcount (p : Matching (splice A a b false)) :
          (1 + Complex.I) ^ (tail.map (liftMark a b)).countP (uses p.val) =
            (1 + Complex.I) ^ tail.countP (uses (spliceCollapse A a b false edge p).val) := by
        rw [count_liftMark A a b edge]
      simp_rw [hcount]
      change weightedValue (splice A a b false)
        ((fun p : Matching A => (1 + Complex.I) ^ tail.countP (uses p.val)) ∘
          spliceCollapse A a b false edge) = _
      rw [splice_weighted A a b false edge]
      simp only [scale, Bool.false_eq_true, if_false, one_mul, activity]
      congr 1
      funext p
      rw [List.countP_cons]
      by_cases hp : p.val a = b <;> simp [uses, hp, pow_succ]
termination_by marks.length
decreasing_by
  simp_wf
  have h : marks = e :: tail := by assumption
  simp [h]

end QLineSwap
