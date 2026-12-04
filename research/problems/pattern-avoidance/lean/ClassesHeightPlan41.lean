import ClassesTall41

namespace PermanentMod.Frame41
open Equiv Finset
noncomputable section
open scoped Classical
variable {k : ℕ} (p : Perm (Fin k))

private def Pre (i : Fin k) (d : ℕ) :=
  ∃ u : Fin d → Fin k, StrictMono u ∧ StrictAnti (p ∘ u) ∧ ∀ a, u a < i ∧ p i<p (u a)

private def extend {d : ℕ} (u : Fin d → Fin k) (i : Fin k) : Fin (d+1) → Fin k := Fin.lastCases i u

private theorem extend_ok {i : Fin k} {d : ℕ} {u : Fin d → Fin k} (mu : StrictMono u)
    (au : StrictAnti (p ∘ u)) (endp : ∀ a, u a < i ∧ p i<p (u a)) :
    StrictMono (extend u i) ∧ StrictAnti (p ∘ extend u i) := by
  constructor <;> intro a b <;> induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    simp only [extend, Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_apply,
      Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, Fin.not_lt_zero, lt_self_iff_false,
      false_implies, true_implies] <;> first | apply mu | apply au | exact (endp _).1 | exact (endp _).2 | exact fun h => False.elim ((not_lt_of_ge (Fin.le_last _)) h)

private def lens (i : Fin k) := (range (k+1)).filter (Pre p i)
private theorem nonempty_lens (i : Fin k) : (lens p i).Nonempty := by
  refine ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ _),Fin.elim0,?_,?_,?_⟩⟩ <;> intro a <;> exact a.elim0
private def depth (i : Fin k) := (lens p i).max' (nonempty_lens p i)
private theorem pre_depth (i : Fin k) : Pre p i (depth p i) :=
  (mem_filter.mp (max'_mem _ _)).2

private theorem depth_lt {i j : Fin k} (ij : i<j) (dec : p j<p i) : depth p i<depth p j := by
  obtain ⟨u,mu,au,ep⟩ := pre_depth p i
  obtain ⟨me,ae⟩ := extend_ok p mu au ep
  have bound := Fintype.card_le_of_injective _ me.injective
  simp only [Fintype.card_fin] at bound
  change depth p i + 1 ≤ _
  change depth p i + 1 ≤ (lens p j).max' _
  apply le_max'
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (by omega),extend u i,me,ae,?_⟩
  intro a; induction a using Fin.lastCases with
  | last => simpa [extend] using And.intro ij dec
  | cast a => simpa [extend] using And.intro ((ep a).1.trans ij) (dec.trans (ep a).2)

def HasDescent (p : Perm (Fin k)) (d : ℕ) := Classes39.Decreases (fun i => (p i).val) d
private def lengths := (range (k+1)).filter (HasDescent p)
private theorem nonempty_lengths : (lengths p).Nonempty := by
  refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ _),Fin.elim0,?_,?_⟩⟩ <;> intro a <;> exact a.elim0
private def longest := (lengths p).max' (nonempty_lengths p)
private theorem longest_ok : HasDescent p (longest p) := (mem_filter.mp (max'_mem _ _)).2
private theorem bounded {d} (hd : HasDescent p d) : d≤longest p := by
  obtain ⟨u,mu,au⟩ := hd
  have h := Fintype.card_le_of_injective _ mu.injective
  simp only [Fintype.card_fin] at h
  exact le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (by omega),⟨u,mu,au⟩⟩)

private theorem depth_bound (i : Fin k) : depth p i<longest p := by
  obtain ⟨u,mu,au,ep⟩ := pre_depth p i
  obtain ⟨me,ae⟩ := extend_ok p mu au ep
  exact bounded p ⟨extend u i,me,ae⟩

theorem plan_of_four (hd : HasDescent p 4) : Nonempty (Lanes.HeightPlan p) := by
  let d := longest p
  have low : 4≤d := bounded p hd
  let rank (i : Fin k) : Fin d := ⟨depth p i, depth_bound p i⟩
  obtain ⟨owner,tag,ok⟩ := Classes39.split_levels (fun i => (p i).val) rank
    (fun i j ij dec => depth_lt p ij dec) (h:=(d+1)/2) (by omega)
  exact ⟨⟨d, (d+1)/2,by omega,by omega,longest_ok p,owner,tag,fun i j ij dec eq => (ok i j ij dec eq).ne⟩⟩

private theorem restrict_four (d : ℕ) (h : 4≤d) (dec : HasDescent p d) : HasDescent p 4 := by
  obtain ⟨u,mu,au⟩ := dec
  let f (i : Fin 4) : Fin d := ⟨i.val,lt_of_lt_of_le i.isLt h⟩
  have mf : StrictMono f := fun _ _ z => z
  exact ⟨u ∘ f,mu.comp mf,au.comp_strictMono mf⟩

theorem four_or_reverse (hk : 9<k) : HasDescent p 4 ∨ HasDescent (flip p) 4 := by
  by_contra! h
  obtain ⟨a,b⟩ := h
  have lim (q : Perm (Fin k)) (no : ¬HasDescent q 4) : longest q≤3 := by
    by_contra! gt; exact no (restrict_four q _ gt (longest_ok q))
  let code (i : Fin k) : Fin 3 × Fin 3 :=
    (⟨depth p i,lt_of_lt_of_le (depth_bound p i) (lim p a)⟩,
     ⟨depth (flip p) i,lt_of_lt_of_le (depth_bound _ i) (lim _ b)⟩)
  have separate (i j : Fin k) (ij : i<j) : code i≠code j := by
    intro eq
    rcases lt_or_gt_of_ne (p.injective.ne ij.ne) with inc|dec
    · have lt : flip p j<flip p i := (Fin.rev_lt_rev).mpr inc
      exact (depth_lt (flip p) ij lt).ne (congrArg (fun t : Fin 3 × Fin 3 => t.2.val) eq)
    · exact (depth_lt p ij dec).ne (congrArg (fun t : Fin 3 × Fin 3 => t.1.val) eq)
  have inj : Function.Injective code := by intro i j eq; rcases lt_trichotomy i j with ij|ij|ji; exact False.elim (separate i j ij eq); exact ij; exact False.elim (separate j i ji eq.symm)
  have z := Fintype.card_le_of_injective _ inj
  simp at z; omega

end
end PermanentMod.Frame41
