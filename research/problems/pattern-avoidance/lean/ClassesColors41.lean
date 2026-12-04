import ClassesLocal41
namespace PermanentMod.Frame41.Lanes
open Equiv Finset Event40 Event40.Schedule
noncomputable section
open scoped Classical
variable {v m k h : ℕ} (s : Schedule v m) (τ : Perm (Fin k)) (owner : Fin k → Bool)
  (tag : Fin k → Fin h)
def color (x : Fin v → Bool) (z : Cell s k) : Bool ⊕ Option (Fin h) :=
  if s.time z.1%2=0 then .inl (wrap s x z) else .inr ((selected s owner x z.1 z.2).map tag)

private theorem even_shape (t : ℕ) (ev : t%2=0) (r : Bool) :
    (active (axis r t) ↔ active t) ∧ ((4≤(axis r t)%8 ∧ (axis r t)%8≤5) ↔ (4≤t%8 ∧ t%8≤5)) := by
  cases r <;> dsimp [active,axis,rowAxis,colAxis] <;> omega

private theorem even_mark (x r z) (eq : s.time z.1%2=0) :
    mark s owner x r z=(if active (s.time z.1) then selected s owner x z.1 z.2 else none) := by
  simp only [mark,(even_shape _ eq r).1]
private theorem even_score (t : ℕ) (eq : t%2=0) r i : score τ (axis r t) i=score τ t i := by
  simp only [score,(even_shape _ eq r).2]

theorem marked_distinct {x} {p q : Cell s k} {i j : Fin k} (hp : selected s owner x p.1 p.2=some i)
    (hq : selected s owner x q.1 q.2=some j) (tm : s.time p.1=s.time q.1) (ne : p≠q) : i≠j := by
  rintro rfl; apply ne; apply Prod.ext (same_slot s owner hp hq tm rfl)
  exact Fin.ext ((selected_info s owner hp).1.trans (selected_info s owner hq).1.symm)

theorem even_aligned (x) (ok : s.independent x) (p q : Cell s k) (ne : p≠q)
    (tm : s.time p.1=s.time q.1) (ev : s.time p.1%2=0) (w : wrap s x p=wrap s x q) :
    Aligned (fun r => localKey s τ owner x r p.1 p.2) (fun r => localKey s τ owner x r q.1 q.2) := by
  have ev' := tm ▸ ev
  let mp := if active (s.time p.1) then selected s owner x p.1 p.2 else none
  let mq := if active (s.time q.1) then selected s owner x q.1 q.2 else none
  have eqp (r) : mark s owner x r p=mp := even_mark s owner x r p ev
  have eqq (r) : mark s owner x r q=mq := even_mark s owner x r q ev'
  cases a : mp with
  | none =>
    cases b : mq with
    | none => simpa only [Aligned,local_mark s τ owner x _ p,local_mark s τ owner x _ q,eqp,eqq,a,b] using plain_aligned s x ok p q ne tm w
    | some j =>
      left; intro r; dsimp only; rw [local_mark s τ owner x r p,local_mark s τ owner x r q,eqp,eqq,a,b]
      exact lt_of_lt_of_le (plain_bound s x r p) (Nat.le_add_right _ _)
  | some i =>
    cases b : mq with
    | none =>
      right; intro r; dsimp only; rw [local_mark s τ owner x r p,local_mark s τ owner x r q,eqp,eqq,a,b]
      exact lt_of_lt_of_le (plain_bound s x r q) (Nat.le_add_right _ _)
    | some j =>
      have sp : selected s owner x p.1 p.2=some i := by dsimp [mp] at a; split at a <;> simp_all
      have sq : selected s owner x q.1 q.2=some j := by dsimp [mq] at b; split at b <;> simp_all
      have distinct := marked_distinct s owner sp sq tm ne
      have diff : score τ (s.time q.1) i≠score τ (s.time q.1) j := by
        unfold score; split <;> simp [distinct]
      rcases lt_or_gt_of_ne diff with l|l
      · left; intro r; dsimp only; rw [local_mark s τ owner x r p,local_mark s τ owner x r q,eqp,eqq,a,b]; dsimp only; rw [tm,even_score τ _ ev',even_score τ _ ev']
        exact Nat.add_lt_add_left l _
      · right; intro r; dsimp only; rw [local_mark s τ owner x r p,local_mark s τ owner x r q,eqp,eqq,a,b]; dsimp only; rw [tm,even_score τ _ ev',even_score τ _ ev']
        exact Nat.add_lt_add_left l _

theorem odd_ordered {x} {p q : Cell s k} {i j : Fin k}
    (hp : selected s owner x p.1 p.2=some i) (hq : selected s owner x q.1 q.2=some j)
    (same : p.1=q.1) (odd : s.time p.1%2=1) (l : i<j) (w : τ i<τ j) (r) :
    localKey s τ owner x r p.1 p.2 < localKey s τ owner x r q.1 q.2 := by
  have no : s.time p.1%8≠0 := by omega
  have tm := congrArg s.time same
  have lp := (selected_info s owner hp).1
  have lq := (selected_info s owner hq).1
  rw [local_mark s τ owner x r p,local_mark s τ owner x r q]
  by_cases on : active (axis r (s.time q.1))
  · simp only [mark,tm,on,if_true,hp,hq]
    apply Nat.add_lt_add_left
    unfold score; split <;> assumption
  · simp only [mark,tm,on,if_false,plain,rotor_default s x r p.1 p.2 no,rotor_default s x r q.1 q.2 (tm ▸ no),same,lp,lq,rotor_default s x r q.1 p.2 (tm ▸ no)]
    exact Nat.add_lt_add_left l _

theorem same_colors (valid : ∀ i j,i<j → τ j<τ i → owner i=owner j → tag i≠tag j)
    (x) (ok : s.independent x) (p q : Cell s k) (ne : p≠q) (tm : s.time p.1=s.time q.1)
    (cl : color s owner tag x p=color s owner tag x q) :
    Aligned (fun r => localKey s τ owner x r p.1 p.2) (fun r => localKey s τ owner x r q.1 q.2) := by
  by_cases ev : s.time q.1%2=0
  · exact even_aligned s τ owner x ok p q ne tm (tm.symm ▸ ev) (by simpa only [color,tm,ev,if_true,Sum.inl.injEq] using cl)
  have odd : s.time p.1%2=1 := by omega
  simp only [color,tm,if_neg ev,Sum.inr.injEq] at cl
  cases hp : selected s owner x p.1 p.2 with
  | none =>
    cases hq : selected s owner x q.1 q.2 with
    | some j => simp [hp,hq] at cl
    | none =>
      have w : wrap s x p=wrap s x q := by simp [wrap,rotor_default s x false p.1 p.2 (by omega),rotor_default s x false q.1 q.2 (by omega)]
      have hp' (r) : mark s owner x r p=none := by simp [mark,hp]
      have hq' (r) : mark s owner x r q=none := by simp [mark,hq]
      simpa only [Aligned,local_mark s τ owner x _ p,local_mark s τ owner x _ q,hp',hq'] using plain_aligned s x ok p q ne tm w
  | some i =>
    cases hq : selected s owner x q.1 q.2 with
    | none => simp [hp,hq] at cl
    | some j =>
      have same := owner_good s owner hp hq tm odd ok
      have eq := same_slot s owner hp hq tm same
      have neq := marked_distinct s owner hp hq tm ne
      have tv : tag i=tag j := by simpa [hp,hq] using cl
      rcases lt_or_gt_of_ne neq with l|l
      · have step : τ i < τ j := lt_of_le_of_ne (le_of_not_gt (fun rev => valid i j l rev same tv)) (τ.injective.ne neq)
        exact Or.inl (odd_ordered s τ owner hp hq eq odd l step)
      · have step : τ j < τ i := lt_of_le_of_ne (le_of_not_gt (fun rev => valid j i l rev same.symm tv.symm)) (τ.injective.ne neq.symm)
        exact Or.inr (odd_ordered s τ owner hq hp eq.symm (tm ▸ odd) l step)

end
end PermanentMod.Frame41.Lanes
