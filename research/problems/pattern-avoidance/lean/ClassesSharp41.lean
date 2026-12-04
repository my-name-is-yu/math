import ClassesColors41
import ClassesStretch41
namespace PermanentMod.Frame41.Lanes
open Equiv Event40 Event40.Schedule
noncomputable section
open scoped Classical
variable {v m k h : ℕ} (s : Schedule v m) (τ : Perm (Fin k)) (owner : Fin k→Bool)
  (tag : Fin k → Fin h) (two : 2≤h)

private def center (t : ℕ) := t%8=3 ∨ t%8=5
private def shade (x : Fin v → Bool) (p : Cell s k) : Option (Fin h) :=
  let t := s.time p.1
  let one : Fin h := ⟨0,by omega⟩
  let two' : Fin h := ⟨1,two⟩
  if t%2=0 then if wrap s x p then some one else none
  else if t/8%3≠1 then some two'
  else match selected s owner x p.1 p.2 with
    | none => some one
    | some i => if center t then some (tag i) else some two'

private theorem dead {x : Fin v→Bool} (bf : Buffered s) (p : Cell s k)
    (off : s.time p.1/8%3≠1) : selected s owner x p.1 p.2=none := by
  cases hh : selected s owner x p.1 p.2 with
  | none => rfl
  | some i =>
    obtain ⟨_,a,l,_,_,z⟩ := selected_info s owner hh
    cases e : s.edge (s.time p.1/8) with
    | none => rw [e] at z; contradiction
    | some ab => exact False.elim (off (bf.2.2 _ _ _ e))

private theorem wrap_time {x : Fin v→Bool} (bf : Buffered s) (p : Cell s k) (w : wrap s x p=true) :
    s.time p.1%24=0 := by
  rcases p with ⟨(⟨a,i⟩|g),l⟩
  · by_cases z : i.val=0
    · have f := bf.1 a; change (8*s.first a+i.val)%24=0; omega
    · simp [wrap,laneAt,rotor,z] at w
  · simp [wrap,laneAt,rotor] at w

private theorem boundary_score (t : ℕ) (odd : t%2=1) (out : ¬center t) (r : Bool) (i : Fin k) :
    score τ (axis r t) i=i := by
  unfold center at out; cases r <;> dsimp [axis,colAxis,rowAxis,score] <;> split_ifs <;> first | rfl | omega

private theorem boundary_sorted {x} {p q : Cell s k} {i j : Fin k}
    (hp : selected s owner x p.1 p.2=some i) (hq : selected s owner x q.1 q.2=some j)
    (same : p.1=q.1) (odd : s.time p.1%2=1) (out : ¬center (s.time p.1)) (l : i<j) (r) :
    localKey s τ owner x r p.1 p.2 < localKey s τ owner x r q.1 q.2 := by
  have tm := congrArg s.time same
  have no : s.time p.1%8≠0 := by omega
  have lp := (selected_info s owner hp).1
  have lq := (selected_info s owner hq).1
  rw [local_mark s τ owner x r p,local_mark s τ owner x r q]
  by_cases on : active (axis r (s.time q.1))
  · simp only [mark,tm,on,if_true,hp,hq,boundary_score τ _ (tm ▸ odd) (tm ▸ out)]
    exact Nat.add_lt_add_left l _
  · simp only [mark,tm,on,if_false,plain,rotor_default s x r p.1 p.2 no,rotor_default s x r q.1 q.2 (tm ▸ no),same,lp,lq,rotor_default s x r q.1 p.2 (tm ▸ no)]
    exact Nat.add_lt_add_left l _

private theorem middle_active (t : ℕ) (c : center t) (r : Bool) : active (axis r t) := by
  unfold center at c; cases r <;> dsimp [axis,rowAxis,colAxis,active] <;> omega

private theorem mixed {x} (p q : Cell s k) (tm : s.time p.1=s.time q.1)
    {j} (hp : selected s owner x p.1 p.2=none) (hq : selected s owner x q.1 q.2=some j)
    (c : center (s.time p.1)) (r) : localKey s τ owner x r p.1 p.2 < localKey s τ owner x r q.1 q.2 := by
  rw [local_mark s τ owner x r p,local_mark s τ owner x r q]
  simp only [mark,tm,middle_active _ (tm ▸ c) r,if_true,hp,hq]
  exact lt_of_lt_of_le (plain_bound s x r p) (Nat.le_add_right _ _)

private theorem shade_aligned (valid : ∀ i j,i<j → τ j<τ i → owner i=owner j → tag i≠tag j)
    (bf : Buffered s) (x) (ok : s.independent x) (p q : Cell s k) (ne : p≠q)
    (tm : s.time p.1=s.time q.1) (cl : shade s owner tag two x p=shade s owner tag two x q) :
    Aligned (fun r => localKey s τ owner x r p.1 p.2) (fun r => localKey s τ owner x r q.1 q.2) := by
  by_cases ev : s.time q.1%2=0
  · apply even_aligned s τ owner x ok p q ne tm (tm.symm ▸ ev)
    cases a : wrap s x p <;> cases b : wrap s x q <;> simp_all [shade]
  have odd : s.time p.1%2=1 := by omega
  have regular (a : selected s owner x p.1 p.2=none) (b : selected s owner x q.1 q.2=none) :=
    same_colors s τ owner tag valid x ok p q ne tm (by simp [color,tm,ev,a,b])
  by_cases off : s.time q.1/8%3≠1
  · exact regular (dead s owner bf p (tm.symm ▸ off)) (dead s owner bf q off)
  simp only [shade,tm,if_neg ev,if_neg off] at cl
  cases hp : selected s owner x p.1 p.2 with
  | none =>
    cases hq : selected s owner x q.1 q.2 with
    | none => exact regular hp hq
    | some j =>
      by_cases c : center (s.time q.1)
      · exact Or.inl (mixed s τ owner p q tm hp hq (tm.symm ▸ c))
      · simp [hp,hq,c] at cl
  | some i =>
    cases hq : selected s owner x q.1 q.2 with
    | none =>
      by_cases c : center (s.time q.1)
      · exact Or.inr (mixed s τ owner q p tm.symm hq hp c)
      · simp [hp,hq,c] at cl
    | some j =>
      by_cases c : center (s.time q.1)
      · apply same_colors s τ owner tag valid x ok p q ne tm
        simp_all [color]
      · have ow := owner_good s owner hp hq tm odd ok
        have sl := same_slot s owner hp hq tm ow
        have neq : i≠j := by
          rintro rfl; apply ne; apply Prod.ext sl; exact Fin.ext ((selected_info s owner hp).1.trans (selected_info s owner hq).1.symm)
        rcases lt_or_gt_of_ne neq with lt|gt
        · exact Or.inl (boundary_sorted s τ owner hp hq sl odd (tm.symm ▸ c) lt)
        · exact Or.inr (boundary_sorted s τ owner hq hp sl.symm (tm ▸ odd) c gt)

private theorem cross_shade (bf : Buffered s) (x) (p q : Cell s k)
    (ev : s.time p.1%2=0) (odd : s.time q.1%2=1)
    (near : s.time p.1≤s.time q.1+1 ∧ s.time q.1≤s.time p.1+1) :
    shade s owner tag two x p ≠ shade s owner tag two x q := by
  by_cases w : wrap s x p=true
  · have wt := wrap_time s bf p w
    have off : s.time q.1/8%3≠1 := by omega
    simp [shade,ev,odd,w,off]
  · simp only [shade,ev,if_true,w,if_false,odd,one_ne_zero]
    split <;> simp_all only [ne_eq,reduceCtorEq,not_false_eq_true]
    cases selected s owner x q.1 q.2 <;> split_ifs <;> decide

theorem sharp_colors (valid : ∀ i j,i<j → τ j<τ i → owner i=owner j → tag i≠tag j)
    (bf : Buffered s) (x) (ok : s.independent x) :
    Classes39.IncColors (fun i => (selectedPerm s τ owner x i).val)
      (fun i => shade s owner tag two x ((rowMap s τ owner x).symm i)) := by
  intro i j ij inv eq
  obtain ⟨p,rfl⟩ := (rowMap s τ owner x).surjective i
  obtain ⟨q,rfl⟩ := (rowMap s τ owner x).surjective j
  simp only [Equiv.symm_apply_apply] at eq
  rw [row_at,row_at] at ij inv; simp only [reads] at inv
  have remote' (p q : Cell s k) (far : s.time p.1+1<s.time q.1) (r : Bool) : pos s τ owner x r p<pos s τ owner x r q := by
    apply pos_lt; apply big_before; cases r <;> dsimp [axis,rowAxis,colAxis] <;> omega
  have near : s.time p.1≤s.time q.1+1 ∧ s.time q.1≤s.time p.1+1 := by
    constructor
    · by_contra! z; exact (not_lt_of_gt (remote' q p z true)) ij
    · by_contra! z; exact (not_lt_of_gt (remote' p q z false)) inv
  by_cases tm : s.time p.1=s.time q.1
  · have ne : p≠q := fun e => ij.ne (congrArg _ e)
    rcases shade_aligned s τ owner tag two valid bf x ok p q ne tm eq with a|a
    · exact (not_lt_of_gt (pos_lt s τ owner x false p q ((local_lt s τ owner x false p q (congrArg _ tm)).mpr (a false)))) inv
    · exact (not_lt_of_gt (pos_lt s τ owner x true q p ((local_lt s τ owner x true q p (congrArg _ tm.symm)).mpr (a true)))) ij
  · by_cases ev : s.time p.1%2=0
    · exact cross_shade s owner tag two bf x p q ev (by omega) near eq
    · exact cross_shade s owner tag two bf x q p (by omega) (by omega) near.symm eq.symm
end
end PermanentMod.Frame41.Lanes
