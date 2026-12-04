import Classes39
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

namespace PermanentMod.Classes39.Spiral
open Finset

/-- Relative directions for the older of two different cells. Next-cell points
share one axis. More distant points obey both directions. -/
def forward (phase : ℕ) (rowUp colUp adjacent : Bool) :=
  match phase with
  | 0 => rowUp && (adjacent || colUp)
  | 1 => colUp && (adjacent || !rowUp)
  | 2 => !rowUp && (adjacent || !colUp)
  | _ => !colUp && (adjacent || rowUp)

/-- The two points are presented in increasing row order. -/
def pairOK (a b : ℕ) (rise : Bool) : Bool :=
  if a=b then rise == decide (a%2=0) else
  if a<b then forward (a%4) true rise (decide (b=a+1))
  else forward (b%4) false (!rise) (decide (a=b+1))

def before (s : Finset ℕ) (x : ℕ) := (s.filter (·<x)).card
private theorem before_lt {s : Finset ℕ} {a b : ℕ} (ha : a ∈ s) (ab : a<b) :
    before s a < before s b := by
  apply card_lt_card
  have su : s.filter (·<a) ⊆ s.filter (·<b) := by
    intro x hx
    obtain ⟨xm,xa⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xm,lt_trans xa ab⟩
  apply (Finset.ssubset_iff_of_subset su).2
  exact ⟨a, by simp [ha,ab], by simp⟩

private theorem before_succ {s : Finset ℕ} {a : ℕ} (ha : a ∈ s) :
    before s (a+1) = before s a + 1 := by
  have eq : s.filter (·<a+1) = insert a (s.filter (·<a)) := by
    ext i
    simp only [mem_filter,mem_insert]
    constructor
    · intro ⟨hi,lt⟩; by_cases h : i=a
      · exact Or.inl h
      · exact Or.inr ⟨hi,by omega⟩
    · rintro (rfl|⟨hi,lt⟩)
      · exact ⟨ha,by omega⟩
      · exact ⟨hi,by omega⟩
  simp [before,eq]

def pack (s : Finset ℕ) (v : ℕ) := 4 * before s (v/4) + v%4

private theorem pack_near {s : Finset ℕ} {a b : ℕ}
    (ha : a/4∈s) (ha' : a/4+1∈s) (ab : a<b) :
    pack s a < pack s b ∧ (pack s b = pack s a+1 ↔ b=a+1) := by
  unfold pack
  by_cases eq : a/4=b/4
  · rw [eq]; omega
  by_cases next : b/4=a/4+1
  · rw [next,before_succ ha]; omega
  have gap : a/4+1<b/4 := by omega
  have h := before_lt ha' gap
  rw [before_succ ha] at h
  omega

private theorem pack_ok {s : Finset ℕ} {a b : ℕ}
    (a0 : a/4∈s) (a1 : a/4+1∈s) (b0 : b/4∈s) (b1 : b/4+1∈s) (r : Bool) :
    pairOK (pack s a) (pack s b) r = pairOK a b r := by
  have md (x : ℕ) : pack s x % 4 = x % 4 := by unfold pack; omega
  have md2 (x : ℕ) : pack s x % 2 = x % 2 := by unfold pack; omega
  rcases lt_trichotomy a b with h|rfl|h
  · obtain ⟨u,v⟩ := pack_near a0 a1 h
    simp only [pairOK,if_neg (ne_of_lt h),if_neg (ne_of_lt u),if_pos h,if_pos u,md,propext v]
  · simp [pairOK,md2]
  · obtain ⟨u,v⟩ := pack_near b0 b1 h
    simp only [pairOK,if_neg (ne_of_gt h),if_neg (ne_of_gt u),if_neg (not_lt_of_gt h),
      if_neg (not_lt_of_gt u),md,propext v]

/-- Four cells, six pair tests, in row order 01,02,03,12,13,23. -/
def allowed (a b c d : ℕ) (u v w x y z : Bool) :=
  pairOK a b u && pairOK a c v && pairOK a d w &&
  pairOK b c x && pairOK b d y && pairOK c d z

/-- 2143, 3412 and 3142, respectively. -/
def conflict (a b c d : ℕ) :=
  allowed a b c d false true true true true false ||
  allowed a b c d true false false false false true ||
  allowed a b c d false true false true true false



-- Bit d is the permissible direction between cells a and d. The kernel
-- certifies both tables against pairOK before checking intersections.
private def mask (a : ℕ) (r : Bool) : ℕ :=
  if r then ([68719476735, 4, 4, 4, 68719476732, 68, 68, 68, 68719476676, 1092, 1092, 1092, 68719475780, 17476, 17476, 17476, 68719461444, 279620, 279620, 279620, 68719232068, 4473924, 4473924, 4473924, 68715562052, 71582788, 71582788, 71582788, 68656841796, 1145324612, 1145324612, 1145324612, 67717317700, 18325193796, 18325193796, 18325193796] : List ℕ)[a]?.getD 0
  else ([2, 2, 2, 68719476734, 34, 34, 34, 68719476706, 546, 546, 546, 68719476258, 8738, 8738, 8738, 68719469090, 139810, 139810, 139810, 68719354402, 2236962, 2236962, 2236962, 68717519394, 35791394, 35791394, 35791394, 68688159266, 572662306, 572662306, 572662306, 68218397218, 9162596898, 9162596898, 9162596898, 60702204450] : List ℕ)[a]?.getD 0

set_option maxRecDepth 20000
set_option maxHeartbeats 0
private theorem table : ∀ (a d : Fin 36) (r : Bool),
    (mask a r).testBit d = pairOK a d r := by decide

private def pass (a b c : ℕ) (u v w x y z : Bool) :=
  !(pairOK a b u && pairOK a c v && pairOK b c x) ||
  decide ((mask a w &&& mask b y &&& mask c z) = 0)

private def pass3 (a b c : ℕ) := pass a b c false true true true true false &&
  pass a b c true false false false false true && pass a b c false true false true true false

private def slice (a : ℕ) := (List.range 36).all (fun b => (List.range 36).all (pass3 a b))
private theorem slice0 : slice 0 = true := by decide
private theorem slice1 : slice 1 = true := by decide
private theorem slice2 : slice 2 = true := by decide
private theorem slice3 : slice 3 = true := by decide
private theorem slice4 : slice 4 = true := by decide
private theorem slice5 : slice 5 = true := by decide
private theorem slice6 : slice 6 = true := by decide
private theorem slice7 : slice 7 = true := by decide
private theorem slice8 : slice 8 = true := by decide
private theorem slice9 : slice 9 = true := by decide
private theorem slice10 : slice 10 = true := by decide
private theorem slice11 : slice 11 = true := by decide
private theorem slice12 : slice 12 = true := by decide
private theorem slice13 : slice 13 = true := by decide
private theorem slice14 : slice 14 = true := by decide
private theorem slice15 : slice 15 = true := by decide
private theorem slice16 : slice 16 = true := by decide
private theorem slice17 : slice 17 = true := by decide
private theorem slice18 : slice 18 = true := by decide
private theorem slice19 : slice 19 = true := by decide
private theorem slice20 : slice 20 = true := by decide
private theorem slice21 : slice 21 = true := by decide
private theorem slice22 : slice 22 = true := by decide
private theorem slice23 : slice 23 = true := by decide
private theorem slice24 : slice 24 = true := by decide
private theorem slice25 : slice 25 = true := by decide
private theorem slice26 : slice 26 = true := by decide
private theorem slice27 : slice 27 = true := by decide
private theorem slice28 : slice 28 = true := by decide
private theorem slice29 : slice 29 = true := by decide
private theorem slice30 : slice 30 = true := by decide
private theorem slice31 : slice 31 = true := by decide
private theorem slice32 : slice 32 = true := by decide
private theorem slice33 : slice 33 = true := by decide
private theorem slice34 : slice 34 = true := by decide
private theorem slice35 : slice 35 = true := by decide
private theorem slices : (List.range 36).all slice = true := by
  have eq : List.range 36 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] := by decide
  rw [eq]
  simp only [List.all_cons,List.all_nil,Bool.true_and,slice0, slice1, slice2, slice3, slice4, slice5, slice6, slice7, slice8, slice9, slice10, slice11, slice12, slice13, slice14, slice15, slice16, slice17, slice18, slice19, slice20, slice21, slice22, slice23, slice24, slice25, slice26, slice27, slice28, slice29, slice30, slice31, slice32, slice33, slice34, slice35]

private theorem pass_sound (a b c d : Fin 36) {u v w x y z : Bool}
    (hh : pass a b c u v w x y z = true) :
    allowed a b c d u v w x y z=false := by
  simp only [pass,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hh
  rcases hh with h|h
  · unfold allowed
    revert h
    generalize pairOK a b u=A
    generalize pairOK a c v=B
    generalize pairOK b c x=C
    cases A <;> cases B <;> cases C <;> simp
  · have hb := congrArg (fun n : ℕ => n.testBit d) h
    simp only [Nat.testBit_and,table,Nat.zero_testBit] at hb
    unfold allowed
    revert hb
    generalize pairOK a d w=A
    generalize pairOK b d y=B
    generalize pairOK c d z=C
    cases A <;> cases B <;> cases C <;> simp

private theorem small (a b c d : Fin 36) : conflict a b c d = false := by
  have ha := List.all_eq_true.mp slices a.val (List.mem_range.mpr a.isLt)
  have hb := List.all_eq_true.mp ha b.val (List.mem_range.mpr b.isLt)
  have hc := List.all_eq_true.mp hb c.val (List.mem_range.mpr c.isLt)
  change pass3 a b c = true at hc
  simp only [pass3,Bool.and_eq_true] at hc
  simp [conflict, pass_sound a b c d hc.1.1, pass_sound a b c d hc.1.2, pass_sound a b c d hc.2]

theorem no_spiral_conflict (a b c d : ℕ) : conflict a b c d = false := by
  let s : Finset ℕ := {a/4,a/4+1,b/4,b/4+1,c/4,c/4+1,d/4,d/4+1}
  have size : s.card ≤ 8 := by
    have z := List.toFinset_card_le ([a/4,a/4+1,b/4,b/4+1,c/4,c/4+1,d/4,d/4+1] : List ℕ)
    simpa [s] using z
  have bound (v : ℕ) : pack s v < 36 := by
    have h := Finset.card_le_card (Finset.filter_subset (fun x => x<v/4) s)
    change before s (v/4) ≤ s.card at h
    unfold pack; omega
  have z := small ⟨_,bound a⟩ ⟨_,bound b⟩ ⟨_,bound c⟩ ⟨_,bound d⟩
  change conflict (pack s a) (pack s b) (pack s c) (pack s d) = false at z
  have aa : a/4∈s := by simp [s]
  have ab : a/4+1∈s := by simp [s]
  have ba : b/4∈s := by simp [s]
  have bb : b/4+1∈s := by simp [s]
  have ca : c/4∈s := by simp [s]
  have cb : c/4+1∈s := by simp [s]
  have da : d/4∈s := by simp [s]
  have db : d/4+1∈s := by simp [s]
  simpa only [conflict,allowed,pack_ok aa ab ba bb,pack_ok aa ab ca cb,
    pack_ok aa ab da db,pack_ok ba bb ca cb,pack_ok ba bb da db,pack_ok ca cb da db] using z

abbrev Six := Bool × Bool × Bool × Bool × Bool × Bool
def rises (τ : Fin 4 → ℕ) : Six :=
  (decide (τ 0<τ 1),decide (τ 0<τ 2),decide (τ 0<τ 3),
   decide (τ 1<τ 2),decide (τ 1<τ 3),decide (τ 2<τ 3))

def forbidden (τ : Fin 4 → ℕ) : Prop :=
  rises τ = (false,true,true,true,true,false) ∨
  rises τ = (true,false,false,false,false,true) ∨
  rises τ = (false,true,false,true,true,false)

theorem spiral_excludes {n : ℕ} (τ : Fin 4 → ℕ) (p : Fin n → ℕ) (cell : Fin n → ℕ)
    (bad : forbidden τ)
    (grid : ∀ i j, i<j → pairOK (cell i) (cell j) (decide (p i<p j))=true) :
    ¬ Occurs τ p := by
  rintro ⟨f,hf,ord⟩
  let c (i : Fin 4) := cell (f i)
  have get (i j : Fin 4) (h : i<j) : pairOK (c i) (c j) (decide (τ i<τ j))=true := by
    have z := grid _ _ (hf h)
    by_cases hτ : τ i < τ j
    · simpa [c, hτ, (ord i j).mp hτ] using z
    · have hp : ¬ p (f i) < p (f j) := fun hh => hτ ((ord i j).mpr hh)
      simpa [c, hτ, hp] using z
  let acc : Six → Bool := fun (u,v,w,x,y,z) =>
    allowed (c 0) (c 1) (c 2) (c 3) u v w x y z
  have one : acc (rises τ) = true := by
    simp only [acc,rises,allowed,get (0:Fin 4) 1 (by decide),get 0 2 (by decide),
      get 0 3 (by decide),get 1 2 (by decide),get 1 3 (by decide),get 2 3 (by decide)]
    rfl
  have no := no_spiral_conflict (c 0) (c 1) (c 2) (c 3)
  rcases bad with b|b|b <;> rw [b] at one <;> simp only [acc] at one <;> simp [conflict,one] at no

#print axioms spiral_excludes
#print axioms no_spiral_conflict
end PermanentMod.Classes39.Spiral
