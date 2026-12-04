import ClassesSharp41
namespace PermanentMod.Frame41.Lanes
open Equiv Finset Event40 Event40.Schedule
noncomputable section
open scoped Classical
variable {v m k h : ℕ} (s : Schedule v m) (τ : Perm (Fin k)) (owner : Fin k → Bool) (tag : Fin k → Fin h)

private theorem remote (x) (p q : Cell s k) (far : s.time p.1+1<s.time q.1) (r : Bool) :
    pos s τ owner x r p<pos s τ owner x r q := by
  apply pos_lt; apply big_before
  cases r <;> dsimp [axis,rowAxis,colAxis] <;> omega

structure HeightPlan {k : ℕ} (τ : Perm (Fin k)) where
  height : ℕ
  colors : ℕ
  two : 2≤colors
  gap : colors+1 < height
  chain : Classes39.Decreases (fun i => (τ i).val) height
  side : Fin k → Bool
  tag : Fin k → Fin colors
  valid : ∀ i j,i<j → τ j<τ i → side i=side j → tag i≠tag j

theorem no_pattern (bf : Buffered s) (P : HeightPlan τ) (x) (ok : s.independent x) : Avoid τ (selectedPerm s τ P.side x) := by
  exact Classes39.height_excludes (by simpa [Nat.add_comm] using P.gap :
    Fintype.card (Option (Fin P.colors))<P.height) P.chain
      (sharp_colors s τ P.side P.tag P.two P.valid bf x ok)

private def slotAt (j) (w : Fin v) (lo : s.first w≤j) (hi : j≤s.last w) : s.Slot :=
  .inl ⟨w,⟨8*j+5-8*s.first w,by unfold len; omega⟩⟩

private theorem time_slot (j w lo hi) : s.time (slotAt s j w lo hi)=8*j+5 := by
  dsimp [time,slotAt]; omega

private theorem chosen (bf : Buffered s) {x : Fin v → Bool} {j a b} (ev : s.edge j=some (a,b)) (ha : x a=true)
    (hb : x b=true) (i : Fin k) :
    ∃ z : Cell s k,s.time z.1=8*j+5 ∧ selected s owner x z.1 z.2=some i := by
  obtain ⟨ab,al,ar,bl,br⟩ := s.valid j a b ev
  let l : Lane k := ⟨i.val,by have := i.isLt; omega⟩
  have eq (w lo hi) : ∀ (on : x w=true) (role : portOwner (some (a,b)) w=some (owner i)),
      selected s owner x (slotAt s j w lo hi) l=some i := by
    intro on role
    have tm := time_slot s j w lo hi
    change 8*s.first w+(8*j+5-8*s.first w)=8*j+5 at tm
    dsimp only [selected,l,slotAt,Fin.eta,Fin.is_lt,dif_pos,tm]
    have endne : j ≠ s.last w := by have A := bf.2.2 _ _ _ ev; have B := bf.2.1 w; omega
    simp [endne,tm,show (8*j+5)/8=j by omega,show (8*j+5)%2=1 by omega,digit,on,ev,role]
  cases h : owner i
  · exact ⟨(slotAt s j a al ar,l),time_slot s j a al ar,eq a al ar ha (by simp [portOwner,h])⟩
  · exact ⟨(slotAt s j b bl br,l),time_slot s j b bl br,eq b bl br hb (by simp [portOwner,h,ab.ne.symm])⟩

theorem forced (bf : Buffered s) {x j a b} (ev : s.edge j=some (a,b)) (ha : x a=true)
    (hb : x b=true) : Occ τ (selectedPerm s τ owner x) := by
  choose z tm sel using chosen s owner bf ev ha hb
  have ac (r : Bool) : active (axis r (8*j+5)) := by cases r <;> dsimp [active,axis,rowAxis,colAxis] <;> omega
  have key' (r : Bool) (i : Fin k) : localKey s τ owner x r (z i).1 (z i).2 =
      radix v*(2*k+1)+(if r then i else τ i).val := by
    rw [local_mark s τ owner x r (z i)]; simp only [mark,tm,ac,if_true,sel]
    cases r <;> dsimp [score,axis,rowAxis,colAxis] <;> split_ifs <;> first | rfl | omega
  have comp (r : Bool) (i j' : Fin k) (lt : (if r then i else τ i)<(if r then j' else τ j')) :
      pos s τ owner x r (z i)<pos s τ owner x r (z j') := by
    apply pos_lt; apply (local_lt ..).mpr
    · rw [key',key']; exact Nat.add_lt_add_left lt _
    · rw [tm,tm]
  refine ⟨fun i => pos s τ owner x true (z i),fun i j h => comp true i j h,fun i j => ?_⟩
  rw [reads,reads]; constructor
  · exact comp false i j
  · intro h; by_cases e : τ i<τ j
    · exact e
    exfalso
    rcases lt_or_eq_of_le (le_of_not_gt e) with lt|eq
    · exact (not_lt_of_gt h) (comp false j i lt)
    · exact h.ne (congrArg _ (congrArg z (τ.injective eq.symm)))

theorem count_signed {n : ℕ} (B : Perm (Fin n) → Prop)
    (p : (Fin v → Bool) → Perm (Fin n)) (inj : Function.Injective p)
    (dec : ∀ r,Pad.union (p zeroBit) (p (fun _=>true)) r ↔ ∃ x,p x=r)
    (accept : ∀ x,B (p x) ↔ s.independent x)
    (co : ∀ x,(p x).sign=(p zeroBit).sign) :
    let A := binaryUnion (p zeroBit) (p (fun _=>true))
    perAvoid B A=(s.count:ℤ) ∧ detAvoid B A=((p zeroBit).sign:ℤ)*s.count := by
  let A := binaryUnion (p zeroBit) (p (fun _=>true))
  let f (x : {x // s.independent x}) := p x.1
  have fi : Function.Injective f := fun _ _ eq => Subtype.ext (inj eq)
  have w (r) : (∏ i,A i (r i))=if Pad.union (p zeroBit) (p (fun _=>true)) r then 1 else 0 := by
    split_ifs with z
    · exact prod_eq_one (fun i _ => if_pos (z i))
    · change ¬∀ i,_ at z; push_neg at z; obtain ⟨i,h1,h2⟩ := z
      exact prod_eq_zero (mem_univ i) (if_neg (not_or.mpr ⟨h1,h2⟩))
  have zero (r) (hr : r∉Set.range f) (good : B r) : (∏ i,A i (r i))=0 := by
    rw [w,if_neg]; rintro hit; obtain ⟨x,rfl⟩ := (dec r).mp hit; exact hr ⟨⟨x,(accept x).mp good⟩,rfl⟩
  have one (x : {x // s.independent x}) : (∏ i,A i ((f x) i))=1 := by rw [w,if_pos ((dec _).mpr ⟨x.1,rfl⟩)]
  constructor
  · change perAvoid B A=_
    have eq : (∑ _ : {x // s.independent x},(1:ℤ))=(s.count:ℤ) := by simp [count]
    rw [←eq]; symm; apply Fintype.sum_of_injective f fi
    · intro r hr; by_cases g : B r <;> simp [g,zero r hr]
    · intro x; simp [one,(accept x.1).mpr x.2, f]
  · change detAvoid B A=_
    have eq : (∑ _ : {x // s.independent x},((p zeroBit).sign:ℤ))=((p zeroBit).sign:ℤ)*s.count := by simp [count,mul_comm]
    rw [←eq]; symm; apply Fintype.sum_of_injective f fi
    · intro r hr; by_cases g : B r <;> simp [g,zero r hr]
    · intro x; rw [if_pos ((accept x.1).mpr x.2),one, mul_one]; exact_mod_cast (co x.1).symm

theorem height_reduction (bf : Buffered s) (P : HeightPlan τ) :
    ∃ (A : Matrix (Fin (size (k:=k) s)) (Fin (size (k:=k) s)) ℤ) (sign : ℤˣ),
      SparseBinary A ∧ perAvoid (Avoid τ) A=(s.count:ℤ) ∧ detAvoid (Avoid τ) A=(sign:ℤ)*s.count := by
  have accept (x) : Avoid τ (selectedPerm s τ P.side x) ↔ s.independent x := by
    constructor
    · intro ok j a b ev both; exact ok (forced s τ P.side bf ev both.1 both.2)
    · exact no_pattern s τ bf P x
  exact ⟨_,_,union_sparse ..,count_signed s _ _ (perm_inj ..) (fun r => perm_decode s τ P.side r) accept (fun x => common_sign s τ P.side x)⟩

#print axioms height_reduction
end
end PermanentMod.Frame41.Lanes
