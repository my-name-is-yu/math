import PairsFoldMatrix43
namespace PermanentMod.Pairs43
open Equiv Finset Event40 Event40.Schedule Frame41 Cycle42 Catalog
noncomputable section
open scoped Classical

abbrev Both {n} (a b : Perm (Fin 4)) (p : Perm (Fin n)) := Avoid a p ∧ Avoid b p

private theorem inv_both {n} (a b : Perm (Fin 4)) (A : Matrix (Fin n) (Fin n) ℤ) :
    perAvoid (Both a.symm b.symm) A.transpose=perAvoid (Both a b) A ∧
    detAvoid (Both a.symm b.symm) A.transpose=detAvoid (Both a b) A := by
  let e := Equiv.inv (Perm (Fin n))
  have ev (p) : e p=p.symm := rfl
  have prod (p : Perm (Fin n)) : (∏ i,A.transpose i (p.symm i))=∏ i,A i (p i) := by
    rw [←Equiv.prod_comp p]; simp [Matrix.transpose_apply]
  have good (p : Perm (Fin n)) : Both a.symm b.symm p.symm ↔ Both a b p :=
    and_congr (not_congr (inverse_occ ..)) (not_congr (inverse_occ ..))
  constructor
  all_goals
    first | unfold perAvoid | unfold detAvoid
    rw [←Equiv.sum_comp e]; apply sum_congr rfl; intro p _
    simp only [ev,good,prod]; split <;> simp

private theorem flip_both {n} (a b : Perm (Fin 4)) (A : Matrix (Fin n) (Fin n) ℤ) :
    perAvoid (Both (flip a) (flip b)) (reflect A)=perAvoid (Both a b) A ∧
    detAvoid (Both (flip a) (flip b)) (reflect A)=((Fin.revPerm (n:=n)).sign:ℤ)*detAvoid (Both a b) A := by
  let e : Perm (Perm (Fin n)) := Equiv.mulLeft (Fin.revPerm (n:=n))
  have ev (p) : e p=flip p := rfl
  have w (p : Perm (Fin n)) (i) : reflect A i (flip p i)=A i (p i) := by simp [reflect,Frame41.flip]
  have g (p : Perm (Fin n)) : Both (flip a) (flip b) (flip p) ↔ Both a b p :=
    and_congr (not_congr (flip_occ ..)) (not_congr (flip_occ ..))
  constructor
  · unfold perAvoid; rw [←Equiv.sum_comp e]; simp only [ev,g,w]
    apply sum_congr rfl; intro p _; by_cases h : Both a b p <;> simp [h]
  · unfold detAvoid; rw [←Equiv.sum_comp e,Finset.mul_sum]; apply sum_congr rfl; intro p _
    rw [ev,g]; simp only [w]; split <;> simp [Frame41.flip,Perm.sign_trans,mul_assoc,mul_left_comm]

private theorem folded {v m} (s : Schedule v m) (a : Perm (Fin 4))
    (ha : a=Fold.p1243 ∨ a=Fold.p1324) (g : ℤˣ) :
    ∃ A : Matrix (Fin (Fintype.card (Geo.Slot s)+2)) _ ℤ, ForPair a p1432 A s.count g := by
  obtain ⟨A,sp,h⟩ := Fold.sandwich s a ha g
  refine ⟨A,sp,h _ (fun _ q => ⟨q a ?_,q p1432 (Or.inr (Or.inr rfl))⟩) (fun _ q => q.1)⟩
  rcases ha with h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

def bound {v m} (s : Schedule v m) := max (Fintype.card (Geo.Slot s)) s.nTw+2

/-- The normalized seeds, followed by all simultaneous square symmetries and basis exchange. -/
inductive Hard : Perm (Fin 4) → Perm (Fin 4) → Prop
  | seed_normalized_1234_1243 : Hard p3421 p4321
  | seed_normalized_1234_1324 : Hard p4231 p4321
  | seed_normalized_1234_1342 : Hard p2431 p4321
  | seed_normalized_1234_2341 : Hard p1432 p4321
  | seed_normalized_1243_1324 : Hard p3421 p4231
  | seed_normalized_1243_1342 : Hard p2431 p3421
  | seed_normalized_1243_2134 : Hard p3421 p4312
  | seed_normalized_1243_2314 : Hard p2431 p4312
  | seed_normalized_1243_2341 : Hard p1432 p3421
  | seed_normalized_1324_1342 : Hard p2431 p4231
  | seed_normalized_1324_2341 : Hard p1432 p4231
  | seed_normalized_1342_1423 : Hard p2431 p3241
  | seed_normalized_1342_2314 : Hard p2431 p4132
  | seed_normalized_1342_2341 : Hard p1432 p2431
  | seed_normalized_1342_3124 : Hard p2431 p4213
  | seed_normalized_1342_4123 : Hard p1432 p3241
  | seed_normalized_1432_3214 : Hard p1432 p3214
  | seed_spiral_2143 : Hard p3412 p2143
  | seed_spiral_3142 : Hard p3412 p3142
  | fold1243 : Hard Fold.p1243 p1432
  | fold1324 : Hard Fold.p1324 p1432
  | inverse {a b} : Hard a b → Hard a.symm b.symm
  | reflectBoth {a b} : Hard a b → Hard (flip a) (flip b)
  | swap {a b} : Hard a b → Hard b a

theorem pair_reduction {v m : ℕ} (s : Schedule v m) {a b : Perm (Fin 4)} (h : Hard a b) :
    ∃ n ≤ bound s, ∀ g : ℤˣ, ∃ A : Matrix (Fin n) (Fin n) ℤ, ForPair a b A s.count g := by
  have ls : Fintype.card (Geo.Slot s)+2 ≤ bound s := Nat.add_le_add_right (le_max_left ..) _
  have rs : s.nTw+2 ≤ bound s := Nat.add_le_add_right (le_max_right ..) _
  induction h with
  | seed_normalized_1234_1243 => exact ⟨_, ls, normalized_1234_1243 s⟩
  | seed_normalized_1234_1324 => exact ⟨_, ls, normalized_1234_1324 s⟩
  | seed_normalized_1234_1342 => exact ⟨_, ls, normalized_1234_1342 s⟩
  | seed_normalized_1234_2341 => exact ⟨_, ls, normalized_1234_2341 s⟩
  | seed_normalized_1243_1324 => exact ⟨_, ls, normalized_1243_1324 s⟩
  | seed_normalized_1243_1342 => exact ⟨_, ls, normalized_1243_1342 s⟩
  | seed_normalized_1243_2134 => exact ⟨_, ls, normalized_1243_2134 s⟩
  | seed_normalized_1243_2314 => exact ⟨_, ls, normalized_1243_2314 s⟩
  | seed_normalized_1243_2341 => exact ⟨_, ls, normalized_1243_2341 s⟩
  | seed_normalized_1324_1342 => exact ⟨_, ls, normalized_1324_1342 s⟩
  | seed_normalized_1324_2341 => exact ⟨_, ls, normalized_1324_2341 s⟩
  | seed_normalized_1342_1423 => exact ⟨_, ls, normalized_1342_1423 s⟩
  | seed_normalized_1342_2314 => exact ⟨_, ls, normalized_1342_2314 s⟩
  | seed_normalized_1342_2341 => exact ⟨_, ls, normalized_1342_2341 s⟩
  | seed_normalized_1342_3124 => exact ⟨_, ls, normalized_1342_3124 s⟩
  | seed_normalized_1342_4123 => exact ⟨_, ls, normalized_1342_4123 s⟩
  | seed_normalized_1432_3214 => exact ⟨_, ls, normalized_1432_3214 s⟩
  | seed_spiral_2143 => exact ⟨_, rs, spiral_2143 s⟩
  | seed_spiral_3142 => exact ⟨_, rs, spiral_3142 s⟩
  | fold1243 => exact ⟨_,ls,folded s _ (Or.inl rfl)⟩
  | fold1324 => exact ⟨_,ls,folded s _ (Or.inr rfl)⟩
  | @inverse a b _ ih =>
    obtain ⟨n,bd,h⟩ := ih
    refine ⟨n,bd,fun g => ?_⟩
    obtain ⟨A,sp,p,d⟩ := h g
    have t := inv_both a b A
    exact ⟨_,transpose_sparse A sp,t.1.trans p,t.2.trans d⟩
  | @reflectBoth a b _ ih =>
    obtain ⟨n,bd,h⟩ := ih
    refine ⟨n,bd,fun g => ?_⟩
    let u := (Fin.revPerm (n:=n)).sign
    obtain ⟨A,sp,p,d⟩ := h (u⁻¹*g)
    have t := flip_both a b A
    refine ⟨_,reflect_sparse A sp,t.1.trans p,t.2.trans ?_⟩
    change (u:ℤ)*detAvoid (Both a b) A=_
    rw [show detAvoid (Both a b) A=((u⁻¹*g:ℤˣ):ℤ)*s.count from d]
    rcases Int.units_eq_one_or u with e|e <;> simp [e]
  | @swap a b _ ih =>
    obtain ⟨n,bd,h⟩ := ih
    refine ⟨n,bd,fun g => ?_⟩
    obtain ⟨A,sp,p,d⟩ := h g
    have eq : Both b a (n:=n)=Both a b := funext fun _ => propext and_comm
    exact ⟨A,sp,(congrArg (fun C => perAvoid C A) eq).trans p,(congrArg (fun C => detAvoid C A) eq).trans d⟩

theorem drawing_reduction {X : Type} [LinearOrder X] {v e : ℕ} (d : Drawing X v e)
    {a b : Perm (Fin 4)} (h : Hard a b) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), n ≤ budget v e + 2 ∧ SparseBinary A ∧
      perAvoid (Both a b) A=(d.count:ℤ) ∧ detAvoid (Both a b) A=(d.count:ℤ) := by
  let s := d.compressed.schedule
  obtain ⟨n,bd,program⟩ := pair_reduction s h
  obtain ⟨A,sp,pr,de⟩ := program 1
  have cnt : s.count=d.count :=
    d.compressed.count_eq.trans (Fintype.card_congr (Equiv.subtypeEquivRight (fun _=>Iff.rfl)))
  have mm := Nat.mul_le_mul_right (e+1) d.coordinate_count
  let M := (2*v+e)*(e+1)
  have slots : Fintype.card (Geo.Slot s) ≤ v*(24*M+1)+6*M := by
    apply (Cycle42.slot_bound s).trans
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by dsimp [M]; omega)) (by dsimp [M]; omega)
  have geom : Fintype.card (Geo.Slot s) ≤ budget v e := by
    unfold budget; dsimp [M] at slots; nlinarith
  have cn : s.nTw+2=s.N+2 := by simp [Schedule.nTw,Carrier,Schedule.N,Schedule.size]
  have spiral : s.nTw ≤ budget v e := by
    have lim := d.dimension
    change s.N+2 ≤ _ at lim
    unfold budget; omega
  have lim : bound s ≤ budget v e+2 := Nat.add_le_add_right (max_le geom spiral) _
  exact ⟨n,A,bd.trans lim,sp,by simpa only [cnt] using pr,by simpa [cnt] using de⟩

end
#print axioms drawing_reduction
#print axioms pair_reduction
end PermanentMod.Pairs43
