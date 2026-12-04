import Core.SignedSquarePins
namespace SignedSquare
open Finset Equiv AvoidanceClasses
noncomputable section
open Classical

abbrev Color := Bool × Bool
def axis : EasyGrid.Axis Color := ⟨fun x => 2*x.1.toNat+x.2.toNat,Prod.snd⟩
private theorem coh : EasyGrid.Coherent axis := by unfold EasyGrid.Coherent; decide
def rank {n : ℕ} (g : Fin n → Color) := EasyGrid.axisRank axis g
def splitAt {n : ℕ} (g : Fin n → Color) := (univ.filter (fun i => (g i).1=false)).card
theorem split_le {n : ℕ} (g : Fin n → Color) : splitAt g ≤ n := by
  simpa [splitAt] using card_le_card (filter_subset (fun i => (g i).1=false) (univ : Finset (Fin n)))

private theorem bandOrder {n : ℕ} {g : Fin n → Color} {i j : Fin n}
    (hi : (g i).1=false) (hj : (g j).1=true) : rank g i<rank g j := by
  rw [rank,EasyGrid.rank_lt _ coh]
  have b : axis.strip (g i)<axis.strip (g j) := by
    rcases e : g i with ⟨u,v⟩; rcases f : g j with ⟨x,y⟩
    rw [e] at hi; rw [f] at hj; simp only at hi hj; subst u; subst x
    cases v <;> cases y <;> decide
  have b' := Nat.mul_le_mul_right (n+1) b
  rw [Nat.succ_mul] at b'
  have lt (k : Fin n) : (if axis.negative (g k) then k.rev.val else k.val)<n+1 := by
    split <;> first | exact Nat.lt_succ_of_lt k.isLt | exact Nat.lt_succ_of_lt k.rev.isLt
  have := lt i; unfold EasyGrid.key; omega

theorem rank_side {n : ℕ} (g : Fin n → Color) (i : Fin n) :
    side (splitAt g) (rank g i).val=(g i).1 := by
  let lower := univ.filter (fun j => rank g j < rank g i)
  have card : lower.card=(rank g i).val := by
    have eq : lower.map (rank g).toEmbedding = Iio (rank g i) := by ext j; simp [lower]
    rw [←card_map (rank g).toEmbedding,eq,Fin.card_Iio]
  cases hi : (g i).1 with
  | false =>
    have lt : lower.card < splitAt g := by
      apply card_lt_card; apply (ssubset_iff_of_subset ?_).mpr
      · exact ⟨i,by simp [hi],by simp [lower]⟩
      · intro j hj; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
        cases h : (g j).1 with
        | false => rfl
        | true => exact False.elim ((bandOrder hi h).not_gt (mem_filter.mp hj).2)
    simp [side,←card,lt.not_ge]
  | true =>
    have le : splitAt g ≤ lower.card := by
      apply card_le_card; intro j hj
      exact mem_filter.mpr ⟨mem_univ _,bandOrder (mem_filter.mp hj).2 hi⟩
    simp [side,←card,le]

def earlier (u v b : Bool) : Bool := if u=v then b ^^ u else v

private theorem forward {n : ℕ} (g : Fin n → Color) {i j : Fin n}
    (ij : i<j) (same : (g i).1=(g j).1) :
    decide (rank g j<rank g i)=earlier (g j).2 (g i).2 false := by
  have iff := (EasyGrid.rank_lt axis coh g j i).trans (EasyGrid.key_lt coh g ij)
  change decide (EasyGrid.axisRank axis g j < EasyGrid.axisRank axis g i) = _
  rcases Bool.eq_false_or_eq_true (earlier (g j).2 (g i).2 false) with he|he <;> rw [he] <;> simp only [decide_eq_false_iff_not,decide_eq_true_eq] <;> rw [iff] <;> revert he
  all_goals
    rcases e : g i with ⟨a,b⟩; rcases f : g j with ⟨c,d⟩
    rw [e,f] at same; simp only at same; subst c
    cases a <;> cases b <;> cases d <;> unfold EasyGrid.back <;> decide

theorem rank_compare {n : ℕ} (g : Fin n → Color) {i j : Fin n} (ne : i≠j)
    (same : (g i).1=(g j).1) :
    decide (rank g i<rank g j)=earlier (g i).2 (g j).2 (decide (i<j)) := by
  rcases lt_or_gt_of_ne ne with h|h
  · have rev := forward g h same
    have comp : decide (rank g i<rank g j)= !(decide (rank g j<rank g i)) := by
      have diff := (rank g).injective.ne ne
      rcases lt_or_gt_of_ne diff with lt|gt
      · simp [lt,lt.not_gt]
      · simp [gt,gt.not_gt]
    rw [comp,rev,decide_eq_true h]
    cases (g i).2 <;> cases (g j).2 <;> rfl
  · simpa [h.not_gt] using forward g h same.symm

theorem cells_xor {ι : Type*} (m : Fin 16) (x y : ι → ℕ) (r c : ℕ)
    (xi : Function.Injective x) (yi : Function.Injective y) :
    Cells m x y r c ↔ ∀ i j, i≠j → side r (x i)=side r (x j) →
      side c (y i)=side c (y j) →
      (decide (x i<x j) ^^ decide (y i<y j))=signAt m (side r (x i)) (side c (y i)) := by
  constructor
  · intro h i j ne a b
    rcases lt_or_gt_of_ne (xi.ne ne) with lt|gt
    · have v := h i j lt a b
      rcases lt_or_gt_of_ne (yi.ne ne) with w|w <;> simpa [lt,w,w.not_gt] using v
    · have v := h j i gt a.symm b.symm
      simpa [gt.not_gt,←a,←b] using v
  · intro h i j ij a b
    have u := h i j (fun e => ij.ne (congrArg x e)) a b
    rcases lt_or_gt_of_ne (yi.ne (fun e => ij.ne (congrArg x e))) with w|w <;>
      simpa [ij,w,w.not_gt] using u

private theorem logic : ∀ a b h x y : Bool,
    ((earlier a b x ^^ earlier (a ^^ h) (b ^^ h) y)=h) ↔ (a=b → x=y) := by decide

/-- In equal physical bands, different sheets already have the right relative sign. -/
theorem sorted_iff {n : ℕ} (m : Fin 16) (g h : Fin n → Color) (p : PermN n)
    (compatible : ∀ i, (h (p i)).2 = ((g i).2 ^^ signAt m (g i).1 (h (p i)).1)) :
    fits m (reindex (rank g) (rank h) p) (splitAt g) (splitAt h) ↔
    ∀ i j, i≠j → (g i).1=(g j).1 → (h (p i)).1=(h (p j)).1 → (g i).2=(g j).2 →
      decide (i<j)=decide (p i<p j) := by
  let q := reindex (rank g) (rank h) p
  have app (i) : q (rank g i)=rank h (p i) := by
    change rank h (p ((rank g).symm (rank g i)))=_; simp
  have eq (i j : Fin n) (ne : i≠j) (a : (g i).1=(g j).1) (b : (h (p i)).1=(h (p j)).1) :
      ((decide (rank g i<rank g j) ^^ decide (rank h (p i)<rank h (p j)))=signAt m (g i).1 (h (p i)).1) ↔
        ((g i).2=(g j).2 → decide (i<j)=decide (p i<p j)) := by
    rw [rank_compare g ne a,rank_compare h (p.injective.ne ne) b,compatible,compatible,←a,←b,logic]
  change Cells m Fin.val (fun i => (q i).val) _ _ ↔ _
  rw [cells_xor m Fin.val (fun i => (q i).val) _ _ Fin.val_injective (Fin.val_injective.comp q.injective)]
  constructor
  · intro H i j ne a b
    apply (eq i j ne a b).mp
    have k := H (rank g i) (rank g j) ((rank g).injective.ne ne)
    simpa only [app,rank_side,Fin.lt_def] using k (by simpa only [rank_side] using a)
      (by simpa only [app,rank_side] using b)
  · intro H i j; obtain ⟨i,rfl⟩ := (rank g).surjective i; obtain ⟨j,rfl⟩ := (rank g).surjective j
    simp only [app,rank_side]
    intro ne a b
    have diff : i≠j := fun E => ne (congrArg (rank g) E)
    exact (eq i j diff a b).mpr (H i j diff a b)

end
end SignedSquare
