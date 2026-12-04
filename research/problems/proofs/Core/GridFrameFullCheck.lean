import Core.GridFrameBox
namespace CyclicGrid.Pins.FullCheck
open FiniteTest AvoidanceClasses GridCycleWalls Equiv
abbrev Cuts := Fin 3 → ℕ
abbrev Point := Fin 12
def xlab (v : Cuts) (i : Point) := label2 (v 0) i.val
def ylab (v : Cuts) (i : Point) := label (v 1) (v 2) i.val

def set (v : Cuts) (i : Fin 3) (m : ℕ) : Cuts := fun j => if i=j then m else v j
inductive Tree
| good
| bad (i j : Point)
| fork (d : Fin 3) (m : ℕ) (l r : Tree)
def test (M : Fin 2 → Fin 3 → Option Bool) (p : Point → Point) (lo hi : Cuts) : Tree → Bool
| .good => decide (3<lo 0 ∧ hi 0<9 ∧ 2<lo 1 ∧ hi 1<6 ∧ 6<lo 2 ∧ hi 2<10)
| .bad i j =>
  let u:=xlab lo i
  let v:=ylab lo (p i)
  decide (xlab hi i=u ∧ xlab lo j=u ∧ xlab hi j=u ∧ ylab hi (p i)=v ∧ ylab lo (p j)=v ∧ ylab hi (p j)=v) &&
    (match M u v with | none => true | some s => decide (i<j) && (decide (p j<p i) != s))
| .fork d m l r => test M p lo (set hi d m) l && test M p (set lo d (m+1)) hi r

theorem mx (i : Point) {u v : Cuts} (h : u≤v) : xlab v i≤xlab u i := by
  have a : u 0≤v 0 := h 0;unfold xlab label2;split_ifs <;> first | decide | omega
theorem my (i : Point) {u v : Cuts} (h : u≤v) : ylab v i≤ylab u i := by
  have a : u 1≤v 1 := h 1;have b : u 2≤v 2 := h 2;unfold ylab label;split_ifs <;> first | decide | omega

theorem sound (M : Fin 2 → Fin 3 → Option Bool) (p : Point → Point)
    (v : Cuts) (okV : ok M p (xlab v) (ylab v)=true) (T : Tree) (lo hi : Cuts)
    (lower : lo≤v) (upper : v≤hi) (pass : test M p lo hi T=true) :
    (3<v 0 ∧ v 0<9) ∧ (2<v 1 ∧ v 1<6 ∧ 6<v 2 ∧ v 2<10) := by
  induction T generalizing lo hi with
  | good =>
    simp only [test,decide_eq_true_eq] at pass
    exact ⟨⟨pass.1.trans_le (lower 0),(upper 0).trans_lt pass.2.1⟩,pass.2.2.1.trans_le (lower 1),(upper 1).trans_lt pass.2.2.2.1,pass.2.2.2.2.1.trans_le (lower 2),(upper 2).trans_lt pass.2.2.2.2.2⟩
  | bad i j =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨⟨a,b,c,d,e,f⟩,bad⟩:=pass
    have lock {α : Type} [LinearOrder α] (l u v z : α) (L : v≤l) (U : u≤v) (ll : l=z) (uu : u=z) : v=z := by grind
    apply False.elim (obstruct okV i j (xlab lo i) (ylab lo (p i))
      (lock _ _ _ _ (mx i lower) (mx i upper) rfl a) (lock _ _ _ _ (mx j lower) (mx j upper) b c)
      (lock _ _ _ _ (my (p i) lower) (my (p i) upper) rfl d) (lock _ _ _ _ (my (p j) lower) (my (p j) upper) e f) ?_)
    cases h : M (xlab lo i) (ylab lo (p i)) with
    | none => rfl
    | some s => rw [h] at bad;revert bad;cases s <;> cases decide (i<j) <;> cases decide (p j<p i) <;> decide
  | fork d m l r il ir =>
    simp only [test,Bool.and_eq_true] at pass
    obtain ⟨pl,pr⟩ := pass
    by_cases z : v d≤m
    · apply il lo (set hi d m) lower _ pl
      intro j;by_cases eq : d=j
      · subst j;simpa [set] using z
      · simpa [set,eq] using upper j
    · apply ir (set lo d (m+1)) hi _ upper pr
      intro j;by_cases eq : d=j
      · subst j;simpa [set] using Nat.lt_of_not_ge z
      · simpa [set,eq] using lower j

theorem center2 {r : ℕ} (lo : 3<r) (hi : r<9) :
    pinnedPoint (t:=12) (![3,9] : Fin 2 → ℕ) (fun i => label2 r i.val)=true := by
  simp only [pinnedPoint,List.all_eq_true,List.mem_finRange,forall_const,Bool.and_eq_true,List.any_eq_true,
    decide_eq_true_eq,true_and]
  intro z;fin_cases z
  · exact ⟨⟨2,by decide,show label2 r 2=0 by simp [label2,show 2<r by omega]⟩,
      ⟨3,by decide,show label2 r 3=0 by simp [label2,lo]⟩⟩
  · exact ⟨⟨8,by decide,show label2 r 8=1 by simp [label2,show ¬8<r by omega]⟩,
      ⟨9,by decide,show label2 r 9=1 by simp [label2,show ¬9<r by omega]⟩⟩
end CyclicGrid.Pins.FullCheck
