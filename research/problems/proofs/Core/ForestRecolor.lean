import Core.ForestColor
namespace ForestGrid
open Finset Equiv EasyGrid ForestRecognizer AvoidanceClasses
variable {a b n : ℕ}
abbrev Ann (a b : ℕ) := Cell a b × Bool
/-- Guess an alternative cell for every point. The unique marked point has a
smaller cell code; all points physically to its left keep their original cell. -/
def painted (M : Fin a → Fin b → Option Bool) (x y : Axis (Cell a b)) : Test (Cell a b) (Ann a b) where
  letter u z := (M z.1.1 z.1.2).isSome && (!z.2 || decide (code z.1 < code u))
  pair u v :=
    let r:=forward x u.1 v.1
    let c:=forward y u.1 v.1
    pairOK M u.2.1 v.2.1 r c &&
      (!u.2.2 || !v.2.2) &&
      (!u.2.2 || r || decide (v.1=v.2.1)) &&
      (!v.2.2 || !r || decide (u.1=u.2.1))
  finish s := decide (∃ z∈s,z.2.2=true)

def colors (x : Axis (Cell a b)) (w : Fin n → Cell a b) (i : Fin n) := w ((axisRank x w).symm i)
def cost (f : Fin n → Cell a b) : Lex (Fin n → ℕ) := toLex (fun i=>code (f i))
theorem cost_inj : Function.Injective (@cost a b n) := by
  intro f g e;funext i;exact code_inj (congrFun (congrArg ofLex e) i)

theorem gridded_time (M : Fin a → Fin b → Option Bool) (x y : Axis (Cell a b)) (cx : Coherent x) (cy' : Coherent y)
    (w f : Fin n → Cell a b) :
    Grids M (perm x y w) (f ∘ (axisRank x w).symm) ↔
    (∀ i,(M (f i).1 (f i).2).isSome) ∧ ∀ i j,i < j →
      pairOK M (f i) (f j) (forward x (w i) (w j)) (forward y (w i) (w j))=true := by
  let r:=axisRank x w
  let c:=axisRank y w
  have at' (i) : perm x y w (r i)=c i := by simp [perm,r,c]
  constructor
  · rintro ⟨occ,pairs⟩
    exact ⟨fun i=>by simpa [r] using occ (r i),fun i j lt=>by
      have z:=pairs (r i) (r j) (r.injective.ne lt.ne)
      simpa only [Function.comp_apply,Equiv.symm_apply_apply,at',forward_eq x cx w lt,forward_eq y cy' w lt,r,c] using z⟩
  · rintro ⟨occ,pairs⟩
    refine ⟨fun i=>occ _,?_⟩
    intro i j ne; obtain ⟨i,rfl⟩:=r.surjective i; obtain ⟨j,rfl⟩:=r.surjective j
    change pairOK M (f (r.symm (r i))) (f (r.symm (r j))) _ _=true
    simp only [Equiv.symm_apply_apply,at']
    have h (u v) (lt:u < v) := pairs u v lt
    have eq (u v) (lt:u < v) := (show pairOK M (f u) (f v) (decide (r u < r v)) (decide (c u < c v))=true
      by simpa only [r,c,forward_eq x cx w lt,forward_eq y cy' w lt] using h u v lt)
    rcases lt_or_gt_of_ne (fun e:i=j=>ne (congrArg r e)) with lt|gt
    · exact eq _ _ lt
    · have flip {i j : Fin n} (ne:i≠j) : decide (i < j)=!decide (j < i) := by
        rcases lt_or_gt_of_ne ne with h|h <;> simp [h,h.not_gt]
      change pairOK M (f i) (f j) (decide (r i < r j)) (decide (c i < c j))=true
      rw [flip (r.injective.ne gt.ne'),flip (c.injective.ne gt.ne'),pair_swap]
      exact eq j i gt

theorem painting_spec (M : Fin a → Fin b → Option Bool) (x y : Axis (Cell a b)) (cx : Coherent x) (cy' : Coherent y)
    (w : Fin n → Cell a b) :
    (∃ z,OK (painted M x y) w z n ∧ (painted M x y).finish (seen w z n)=true) ↔
    ∃ f,Grids M (perm x y w) f ∧ cost f < cost (colors x w) := by
  classical
  let r:=axisRank x w
  have fin (z : Fin n → Ann a b) : (painted M x y).finish (seen w z n)=true ↔ ∃ i,(z i).2=true := by
    change decide _=true ↔ _
    rw [decide_eq_true_eq];constructor
    · rintro ⟨v,h,hv⟩;obtain ⟨i,_,rfl⟩:=mem_image.mp h;exact ⟨i,hv⟩
    · rintro ⟨i,hi⟩;exact ⟨_,mem_image.mpr ⟨i,by simp,rfl⟩,hi⟩
  constructor
  · rintro ⟨z,⟨one,pair⟩,yes⟩;obtain ⟨k,hk⟩:=(fin z).mp yes
    have o (i) := one i i.isLt
    have t (i j) (lt:i < j) := pair i j lt j.isLt
    simp only [painted,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at o t
    refine ⟨(fun i=>(z i).1) ∘ r.symm,(gridded_time M x y cx cy' ..).mpr ⟨fun i=>(o i).1,fun i j h=>(t i j h).1.1.1⟩,?_⟩
    change ∃ i,(∀ j,j < i → code _=code _) ∧ code _ < code _
    refine ⟨r k,?_,by simpa [colors,r,hk] using (o k).2⟩
    intro j; obtain ⟨j,rfl⟩:=r.surjective j;intro lt
    have e : w j=(z j).1 := by
      rcases lt_trichotomy j k with u|e|v
      · have pp:=(t j k u).2
        rw [forward_eq x cx w u] at pp;simp_all [r]
      · subst j;exact (lt_irrefl _ lt).elim
      · have pp:=(t k j v).1.2
        rw [forward_eq x cx w v] at pp;simp_all [r,lt.not_gt]
    simpa [colors,r] using congrArg code e.symm
  · rintro ⟨f,h,⟨i,prior,small⟩⟩
    let z (j : Fin n) : Ann a b := (f (r j),decide (r j=i))
    have back : (fun j=>f (r j)) ∘ r.symm=f := by funext j;simp
    have vv:=(gridded_time M x y cx cy' w (fun j=>f (r j))).mp (back.symm ▸ h)
    have before (j : Fin n) (lt:r j < i) : w j=f (r j) := by
      apply code_inj;simpa [cost,colors,r] using (prior _ lt).symm
    refine ⟨z,⟨?_,?_⟩,(fin z).mpr ⟨r.symm i,by simp [z]⟩⟩
    · intro j _;simp only [painted,z,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
        decide_eq_true_eq];refine ⟨vv.1 j,?_⟩;by_cases e:r j=i
      · exact Or.inr (by simpa [cost,colors,←e,r] using small)
      · exact Or.inl e
    · intro j k jk _
      have ne:=r.injective.ne jk.ne
      have pair:=vv.2 j k jk
      simp only [painted,z,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
        decide_eq_true_eq,forward_eq x cx w jk,forward_eq y cy' w jk] at pair ⊢
      change ((_ ∧ (r j≠i ∨ r k≠i)) ∧ ((r j≠i ∨ r j < r k) ∨ _)) ∧ ((r k≠i ∨ ¬r j < r k) ∨ _)
      refine ⟨⟨⟨pair,by grind⟩,?_⟩,?_⟩
      · by_cases e:r j=i
        · by_cases l:r j < r k
          · exact Or.inl (Or.inr l)
          · exact Or.inr (before k (by omega))
        · exact Or.inl (Or.inl e)
      · by_cases e:r k=i
        · by_cases l:r j < r k
          · exact Or.inr (before j (by omega))
          · exact Or.inl (Or.inr l)
        · exact Or.inl (Or.inl e)
end ForestGrid
