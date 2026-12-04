import ClassesBars40
namespace PermanentMod.Event40.Pad
open Equiv Finset
noncomputable section
open scoped Classical
variable {n k : ℕ}

def lift (p : Perm (Fin n)) (k : ℕ) : Perm (Fin (n+k)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr (p.trans Fin.revPerm) Fin.revPerm)

abbrev left (i : Fin n) : Fin (n+k) := finSumFinEquiv (.inl i)
abbrev right (j : Fin k) : Fin (n+k) := finSumFinEquiv (.inr j)

theorem at_left (p : Perm (Fin n)) (i : Fin n) :
    lift p k (left i)=left (p i).rev := by simp [lift,left,Fin.revPerm]
theorem at_right (p : Perm (Fin n)) (j : Fin k) :
    lift p k (right j)=right j.rev := by simp [lift,right,Fin.revPerm]

def rise (p : Perm (Fin n)) (i j : Fin n) := i<j ∧ p i<p j
def avoids1234 (p : Perm (Fin n)) := ¬∃ i j l h, rise p i j ∧ rise p j l ∧ rise p l h

private theorem ll (p : Perm (Fin n)) (i j : Fin n) :
    rise (lift p k) (left i) (left j) ↔ i<j ∧ p j < p i := by
  simp only [rise,at_left]; change (i<j ∧ (p i).rev<(p j).rev) ↔ _
  simp

private theorem lr (p : Perm (Fin n)) (i : Fin n) (j : Fin k) :
    rise (lift p k) (left i) (right j) := by
  simp only [rise,at_left,at_right]
  change i.val<n+j.val ∧ (p i).rev.val<n+j.rev.val
  have := i.isLt; have := (p i).rev.isLt; omega

private theorem rr (p : Perm (Fin n)) (i j : Fin k) :
    ¬rise (lift p k) (right i) (right j) := by
  simp only [rise,at_right]
  change ¬(n+i.val<n+j.val ∧ n+i.rev.val<n+j.rev.val)
  simp [Fin.val_rev]; have := i.isLt; have := j.isLt; omega

private theorem rl (p : Perm (Fin n)) (i : Fin k) (j : Fin n) :
    ¬rise (lift p k) (right i) (left j) := by
  rintro ⟨h,_⟩; change n+i.val<j.val at h; have := j.isLt; omega

theorem avoid_lift (p : Perm (Fin n)) (pos : 0<k) :
    avoids1234 (lift p k) ↔ Order38.free321 p := by
  constructor
  · rintro ok ⟨i,j,l,h1,h2,h3,h4⟩
    exact ok ⟨_,_,_,_,(ll ..).mpr ⟨h1,h4⟩,(ll ..).mpr ⟨h2,h3⟩,lr _ _ (⟨0,pos⟩ : Fin k)⟩
  · rintro ok ⟨i,j,l,h,ij,jl,lh⟩
    obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨b,rfl⟩ := finSumFinEquiv.surjective j
    obtain ⟨c,rfl⟩ := finSumFinEquiv.surjective l
    obtain ⟨d,rfl⟩ := finSumFinEquiv.surjective h
    rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;> rcases d with d|d
    all_goals first
      | exact rr _ _ _ ij
      | exact rl _ _ _ ij
      | exact rr _ _ _ jl
      | exact rl _ _ _ jl
      | exact rr _ _ _ lh
      | exact rl _ _ _ lh
      | exact ok ⟨a,b,c,((ll ..).mp ij).1,((ll ..).mp jl).1,((ll ..).mp jl).2,((ll ..).mp ij).2⟩

def tail (n : ℕ) := if (Fin.revPerm (n:=n)).sign=1 then 1 else 2
theorem tail_pos (n : ℕ) : 0<tail n := by unfold tail; split <;> decide
theorem sign_lift (p : Perm (Fin n)) :
    (lift p (tail n)).sign=p.sign := by
  have one : (Fin.revPerm (n:=1))=1 := Subsingleton.elim _ _
  have two : (Fin.revPerm (n:=2))=Equiv.swap 0 1 := by ext i; fin_cases i <;> decide
  unfold lift
  rw [Perm.sign_permCongr,Perm.sign_sumCongr,Perm.sign_trans]
  rcases Int.units_eq_one_or (Fin.revPerm (n:=n)).sign with h|h
  · have eq : tail n=1 := by simp [tail,h]
    rw [eq,one,h]; simp
  · have eq : tail n=2 := by simp [tail,h]
    rw [eq,two,h,Perm.sign_swap (by decide : (0:Fin 2)≠1)]; simp

def union (p q : Perm (Fin n)) (r : Perm (Fin n)) := ∀ i, r i=p i ∨ r i=q i

theorem union_lift (p q : Perm (Fin n)) (r : Perm (Fin (n+k))) :
    union (lift p k) (lift q k) r ↔ ∃ u : Perm (Fin n), union p q u ∧ lift u k=r := by
  constructor
  · intro ok
    let g := finSumFinEquiv.symm.permCongr r
    have rhs : ∀ j : Fin k, g (.inr j)=.inr j.rev := by
      intro j
      have h := ok (right j)
      simp only [at_right,or_self] at h
      exact finSumFinEquiv.injective (by simpa [g,right] using h)
    have lhs (i : Fin n) : ∃ j : Fin n, g (.inl i)=.inl j := by
      cases h : g (.inl i) with
      | inl j => exact ⟨j,rfl⟩
      | inr j =>
        have z := rhs j.rev
        rw [Fin.rev_rev] at z
        have no := g.injective (h.trans z.symm); contradiction
    choose f hf using lhs
    have bij : Function.Bijective f := by
      constructor
      · intro i j eq; exact Sum.inl.inj (g.injective (by rw [hf,hf,eq]))
      · intro i
        obtain ⟨j,h⟩ := g.surjective (.inl i)
        rcases j with j|j
        · exact ⟨j,Sum.inl.inj ((hf j).symm.trans h)⟩
        · rw [rhs] at h; contradiction
    let u := (Equiv.ofBijective f bij).trans Fin.revPerm
    have at_i (i : Fin n) : r (left i)=left (f i) := by
      simpa [g,left] using congrArg finSumFinEquiv (hf i)
    refine ⟨u,?_,Equiv.ext fun i => ?_⟩
    · intro i; have h := ok (left i)
      rw [at_i,at_left,at_left] at h
      rcases h with h|h
      all_goals
        have z := Sum.inl.inj (finSumFinEquiv.injective h)
        change (f i).rev=p i ∨ (f i).rev=q i
        rw [z,Fin.rev_rev]; simp
    · obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
      cases a with
      | inl i =>
        change lift u k (left i)=r (left i)
        rw [at_i,at_left]; change left (f i).rev.rev=left (f i); rw [Fin.rev_rev]
      | inr j =>
        have h := ok (right j); simp only [at_right,or_self] at h
        exact (at_right u j).trans h.symm
  · rintro ⟨u,s,rfl⟩ i
    obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
    cases a with
    | inl i =>
      change lift u k (left i)=_ ∨ lift u k (left i)=_
      change lift u k (left i)=lift p k (left i) ∨ lift u k (left i)=lift q k (left i)
      rcases s i with h|h <;> simp only [at_left,h,true_or,or_true]
    | inr j => exact Or.inl ((at_right u j).trans (at_right p j).symm)

end
end PermanentMod.Event40.Pad
