import Core.EasyGridTransfer
namespace ForestRecognizer
open Finset EasyGrid
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
/-- An annotation records finitely many colors, with tests on each earlier/later pair. -/
structure Test (α β : Type) where
  letter : α → β → Bool
  pair : α × β → α × β → Bool
  finish : Finset (α × β) → Bool

abbrev Seen (α β : Type) := Finset (α × β)
abbrev State (α β : Type) := Finset (Seen α β)
variable [DecidableEq α]
def step (T : Test α β) (q : State α β) (c : α) : State α β :=
  q.biUnion fun s => (univ.filter fun h => T.letter c h && decide (∀ v∈s,T.pair v (c,h)=true)).image
    (fun h => insert (c,h) s)
def seen {n : ℕ} (w : Fin n → α) (f : Fin n → β) (t : ℕ) : Seen α β :=
  (univ.filter fun i => i.val<t).image fun i=>(w i,f i)
def OK (T : Test α β) {n : ℕ} (w : Fin n → α) (f : Fin n → β) (t : ℕ) :=
  (∀ i : Fin n,i.val<t → T.letter (w i) (f i)=true) ∧
  ∀ i j : Fin n,i<j → j.val<t → T.pair (w i,f i) (w j,f j)=true

omit [Fintype α] [Fintype β] in
theorem seen_succ {n : ℕ} (w : Fin n → α) (f : Fin n → β) (j : Fin n) :
    seen w f (j.val+1)=insert (w j,f j) (seen w f j.val) := by
  ext v;simp only [seen,mem_image,mem_filter,mem_univ,true_and,mem_insert]
  constructor
  · rintro ⟨i,hi,rfl⟩;by_cases e : i=j
    · simp [e]
    · exact Or.inr ⟨i,by have:=Fin.val_ne_of_ne e;omega,rfl⟩
  · rintro (rfl|⟨i,h,rfl⟩)
    · exact ⟨j,by omega,rfl⟩
    · exact ⟨i,by omega,rfl⟩

theorem mem_step (T : Test α β) (q : State α β) (c : α) (v : Seen α β) :
    v∈step T q c ↔ ∃ s∈q,∃ h,T.letter c h=true ∧ (∀ z∈s,T.pair z (c,h)=true) ∧ insert (c,h) s=v := by
  simp [step,and_assoc]

theorem reachable [Nonempty β] (T : Test α β) {n : ℕ} (w : Fin n → α) (t : ℕ) (le : t≤n) (z : Seen α β) :
    z∈readPrefix (step T) {∅} w t ↔ ∃ f : Fin n → β,OK T w f t ∧ seen w f t=z := by
  classical
  induction t generalizing z with
  | zero =>
    simp [readPrefix,seen,OK];exact eq_comm
  | succ t ih =>
    have lt : t<n := by omega
    let j : Fin n := ⟨t,lt⟩
    rw [readPrefix, dif_pos lt,mem_step]
    constructor
    · rintro ⟨s,hs,h,one,all,rfl⟩
      obtain ⟨f,⟨ol,op⟩,rfl⟩:=(ih (by omega) _).mp hs
      let g:=Function.update f j h
      have old (i : Fin n) (hi : i.val<t) : g i=f i := Function.update_of_ne (by intro e;subst i;exact (Nat.lt_irrefl _ hi)) ..
      have newv : g j=h := Function.update_self ..
      have eq : seen w g t=seen w f t := by
        apply image_congr;intro i hi;dsimp;rw [old i (mem_filter.mp hi).2]
      refine ⟨g,⟨?_,?_⟩,?_⟩
      · intro i hi;by_cases e : i=j
        · subst i;simpa [newv] using one
        · have hl : i.val<t := by have:=Fin.val_ne_of_ne e;dsimp [j] at this;omega
          rw [old i hl];exact ol i hl
      · intro i k ik hk
        have hi : i.val<t := by change i.val<k.val at ik;omega
        rw [old i hi]
        by_cases e : k=j
        · subst k;rw [newv];apply all;exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
        · have hl : k.val<t := by have:=Fin.val_ne_of_ne e;dsimp [j] at this;omega
          rw [old k hl];exact op i k ik hl
      · exact (seen_succ w g j).trans (by rw [newv];change insert _ (seen w g t)=_;rw [eq])
    · rintro ⟨f,⟨ol,op⟩,rfl⟩
      refine ⟨seen w f t,(ih (by omega) _).mpr ⟨f,⟨fun i hi=>ol i (by omega),fun i k ik hk=>op i k ik (by omega)⟩,rfl⟩,
        f j,ol j (by dsimp [j];omega),?_,(seen_succ w f j).symm⟩
      intro v hv;obtain ⟨i,hi,rfl⟩:=mem_image.mp hv
      exact op i j (mem_filter.mp hi).2 (by dsimp [j];omega)

def accepts (T : Test α β) (q : State α β) := ∃ s∈q,T.finish s=true
theorem accepts_iff [Nonempty β] (T : Test α β) {n : ℕ} (w : Fin n → α) :
    accepts T (readPrefix (step T) {∅} w n) ↔ ∃ f,OK T w f n ∧ T.finish (seen w f n)=true := by
  constructor
  · rintro ⟨s,hs,f⟩;obtain ⟨g,h,rfl⟩:=(reachable T w n le_rfl _).mp hs;exact ⟨g,h,f⟩
  · rintro ⟨g,h,f⟩;exact ⟨_,(reachable T w n le_rfl _).mpr ⟨g,h,rfl⟩,f⟩
end ForestRecognizer
