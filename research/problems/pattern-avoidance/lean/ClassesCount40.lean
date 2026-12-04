import ClassesMatrix40
namespace PermanentMod.Event40.Schedule
open Equiv Finset
noncomputable section
open scoped Classical
variable {v m : ℕ} (s : Schedule v m)

def rr := (Equiv.sumCongr (s.numbering true) (Equiv.refl (Fin 2))).trans finSumFinEquiv
def cc := (Equiv.sumCongr (s.numbering false) s.correction).trans finSumFinEquiv

theorem on_left (x : Fin v → Bool) (i : s.Slot) :
    s.ordered x (s.rr (.inl i)) = s.cc (.inl (s.flip x i)) := by
  simp [ordered,padPerm,rr,cc,body,baseline]
theorem on_right (x : Fin v → Bool) (i : Fin 2) :
    s.ordered x (s.rr (.inr i)) = s.cc (.inr i) := by
  simp [ordered,padPerm,rr,cc]

abbrev N := s.size+2
def respects (p : Perm (Fin s.N)) := ∀ i, p i=s.ordered zeroBit i ∨ p i=s.ordered (fun _=>true) i

private theorem flip_zero (i : s.Slot) : s.flip zeroBit i=i := by
  rcases i with ⟨a,i⟩|g <;> simp [flip,shift,move,zeroBit]

theorem ordered_respects (x : Fin v → Bool) : s.respects (s.ordered x) := by
  intro i
  obtain ⟨a,rfl⟩ := s.rr.surjective i
  cases a with
  | inr j => simp [s.on_right]
  | inl j =>
    simp only [s.on_left,s.flip_zero]
    rcases s.support_flip x j with h|h
    · exact Or.inl (by rw [h])
    · exact Or.inr (congrArg (fun i => s.cc (.inl i)) h)

theorem ordered_injective : Function.Injective s.ordered := by
  intro x y h; apply s.distinct_flip
  ext i
  have e := Equiv.congr_fun h (s.rr (.inl i))
  simp only [s.on_left,Equiv.apply_eq_iff_eq,Sum.inl.injEq] at e
  exact e

theorem respects_iff (p : Perm (Fin s.N)) :
    s.respects p ↔ ∃ x : Fin v → Bool,s.ordered x=p := by
  refine ⟨?_,fun ⟨x,h⟩ => h ▸ s.ordered_respects x⟩
  intro ok
  let g := (s.rr.trans p).trans s.cc.symm
  have right : ∀ j : Fin 2, g (.inr j)=.inr j := by
    intro j
    have e := ok (s.rr (.inr j))
    simp only [s.on_right,or_self] at e
    simp [g,e]
  have left : ∀ i : s.Slot, ∃ j : s.Slot,g (.inl i)=.inl j := by
    intro i; cases h : g (.inl i) with
    | inl j => exact ⟨j,rfl⟩
    | inr j => have no := g.injective (h.trans (right j).symm); contradiction
  choose f hf using left
  have bij : Function.Bijective f := by
    constructor
    · intro i j eq
      exact Sum.inl.inj (g.injective (by rw [hf,hf,eq]))
    · intro i
      obtain ⟨j,h⟩ := g.surjective (.inl i)
      rcases j with j|j
      · exact ⟨j,Sum.inl.inj ((hf j).symm.trans h)⟩
      · rw [right] at h; contradiction
  let q := Equiv.ofBijective f bij
  have supp : s.supported q := by
    intro i
    have h := ok (s.rr (.inl i))
    simp only [s.on_left,s.flip_zero] at h
    have eq : p (s.rr (.inl i))=s.cc (.inl (f i)) := by
      simpa [g] using congrArg s.cc (hf i)
    rw [eq] at h
    simpa only [Equiv.apply_eq_iff_eq,Sum.inl.injEq] using h
  obtain ⟨x,ex⟩ := s.support_decode q supp
  refine ⟨x,Equiv.ext fun i => ?_⟩
  obtain ⟨j,rfl⟩ := s.rr.surjective i
  cases j with
  | inl j => simpa [s.on_left,ex,q,g] using (congrArg s.cc (hf j)).symm
  | inr j => simpa [s.on_right,g] using (congrArg s.cc (right j)).symm

def matrix : Matrix (Fin s.N) (Fin s.N) ℤ := fun i j =>
  if j=s.ordered zeroBit i ∨ j=s.ordered (fun _=>true) i then 1 else 0

def nonnegativeBinary := ∀ i j, s.matrix i j=0 ∨ s.matrix i j=1
def rowBound := ∀ i, (univ.filter fun j => s.matrix i j≠0).card ≤ 2
def colBound := ∀ j, (univ.filter fun i => s.matrix i j≠0).card ≤ 2

theorem sparse : s.nonnegativeBinary ∧ s.rowBound ∧ s.colBound := by
  classical
  refine ⟨fun i j => ?_,fun i => ?_,fun j => ?_⟩
  · unfold matrix; split <;> simp
  · have sub : (univ.filter fun j => s.matrix i j≠0) ⊆
        {s.ordered zeroBit i,s.ordered (fun _=>true) i} := by
      intro j h
      by_cases e : j=s.ordered zeroBit i; · simp [e]
      have e2 := (mem_filter.mp h).2
      simp [matrix,e] at e2; simp [e2]
    exact (card_le_card sub).trans (card_le_two)
  · let p := s.ordered zeroBit
    let q := s.ordered (fun _=>true)
    have sub : (univ.filter fun i => s.matrix i j≠0) ⊆ {p.symm j,q.symm j} := by
      intro i h
      have hj : j=p i ∨ j=q i := by
        by_cases eq : j=p i; · exact Or.inl eq
        have hh := (mem_filter.mp h).2
        change (if j=p i ∨ j=q i then (1:ℤ) else 0) ≠ 0 at hh
        exact Or.inr (by simpa [eq] using hh)
      rcases hj with h|h
      · simp [h]
      · simp [h]
    exact (card_le_card sub).trans (card_le_two)

private theorem matrix_prod (p : Perm (Fin s.N)) :
    (∏ i,s.matrix i (p i))=if s.respects p then 1 else 0 := by
  classical
  split_ifs with h
  · exact prod_eq_one (fun i _ => if_pos (h i))
  · change ¬∀ i, _ at h
    push_neg at h
    obtain ⟨i,ha,hb⟩ := h
    exact prod_eq_zero (mem_univ i) (if_neg (not_or.mpr ⟨ha,hb⟩))

def per321 (A : Matrix (Fin s.N) (Fin s.N) ℤ) :=
  ∑ p : Perm (Fin s.N), if Order38.free321 p then ∏ i,A i (p i) else 0

def count := Fintype.card {x : Fin v → Bool // s.independent x}

private theorem count_sum :
    (∑ p : Perm (Fin s.N),if Order38.free321 p then ∏ i,s.matrix i (p i) else 0)=(s.count : ℤ) := by
  classical
  let f (x : {x : Fin v → Bool // s.independent x}) := s.ordered x.val
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (s.ordered_injective e)
  symm
  change (Fintype.card {x : Fin v → Bool // s.independent x} : ℤ)=_
  have hc : (∑ _x : {x : Fin v → Bool // s.independent x}, (1:ℤ))=
      (Fintype.card {x : Fin v → Bool // s.independent x} : ℤ) := by simp
  rw [←hc]
  apply Fintype.sum_of_injective f inj
  · intro p hp
    by_cases ok : Order38.free321 p
    · have no : ¬s.respects p := by
        rintro su; obtain ⟨x,rfl⟩ := (s.respects_iff _).mp su
        exact hp ⟨⟨x,(s.free_iff x).mp ok⟩,rfl⟩
      simp [ok,s.matrix_prod,no]
    · simp [ok]
  · intro x
    have free := (s.free_iff x.val).mpr x.property
    simp [f,free,s.matrix_prod,s.ordered_respects]

theorem reduction321 :
    s.nonnegativeBinary ∧ s.rowBound ∧ s.colBound ∧
    s.per321 s.matrix=(s.count : ℤ) ∧ Order38.av321 s.matrix=(s.count : ℤ) := by
  classical
  refine ⟨s.sparse.1,s.sparse.2.1,s.sparse.2.2,s.count_sum,?_⟩
  rw [←s.count_sum]
  unfold Order38.av321 Order38.restricted
  apply sum_congr rfl
  intro p _
  change (if Order38.free321 p then _ else _) = _
  by_cases ok : Order38.free321 p
  · by_cases su : s.respects p
    · obtain ⟨x,rfl⟩ := (s.respects_iff _).mp su
      simp [ok,s.positive]
    · simp [ok,s.matrix_prod,su]
  · simp [ok]

#print axioms reduction321
end
end PermanentMod.Event40.Schedule
