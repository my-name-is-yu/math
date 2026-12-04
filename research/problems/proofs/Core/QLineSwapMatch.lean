import Core.QLineSwapBoard

namespace QLineSwap

variable {n : ℕ}

/-- Matchings supported by a binary board. -/
abbrev Matching {α β : Type*} (A : α → β → Prop) :=
  {p : α ≃ β // ∀ r, A r (p r)}

abbrev Other (a : Fin n) := {r : Fin n // r ≠ a}

noncomputable def splitUsed (a : Fin n) : Fin 5 ⊕ Other a ≃ Line n := by
  let f : Fin 5 ⊕ Other a → Line n
    | .inl i => place a i
    | .inr r => .inl r.val
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (place_injective a h)
    · change place a i = Sum.inl j.val at h
      by_cases hi : i = 0
      · have h' : a = j.val := by simpa [hi] using h
        exact (j.property h'.symm).elim
      · simp [place, hi] at h
    · change Sum.inl i.val = place a j at h
      by_cases hj : j = 0
      · have h' : i.val = a := by simpa [hj] using h
        exact (i.property h').elim
      · simp [place, hj] at h
    · change Sum.inl i.val = Sum.inl j.val at h
      exact congrArg Sum.inr (Subtype.ext (Sum.inl.inj h))
  · rintro (r | r)
    · by_cases h : r = a
      · exact ⟨.inl 0, by simpa [f] using h.symm⟩
      · exact ⟨.inr ⟨r, h⟩, rfl⟩
    · exact ⟨.inl r.val, by simp [f]⟩

@[simp] theorem splitUsed_inl (a : Fin n) (i : Fin 5) :
    splitUsed a (.inl i) = place a i := rfl
@[simp] theorem splitUsed_inr (a : Fin n) (i : Other a) :
    splitUsed a (.inr i) = .inl i.val := rfl

private theorem restrict {α β : Type*} {a : α} {b : β}
    (p : α ≃ β) (h : p a = b) (i : α) : i ≠ a ↔ p i ≠ b := by
  simp [← h, p.injective.eq_iff]

noncomputable def liftUsed (a b : Fin n) (p : Equiv.Perm (Fin n)) (hp : p a = b)
    (q : Equiv.Perm (Fin 5)) : Equiv.Perm (Line n) :=
  (splitUsed a).symm.trans
    ((Equiv.sumCongr q (Equiv.subtypeEquiv p (restrict p hp))).trans (splitUsed b))

@[simp] theorem liftUsed_local (a b : Fin n) (p : Equiv.Perm (Fin n)) (hp : p a = b)
    (q : Equiv.Perm (Fin 5)) (r : Fin 5) :
    liftUsed a b p hp q (place a r) = place b (q r) := by
  rw [← splitUsed_inl]
  simp only [liftUsed, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

@[simp] theorem liftUsed_old (a b : Fin n) (p : Equiv.Perm (Fin n)) (hp : p a = b)
    (q : Equiv.Perm (Fin 5)) (r : Fin n) (hr : r ≠ a) :
    liftUsed a b p hp q (.inl r) = .inl (p r) := by
  rw [← splitUsed_inr a ⟨r, hr⟩]
  simp only [liftUsed, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

noncomputable def liftUnused (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin 5))
    (hq : q 0 = 0) : Equiv.Perm (Line n) :=
  Equiv.sumCongr p (Equiv.subtypeEquiv q (restrict q hq))

@[simp] theorem liftUnused_old (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin 5))
    (hq : q 0 = 0) (r : Fin n) : liftUnused p q hq (.inl r) = .inl (p r) := rfl

@[simp] theorem liftUnused_shadow (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin 5))
    (hq : q 0 = 0) (b : Fin n) (r : Shadow) :
    liftUnused p q hq (.inr r) = place b (q r) := by
  have h : q r ≠ 0 := (restrict q hq r).mp r.property
  simp [liftUnused, place, h]

private theorem split_equiv {α β δ : Type*} [Finite α] (p : α ⊕ β ≃ α ⊕ δ)
    (h : ∀ a, ∃ c, p (.inl a) = .inl c) :
    ∃ q : Equiv.Perm α, ∃ r : β ≃ δ, p = Equiv.sumCongr q r := by
  classical
  choose f hf using h
  have finj : Function.Injective f := by
    intro x y e
    exact Sum.inl.inj (p.injective ((hf x).trans (e ▸ (hf y).symm)))
  let q := Equiv.ofBijective f ⟨finj, Finite.surjective_of_injective finj⟩
  have hg (b : β) : ∃ d, p (.inr b) = .inr d := by
    cases e : p (.inr b) with
    | inr d => exact ⟨d, rfl⟩
    | inl a =>
      obtain ⟨x, hx⟩ := q.surjective a
      change f x = a at hx
      have bad := p.injective ((hf x).trans (hx ▸ e.symm))
      nomatch bad
  choose g hg using hg
  have hg_inj : Function.Injective g := by
    intro x y e
    exact Sum.inr.inj (p.injective ((hg x).trans (e ▸ (hg y).symm)))
  have hg_surj : Function.Surjective g := by
    intro y
    obtain ⟨x | x, hx⟩ := p.surjective (.inr y)
    · rw [hf] at hx
      contradiction
    · rw [hg] at hx
      exact ⟨x, Sum.inr.inj hx⟩
  refine ⟨q, Equiv.ofBijective g ⟨hg_inj, hg_surj⟩, ?_⟩
  ext (x | x)
  · exact hf x
  · exact hg x

private theorem split_to_local (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool)
    (p : Matching (expanded A a b m))
    (h : ∃ c : Shadow, p.val (.inl a) = .inr c) :
    ∀ i, ∃ j, p.val (place a i) = place b j := by
  intro i
  by_cases hi : i = 0
  · obtain ⟨j, hj⟩ := h
    exact ⟨j, by simpa [hi] using hj⟩
  · have hrow := p.property (.inr ⟨i, hi⟩)
    obtain ⟨j, hj, _⟩ := (expanded_shadow_row A a b m ⟨i, hi⟩ _).mp hrow
    exact ⟨j, by simpa [place, hi] using hj⟩

private noncomputable def glueOld (a b : Fin n) (r : Other a ≃ Other b) :
    Equiv.Perm (Fin n) :=
  (Equiv.sumCompl (· = a)).symm.trans
    ((Equiv.sumCongr
      (Equiv.ofUnique {i : Fin n // i = a} {i : Fin n // i = b}) r).trans
        (Equiv.sumCompl (· = b)))

@[simp] private theorem glueOld_root (a b : Fin n) (r : Other a ≃ Other b) :
    glueOld a b r a = b := by
  have e : (Equiv.sumCompl (· = a)).symm a = .inl ⟨a, rfl⟩ := by
    apply (Equiv.sumCompl (· = a)).injective
    simp
  simpa [glueOld, e] using (default : {i : Fin n // i = b}).property

@[simp] private theorem glueOld_other (a b : Fin n) (r : Other a ≃ Other b)
    (i : Other a) : glueOld a b r i = (r i).val := by
  have e : (Equiv.sumCompl (· = a)).symm (i : Fin n) = .inr i := by
    apply (Equiv.sumCompl (· = a)).injective
    simp
  simp [glueOld, e]

theorem matching_used_split (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool)
    (edge : A a b) (p : Matching (expanded A a b m))
    (h : ∃ c : Shadow, p.val (.inl a) = .inr c) :
    ∃ (old : Matching A) (hp : old.val a = b) (q : Equiv.Perm (Fin 5)),
      (∀ r, localBoard m r (q r)) ∧ p.val = liftUsed a b old.val hp q := by
  classical
  let w := (splitUsed a).trans (p.val.trans (splitUsed b).symm)
  obtain ⟨q, r, e⟩ := split_equiv w (by
    intro i
    obtain ⟨j, hj⟩ := split_to_local A a b m p h i
    exact ⟨j, (splitUsed b).injective (by simpa [w] using hj)⟩)
  have localEq (i : Fin 5) : p.val (place a i) = place b (q i) := by
    have he := congrArg (fun x : Fin 5 ⊕ Other b => splitUsed b x)
      (Equiv.congr_fun e (.inl i))
    simpa [w] using he
  have oldEq (i : Other a) : p.val (.inl i.val) = .inl (r i).val := by
    have he := congrArg (fun x : Fin 5 ⊕ Other b => splitUsed b x)
      (Equiv.congr_fun e (.inr i))
    simpa [w] using he
  let old := glueOld a b r
  have old_mem (i : Fin n) : A i (old i) := by
    by_cases hi : i = a
    · subst i
      simpa [old] using edge
    · have h := p.property (.inl i)
      rw [oldEq ⟨i, hi⟩] at h
      change A i (r ⟨i, hi⟩).val ∧ _ at h
      simpa [old, glueOld_other a b r ⟨i, hi⟩] using h.1
  refine ⟨⟨old, old_mem⟩, glueOld_root a b r, q, ?_, ?_⟩
  · intro i
    have h := p.property (place a i)
    rw [localEq] at h
    exact (expanded_local A a b m _ _).mp h
  · apply Equiv.ext
    intro x
    obtain ⟨i | i, rfl⟩ := (splitUsed a).surjective x
    · simpa using localEq i
    · simpa [old, liftUsed_old _ _ _ _ _ _ i.property] using oldEq i

theorem matching_unused_split (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool)
    (p : Matching (expanded A a b m))
    (h : ¬ ∃ c : Shadow, p.val (.inl a) = .inr c) :
    ∃ (old : Matching A) (_ : old.val a ≠ b) (q : Equiv.Perm (Fin 5)) (hq : q 0 = 0),
      localLegal m q ∧ p.val = liftUnused old.val q hq := by
  classical
  obtain ⟨old, fresh, e⟩ := split_equiv p.val (by
    intro i
    by_cases hi : i = a
    · subst i
      cases he : p.val (.inl a) with
      | inl c => exact ⟨c, rfl⟩
      | inr c => exact (h ⟨c, he⟩).elim
    · obtain ⟨j, hj, _⟩ := (expanded_external_row A a b m i hi _).mp (p.property _)
      exact ⟨j, hj⟩)
  have oldEq (i : Fin n) : p.val (.inl i) = .inl (old i) := Equiv.congr_fun e (.inl i)
  have old_mem (i : Fin n) : A i (old i) ∧ ¬ (i = a ∧ old i = b) := by
    have h := p.property (.inl i)
    rw [oldEq] at h
    exact h
  let q := (Equiv.sumCompl (fun i : Fin 5 => i = 0)).symm.trans
    ((Equiv.sumCongr (Equiv.refl _) fresh).trans (Equiv.sumCompl (fun i : Fin 5 => i = 0)))
  have qzero : q 0 = 0 := by
    have hz : (Equiv.sumCompl (fun i : Fin 5 => i = 0)).symm 0 = .inl ⟨0, rfl⟩ := by
      apply (Equiv.sumCompl _).injective; simp
    simp [q, hz]
  have qshadow (i : Shadow) : q i = (fresh i).val := by
    have hz : (Equiv.sumCompl (fun i : Fin 5 => i = 0)).symm (i : Fin 5) = .inr i := by
      apply (Equiv.sumCompl _).injective; simp
    simp [q, hz]
  refine ⟨⟨old, fun r => (old_mem r).1⟩, fun h => (old_mem a).2 ⟨rfl, h⟩,
    q, qzero, ⟨fun _ _ e => q.injective e, ?_⟩, ?_⟩
  · intro i
    by_cases hi : i = 0
    · exact Or.inr ⟨hi, hi ▸ qzero⟩
    · left
      have hrow := p.property (.inr ⟨i, hi⟩)
      rw [e] at hrow
      have hq := qshadow ⟨i, hi⟩
      rw [hq]
      exact hrow
  · apply Equiv.ext
    rintro (i | i)
    · exact oldEq i
    · rw [liftUnused_shadow _ _ _ b, qshadow, place_shadow]
      exact Equiv.congr_fun e (.inr i)


theorem lift_used_supported (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool)
    (p : Matching A) (hp : p.val a = b)
    (q : Equiv.Perm (Fin 5)) (hq : ∀ r, localBoard m r (q r)) :
    ∀ x, expanded A a b m x (liftUsed a b p.val hp q x) := by
  intro x
  obtain ⟨i | i, rfl⟩ := (splitUsed a).surjective x
  · simpa using hq i
  · simp [liftUsed_old _ _ _ _ _ _ i.property, expanded, i.property, p.property]

theorem lift_unused_supported (A : Fin n → Fin n → Prop) (a b : Fin n) (m : Bool)
    (p : Matching A) (hp : p.val a ≠ b)
    (q : Equiv.Perm (Fin 5)) (hq : q 0 = 0) (hl : localLegal m q) :
    ∀ x, expanded A a b m x (liftUnused p.val q hq x) := by
  rintro (i | i)
  · have he : ¬ (i = a ∧ p.val i = b) := by rintro ⟨rfl, he⟩; exact hp he
    simp [expanded, p.property, he]
  · have e := hl.2 i.val
    rw [liftUnused_shadow _ _ _ b, ← place_shadow a i, expanded_local]
    exact e.resolve_right (fun h => i.property h.1)


end QLineSwap
