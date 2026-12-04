import Core.GridCycleCap

namespace GridCycleWalls
open Finset Equiv AvoidanceClasses PatternLayers
noncomputable section
open Classical

/-- A strict gap separates two entire triples along an axis. -/
def Gap {n : ℕ} (f g : Fin 3 → Fin n) := (∀ i j,f i<g j) ∨ (∀ i j,g i<f j)
def tripleRows {n : ℕ} (z : Triple n) : Fin 3 → Fin n := ![z.a,z.b,z.c]

private theorem triple_strict {n : ℕ} (z : Triple n) : StrictMono (tripleRows z) := by
  intro i j lt; fin_cases i <;> fin_cases j <;> simp_all [tripleRows,z.ab,z.bc,z.ab.trans z.bc]

private theorem at_cut {n : ℕ} (p : PermN n) (z : Triple n) (t : Bool × ℕ)
    (cut : cutBy p z t) :
    ∃ i j : Fin 3, (if t.1 then p (tripleRows z i) else tripleRows z i).val<t.2 ∧
      t.2≤(if t.1 then p (tripleRows z j) else tripleRows z j).val := by
  obtain ⟨col,u⟩ := t; cases col with
  | false => exact ⟨0,2,cut⟩
  | true =>
    change min _ (min _ _) < u ∧ u ≤ max _ (max _ _) at cut
    simp only [min_lt_iff,le_max_iff] at cut
    rcases cut with ⟨a|a|a,b|b|b⟩
    all_goals first | exact ⟨0,0,a,b⟩ | exact ⟨0,1,a,b⟩ | exact ⟨0,2,a,b⟩ |
      exact ⟨1,0,a,b⟩ | exact ⟨1,1,a,b⟩ | exact ⟨1,2,a,b⟩ |
      exact ⟨2,0,a,b⟩ | exact ⟨2,1,a,b⟩ | exact ⟨2,2,a,b⟩

private theorem gap_separates {n k : ℕ} (p : PermN n) (z : Fin k → Triple n)
    (rowGap : ∀ i j,i≠j → Gap (tripleRows (z i)) (tripleRows (z j)))
    (colGap : ∀ i j,i≠j → Gap (p ∘ tripleRows (z i)) (p ∘ tripleRows (z j))) :
    ∀ i j t,cutBy p (z i) t → cutBy p (z j) t → i=j := by
  intro i j ⟨col,u⟩ ci cj; by_contra ne
  obtain ⟨a,b,lo,hi⟩ := at_cut _ _ _ ci
  obtain ⟨a',b',lo',hi'⟩ := at_cut _ _ _ cj
  cases col with
  | false =>
    rcases rowGap i j ne with h|h
    · exact (not_lt_of_ge (hi.trans' lo'.le)) (h b a')
    · exact (not_lt_of_ge (hi'.trans' lo.le)) (h b' a)
  | true =>
    rcases colGap i j ne with h|h
    · exact (not_lt_of_ge (hi.trans' lo'.le)) (h b a')
    · exact (not_lt_of_ge (hi'.trans' lo.le)) (h b' a)

/-- The finite cap excludes each bad placement with pairwise disjoint mixed
triples on both axes. The forbidden occurrence is obtained by standardizing
exactly their 3k endpoints, without any assumption on the rest of the board. -/
theorem outside_upper {n k : ℕ} (p : PermN n) (z : Fin k → Triple n)
    (bad : ∀ i,Mixed p (z i))
    (rowGap : ∀ i j,i≠j → Gap (tripleRows (z i)) (tripleRows (z j)))
    (colGap : ∀ i j,i≠j → Gap (p ∘ tripleRows (z i)) (p ∘ tripleRows (z j))) :
    p∉upper k n := by
  let f (x : Fin k × Fin 3) := tripleRows (z x.1) x.2
  have inj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    by_cases same : i=j
    · subst j; exact Prod.ext rfl ((triple_strict _).injective eq)
    · rcases rowGap i j same with h|h
      · exact False.elim ((h a b).ne eq)
      · exact False.elim ((h b a).ne eq.symm)
  let S : Rows n (3*k) := ⟨univ.image f,by rw [card_image_of_injective _ inj]; simp [Nat.mul_comm]⟩
  let e := S.val.orderIsoOfFin S.property
  let x (i : Fin k) (a : Fin 3) := e.symm ⟨f (i,a),mem_image.mpr ⟨(i,a),mem_univ _,rfl⟩⟩
  have rx (i a) : row S (x i a)=tripleRows (z i) a :=
    congrArg Subtype.val (e.apply_symm_apply _)
  have xlt (i j a b) : x i a<x j b ↔ tripleRows (z i) a<tripleRows (z j) b := by
    rw [←rx,←rx]; exact (row S).lt_iff_lt.symm
  have ylt (i j a b) : std p S (x i a)<std p S (x j b) ↔
      p (tripleRows (z i) a)<p (tripleRows (z j) b) := by rw [std_lt,rx,rx]
  let w (i : Fin k) : Triple (3*k) :=
    ⟨x i 0,x i 1,x i 2,(xlt ..).mpr (z i).ab,(xlt ..).mpr (z i).bc⟩
  have wx (i a) : tripleRows (w i) a=x i a := by fin_cases a <;> rfl
  have mixed (i) : Mixed (std p S) (w i) := by
    change (¬(std p S (x i 0)<std p S (x i 1) ∧ std p S (x i 1)<std p S (x i 2))) ∧
      ¬(std p S (x i 2)<std p S (x i 1) ∧ std p S (x i 1)<std p S (x i 0))
    simp only [ylt]; exact bad i
  have gr (i j) (ne : i≠j) : Gap (tripleRows (w i)) (tripleRows (w j)) := by
    simpa only [Gap,wx,xlt] using rowGap i j ne
  have gc (i j) (ne : i≠j) : Gap (std p S ∘ tripleRows (w i)) (std p S ∘ tripleRows (w j)) := by
    simpa only [Gap,Function.comp_apply,wx,ylt] using colGap i j ne
  have mem : std p S∈forbidden k := mem_filter.mpr ⟨mem_univ _,w,mixed,gap_separates _ _ gr gc⟩
  intro h
  have zero := (mem_filter.mp h).2 _ mem
  have pos : 0<occ (std p S) p := card_pos.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  omega

end
end GridCycleWalls
