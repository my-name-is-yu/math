import Core.ClassCellAudit

namespace MonotoneSquare
open AvoidanceClasses ClassCellAudit Finset
open Classical
noncomputable section

/-- A cut numbered r lies between zero-based positions r-1 and r. -/
def Hits (a b r : ℕ) : Prop := a < r ∧ r ≤ b

def Fits {n : ℕ} (p : Fin n → ℕ) (r c : ℕ) : Prop :=
  ∀ i j, i < j → p j < p i → Hits i.val j.val r ∨ Hits (p j) (p i) c

def Square {n : ℕ} (p : Fin n → ℕ) := ∃ r ≤ n, ∃ c ≤ n, Fits p r c

def family : Family := fun _ => univ.filter (fun p => Square (fun i => (p i).val))

theorem cells_iff {n : ℕ} (p : Fin n → ℕ) (r c : ℕ) :
    Fits p r c ↔ ∀ i j, i < j → (i.val < r ↔ j.val < r) →
      (p i < c ↔ p j < c) → p i ≤ p j := by
  constructor
  · intro h i j ij hr hc
    by_contra! lt
    rcases h i j ij lt with a | a <;> unfold Hits at a <;> omega
  · intro h i j ij d
    by_contra! no
    have lt : i.val < j.val := ij
    unfold Hits at no
    have eq := h i j ij (by omega) (by omega)
    omega

theorem fiber_interval {n r a b c : ℕ} {p : Fin n → ℕ}
    (h₁ : Fits p r a) (h₂ : Fits p r c) (ab : a ≤ b) (bc : b ≤ c) : Fits p r b := by
  intro i j ij inv
  rcases h₁ i j ij inv with hr | ha
  · exact Or.inl hr
  rcases h₂ i j ij inv with hr | hc
  · exact Or.inl hr
  exact Or.inr ⟨lt_of_lt_of_le ha.1 ab, le_trans bc hc.2⟩

private theorem exclude_four {n : ℕ} {p : Fin n → ℕ} {r c : ℕ}
    (h : Fits p r c) (a b d e : Fin n) (hab : a < b) (hbd : b < d) (hde : d < e)
    (vab : p b < p a) (vbd : p d < p b) (vde : p e < p d) : False := by
  have t := h a b hab vab
  have u := h b d hbd vbd
  have v := h d e hde vde
  change a.val < b.val at hab
  change b.val < d.val at hbd
  change d.val < e.val at hde
  unfold Hits at t u v
  omega

private theorem exclude_three_pairs {n : ℕ} {p : Fin n → ℕ} {r c : ℕ}
    (h : Fits p r c) (a b d e f g : Fin n)
    (ab : a < b) (bd : b < d) (de : d < e) (ef : e < f) (fg : f < g)
    (ba : p b < p a) (ed : p e < p d) (gf : p g < p f)
    (ae : p a < p e) (dg : p d < p g) : False := by
  have t := h a b ab ba
  have u := h d e de ed
  have v := h f g fg gf
  change b.val < d.val at bd
  change e.val < f.val at ef
  change d.val < e.val at de
  unfold Hits at t u v
  omega

def pat4 : Fin 4 → ℕ := ![3,2,1,0]
def pat6 : Fin 6 → ℕ := ![1,0,3,2,5,4]

theorem avoids_two {n : ℕ} {p : Fin n → ℕ} (mem : Square p) :
    ¬Occurs pat4 p ∧ ¬Occurs pat6 p := by
  obtain ⟨r,_,c,_,h⟩ := mem
  constructor
  · rintro ⟨f,inc,ord⟩
    apply exclude_four h (f 0) (f 1) (f 2) (f 3) <;>
      first | exact inc (by decide) | exact (ord _ _).mp (by decide)
  · rintro ⟨f,inc,ord⟩
    apply exclude_three_pairs h (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) <;>
      first | exact inc (by decide) | exact (ord _ _).mp (by decide)
end
end MonotoneSquare

namespace MonotoneSquare
open Equiv Finset AvoidanceClasses
noncomputable section
open Classical

def embed (cut x : ℕ) := if x < cut then x+2 else x+6

def slot (n cut : ℕ) : Fin 8 → ℕ :=
  ![0,1,cut+2,cut+3,cut+4,cut+5,n+6,n+7]

def mark : Equiv.Perm (Fin 8) :=
  Equiv.swap 0 4 * Equiv.swap 3 7

def layout {n : ℕ} (r : ℕ) (hr : r ≤ n) : Fin n ⊕ Fin 8 → Fin (n+8)
  | .inl i => ⟨embed r i.val, by have := i.isLt; unfold embed; split <;> omega⟩
  | .inr j => ⟨slot n r j, by fin_cases j <;> simp [slot] <;> omega⟩

theorem layout_injective {n r : ℕ} (hr : r ≤ n) : Function.Injective (layout r hr) := by
  rintro (i|i) (j|j) eq
  all_goals have v := congrArg Fin.val eq
  · change embed r i.val = embed r j.val at v
    have : i.val=j.val := by unfold embed at v; split at v <;> split at v <;> omega
    simp [Fin.ext this]
  · have hi := i.isLt
    change embed r i.val = slot n r j at v
    fin_cases j <;> simp [slot] at v <;> unfold embed at v <;> split at v <;> omega
  · have hj := j.isLt
    change slot n r i = embed r j.val at v
    fin_cases i <;> simp [slot] at v <;> unfold embed at v <;> split at v <;> omega
  · change slot n r i = slot n r j at v
    fin_cases i <;> fin_cases j <;> simp_all [slot] <;> omega

def place {n r : ℕ} (hr : r ≤ n) : (Fin n ⊕ Fin 8) ≃ Fin (n+8) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨layout_injective hr,by simp⟩)

def padded {n r c : ℕ} (hr : r ≤ n) (hc : c ≤ n) (p : PermN n) : PermN (n+8) :=
  (place hr).symm |>.trans ((Equiv.sumCongr p mark).trans (place hc))

theorem padded_on {n r c : ℕ} (hr : r ≤ n) (hc : c ≤ n) (p : PermN n)
    (a : Fin n ⊕ Fin 8) :
    padded hr hc p (place hr a) = place hc ((Equiv.sumCongr p mark) a) := by simp [padded]

private def MarkFits (n r c R C : ℕ) :=
  ∀ i j : Fin 8, slot n r i < slot n r j →
    slot n c (mark j) < slot n c (mark i) →
    Hits (slot n r i) (slot n r j) R ∨ Hits (slot n c (mark j)) (slot n c (mark i)) C

private theorem force {n r c R C : ℕ} (hr : r≤n) (hc : c≤n)
    (h : MarkFits n r c R C) : R=r+4 ∧ C=c+4 := by
  have a := h 0 1 (by change 0 < 1; omega) (by change 1 < c+4; omega)
  have b := h 1 4 (by change 1 < r+4; omega) (by change 0 < 1; decide)
  have d := h 3 5 (by change r+3 < r+5; omega) (by change c+5 < n+7; omega)
  have e := h 5 7 (by change r+5 < n+7; omega) (by change c+3 < c+5; omega)
  change Hits 0 1 R ∨ Hits 1 (c+4) C at a
  change Hits 1 (r+4) R ∨ Hits 0 1 C at b
  change Hits (r+3) (r+5) R ∨ Hits (c+5) (n+7) C at d
  change Hits (r+5) (n+7) R ∨ Hits (c+3) (c+5) C at e
  unfold Hits at a b d e
  omega

theorem pinned {n r c R C : ℕ} (hr : r≤n) (hc : c≤n) (p : PermN n)
    (h : Fits (fun i => (padded hr hc p i).val) R C) : R=r+4 ∧ C=c+4 := by
  apply force hr hc
  intro i j ij lt
  have u := h (place hr (.inr i)) (place hr (.inr j))
  simp only [padded_on] at u
  exact u ij lt

end
end MonotoneSquare

namespace MonotoneSquare
open AvoidanceClasses
noncomputable section
open Classical

private theorem embed_mono (r : ℕ) : StrictMono (embed r) := by
  intro a b ab; unfold embed; split <;> split <;> omega

private theorem embed_hit (r a b : ℕ) :
    Hits (embed r a) (embed r b) (r+4) ↔ Hits a b r := by
  unfold Hits embed; split <;> split <;> omega

theorem padded_fits {n r c : ℕ} (hr : r≤n) (hc : c≤n) (p : PermN n) :
    Fits (fun i => (padded hr hc p i).val) (r+4) (c+4) ↔ Fits (fun i => (p i).val) r c := by
  constructor
  · intro h i j ij inv
    have u := h (place hr (.inl i)) (place hr (.inl j))
    simp only [padded_on] at u
    have res := u (embed_mono r ij) (embed_mono c inv)
    change Hits (embed r i.val) (embed r j.val) _ ∨ Hits (embed c (p j).val) (embed c (p i).val) _ at res
    simpa only [embed_hit] using res
  · intro h i j
    obtain ⟨a,rfl⟩ := (place hr).surjective i
    obtain ⟨b,rfl⟩ := (place hr).surjective j
    simp only [padded_on]
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        change embed r i.val < embed r j.val → embed c (p j).val < embed c (p i).val →
          Hits (embed r i.val) (embed r j.val) _ ∨ Hits (embed c (p j).val) (embed c (p i).val) _
        simpa only [(embed_mono _).lt_iff_lt, embed_hit, Fin.lt_def] using h i j
      | inr j =>
        have hi := i.isLt; have vi := (p i).isLt
        change embed r i.val < slot n r j → slot n c (mark j) < embed c (p i).val →
          Hits (embed r i.val) (slot n r j) _ ∨ Hits (slot n c (mark j)) (embed c (p i).val) _
        fin_cases j <;> dsimp [mark, Equiv.swap_apply_def, slot, Hits, embed] <;>
          split_ifs <;> omega
    | inr i =>
      cases b with
      | inl j =>
        have hj := j.isLt; have vj := (p j).isLt
        change slot n r i < embed r j.val → embed c (p j).val < slot n c (mark i) →
          Hits (slot n r i) (embed r j.val) _ ∨ Hits (embed c (p j).val) (slot n c (mark i)) _
        fin_cases i <;> dsimp [mark, Equiv.swap_apply_def, slot, Hits, embed] <;>
          split_ifs <;> omega
      | inr j =>
        change slot n r i < slot n r j → slot n c (mark j) < slot n c (mark i) →
          Hits (slot n r i) (slot n r j) _ ∨ Hits (slot n c (mark j)) (slot n c (mark i)) _
        fin_cases i <;> fin_cases j <;> dsimp [mark, Equiv.swap_apply_def, slot, Hits] <;> omega

theorem pinned_square_iff {n r c : ℕ} (hr : r≤n) (hc : c≤n) (p : PermN n) :
    Square (fun i => (padded hr hc p i).val) ↔ Fits (fun i => (p i).val) r c := by
  constructor
  · rintro ⟨R,_,C,_,h⟩
    obtain ⟨rfl,rfl⟩ := pinned hr hc p h
    exact (padded_fits hr hc p).mp h
  · intro h
    exact ⟨r+4,by omega,c+4,by omega,(padded_fits hr hc p).mpr h⟩

end
end MonotoneSquare

namespace MonotoneSquare
open ClassCellAudit AvoidanceClasses
noncomputable section
open Classical

private theorem four {n : ℕ} {v : Fin n → ℕ} (a b d e : Fin n)
    (ab : a<b) (bd : b<d) (de : d<e)
    (ba : v b<v a) (db : v d<v b) (ed : v e<v d) : Occurs pat4 v := by
  refine ⟨![a,b,d,e],?_,?_⟩
  · apply Fin.strictMono_iff_lt_succ.mpr; intro i; fin_cases i <;> assumption
  · intro i j; fin_cases i <;> fin_cases j <;> dsimp [pat4] <;> omega

private theorem six {n : ℕ} {v : Fin n → ℕ} (a b d e f g : Fin n)
    (ab : a<b) (bd : b<d) (de : d<e) (ef : e<f) (fg : f<g)
    (ba : v b<v a) (ae : v a<v e) (ed : v e<v d) (dg : v d<v g)
    (gf : v g<v f) : Occurs pat6 v := by
  refine ⟨![a,b,d,e,f,g],?_,?_⟩
  · apply Fin.strictMono_iff_lt_succ.mpr; intro i; fin_cases i <;> assumption
  · intro i j; fin_cases i <;> fin_cases j <;> dsimp [pat6] <;> omega

theorem padded_avoids_iff {n r c : ℕ} (hr : r≤n) (hc : c≤n) (p : PermN n) :
    (¬Occurs pat4 (fun i => (padded hr hc p i).val) ∧
     ¬Occurs pat6 (fun i => (padded hr hc p i).val)) ↔ Fits (fun i => (p i).val) r c := by
  refine ⟨?_,fun h => avoids_two ((pinned_square_iff hr hc p).mpr h)⟩
  intro no i j ij inv
  by_contra! neither
  change i.val < j.val at ij
  unfold Hits at neither
  have jn := j.isLt; have vi := (p i).isLt
  let pt := fun (i : Fin n) => place hr (.inl i)
  let g := fun (j : Fin 8) => place hr (.inr j)
  have ord : pt i < pt j := embed_mono r ij
  have dec : (padded hr hc p (pt j)).val < (padded hr hc p (pt i)).val := by
    simp only [pt,padded_on]; exact embed_mono c inv
  change (p j).val < (p i).val at inv
  have xp (z : Fin n) : (pt z).val = embed r z.val := rfl
  have yp (z : Fin n) : (padded hr hc p (pt z)).val = embed c (p z).val := by
    rw [show pt z=place hr (.inl z) from rfl,padded_on]; rfl
  have yg (z : Fin 8) : (padded hr hc p (g z)).val = slot n c (mark z) := by
    rw [show g z=place hr (.inr z) from rfl,padded_on]; rfl
  have x0 : (g 0).val = 0 := rfl
  have y0 : (padded hr hc p (g 0)).val = c+4 := yg 0
  have x1 : (g 1).val = 1 := rfl
  have y1 : (padded hr hc p (g 1)).val = 1 := yg 1
  have x3 : (g 3).val = r+3 := rfl
  have y3 : (padded hr hc p (g 3)).val = n+7 := yg 3
  have x4 : (g 4).val = r+4 := rfl
  have y4 : (padded hr hc p (g 4)).val = 0 := yg 4
  have x6 : (g 6).val = n+6 := rfl
  have y6 : (padded hr hc p (g 6)).val = n+6 := yg 6
  have x7 : (g 7).val = n+7 := rfl
  have y7 : (padded hr hc p (g 7)).val = c+3 := yg 7
  by_cases left : i.val<r <;> by_cases low : (p j).val<c
  · apply no.1
    apply four (g 0) (pt i) (pt j) (g 4) <;> first | assumption |
      (simp only [Fin.lt_def,xp,yp,x0,x1,x3,x4,x6,x7,y0,y1,y3,y4,y6,y7,embed]; (try split_ifs) <;> omega)
  · apply no.2
    apply six (g 0) (g 1) (pt i) (pt j) (g 3) (g 6) <;> first | assumption |
      (simp only [Fin.lt_def,xp,yp,x0,x1,x3,x4,x6,x7,y0,y1,y3,y4,y6,y7,embed]; (try split_ifs) <;> omega)
  · apply no.2
    apply six (g 1) (g 4) (pt i) (pt j) (g 6) (g 7) <;> first | assumption |
      (simp only [Fin.lt_def,xp,yp,x0,x1,x3,x4,x6,x7,y0,y1,y3,y4,y6,y7,embed]; (try split_ifs) <;> omega)
  · apply no.1
    apply four (g 3) (pt i) (pt j) (g 7) <;> first | assumption |
      (simp only [Fin.lt_def,xp,yp,x0,x1,x3,x4,x6,x7,y0,y1,y3,y4,y6,y7,embed]; (try split_ifs) <;> omega)

end
end MonotoneSquare
