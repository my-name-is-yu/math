import Core.PatternLayers
import Mathlib.Data.Fin.Rev

namespace AvoidanceClasses
open Equiv Finset
open Classical
noncomputable section
abbrev PermN := PatternLayers.P
abbrev Family := (n : ℕ) → Finset (PermN n)
variable {n k : ℕ} {R : Type*} [CommRing R]

def avoids (τ : PermN k) : Family := fun _ => univ.filter (fun σ => PatternLayers.occ τ σ = 0)
def weight (A : Matrix (Fin n) (Fin n) R) (σ : PermN n) := ∏ i, A i (σ i)
def perC (C : Finset (PermN n)) (A : Matrix (Fin n) (Fin n) R) := ∑ σ ∈ C, weight A σ
def detC (C : Finset (PermN n)) (A : Matrix (Fin n) (Fin n) R) := ∑ σ ∈ C, PosetDet.term A σ

def inverseMap : PermN n ↪ PermN n := ⟨Inv.inv, inv_injective⟩
def reindex (r c : PermN n) : PermN n ↪ PermN n where
  toFun σ := c * σ * r⁻¹
  inj' := by intro a b h; exact mul_left_cancel (mul_right_cancel h)

theorem weight_inverse (A : Matrix (Fin n) (Fin n) R) (σ : PermN n) :
    weight A.transpose (inverseMap σ) = weight A σ := by
  symm
  simpa [weight, inverseMap, Matrix.transpose_apply] using
    (Equiv.prod_comp σ (fun j => A (σ.symm j) j))

theorem transpose_per (C : Finset (PermN n)) (A : Matrix (Fin n) (Fin n) R) :
    perC (C.map inverseMap) A.transpose = perC C A := by
  simp [perC,weight_inverse]

theorem transpose_det (C : Finset (PermN n)) (A : Matrix (Fin n) (Fin n) R) :
    detC (C.map inverseMap) A.transpose = detC C A := by
  unfold detC
  rw [sum_map]; apply sum_congr rfl; intro σ _
  change (((σ⁻¹.sign : ℤ) : R) * weight A.transpose (inverseMap σ)) = _
  rw [Perm.sign_inv,weight_inverse]; rfl

theorem weight_reindex (A : Matrix (Fin n) (Fin n) R) (σ r c : PermN n) :
    weight (A.submatrix r.symm c.symm) (reindex r c σ) = weight A σ := by
  change (∏ i, A (r.symm i) (c.symm (c (σ (r.symm i))))) = _
  simpa [weight] using
    (r.symm.prod_comp (fun j => A j (σ j)))

theorem reorder_per (C : Finset (PermN n)) (A : Matrix (Fin n) (Fin n) R) (r c : PermN n) :
    perC (C.map (reindex r c)) (A.submatrix r.symm c.symm) = perC C A := by
  simp [perC,weight_reindex]

/-- Setting either permutation to Fin.revPerm and the other to 1 gives the two reflections. -/
theorem reorder_det (C : Finset (PermN n)) (A : Matrix (Fin n) (Fin n) R) (r c : PermN n) :
    detC (C.map (reindex r c)) (A.submatrix r.symm c.symm) =
      ((r.sign : ℤ) : R) * ((c.sign : ℤ) : R) * detC C A := by
  unfold detC
  rw [sum_map,mul_sum]; apply sum_congr rfl; intro σ _
  change ((((c * σ * r⁻¹).sign : ℤ) : R) * weight _ (reindex r c σ)) = _
  rw [weight_reindex]
  simp [PosetDet.term,weight,Perm.sign_mul,Perm.sign_inv]
  ring

/-- A pattern is an increasing choice of positions and an increasing choice of values. -/
def embeds (τ : PermN k) (σ : PermN n) :=
  ∃ e f : Fin k → Fin n, StrictMono e ∧ StrictMono f ∧ ∀ i, σ (e i) = f (τ i)

theorem occurs_iff (τ : PermN k) (σ : PermN n) :
    0 < PatternLayers.occ τ σ ↔ embeds τ σ := by
  rw [PatternLayers.occ,card_pos]
  constructor
  · rintro ⟨S,hS⟩
    have hs := (mem_filter.mp hS).2
    refine ⟨PatternLayers.row S,fun j => σ (PatternLayers.row S (τ.symm j)),
      (PatternLayers.row S).strictMono,?_,fun i => by simp⟩
    intro a b hab
    apply (PatternLayers.std_lt ..).mp
    simpa [hs] using hab
  · rintro ⟨e,f,he,hf,eq⟩
    let S : PatternLayers.Rows n k := ⟨univ.image e, by
      rw [card_image_of_injective _ he.injective]; simp⟩
    have hr : e = PatternLayers.row S := orderEmbOfFin_unique S.property
      (fun i => mem_image.mpr ⟨i,mem_univ _,rfl⟩) he
    refine ⟨S,mem_filter.mpr ⟨mem_univ _,(PatternLayers.fits τ S σ).mp ?_⟩⟩
    rintro _ _ ⟨i,j,rfl,rfl,h⟩
    change σ (PatternLayers.row S i) < σ (PatternLayers.row S j)
    rw [← hr,eq,eq]; exact hf h

theorem avoids_iff (τ : PermN k) (σ : PermN n) :
    σ ∈ avoids τ n ↔ ¬embeds τ σ := by simp [avoids,←occurs_iff]

private theorem inv_embed {τ : PermN k} {σ : PermN n} :
    embeds τ σ → embeds τ⁻¹ σ⁻¹ := by
  rintro ⟨e,f,he,hf,eq⟩
  refine ⟨f,e,hf,he,fun i => ?_⟩
  apply σ.injective
  simpa using (eq (τ.symm i)).symm

theorem transpose_class (τ : PermN k) (σ : PermN n) :
    σ⁻¹ ∈ avoids τ⁻¹ n ↔ σ ∈ avoids τ n := by
  simp only [avoids_iff]
  exact not_congr ⟨fun h => by simpa using inv_embed h,inv_embed⟩

private theorem reflMono {e : Fin k → Fin n} (he : StrictMono e) :
    StrictMono (fun i : Fin k => (e i.rev).rev) := by
  intro i j hij; exact Fin.rev_lt_rev.mpr (he (Fin.rev_lt_rev.mpr hij))

private theorem rev_embed {τ : PermN k} {σ : PermN n} :
    embeds τ σ → embeds (τ * Fin.revPerm) (σ * Fin.revPerm) := by
  rintro ⟨e,f,he,hf,eq⟩
  exact ⟨_,f,reflMono he,hf,fun i => by simpa [Equiv.Perm.mul_apply] using eq i.rev⟩

private theorem comp_embed {τ : PermN k} {σ : PermN n} :
    embeds τ σ → embeds (Fin.revPerm * τ) (Fin.revPerm * σ) := by
  rintro ⟨e,f,he,hf,eq⟩
  exact ⟨e,_,he,reflMono hf,fun i => by simpa [Equiv.Perm.mul_apply] using congrArg Fin.rev (eq i)⟩

private theorem rev_square (n : ℕ) : (@Fin.revPerm n) * Fin.revPerm = 1 := by ext; simp [Perm.mul_apply]

theorem row_class (τ : PermN k) (σ : PermN n) :
    σ * Fin.revPerm ∈ avoids (τ * Fin.revPerm) n ↔ σ ∈ avoids τ n := by
  simp only [avoids_iff]
  exact not_congr ⟨fun h => by simpa [mul_assoc,rev_square] using rev_embed h,rev_embed⟩

theorem col_class (τ : PermN k) (σ : PermN n) :
    Fin.revPerm * σ ∈ avoids (Fin.revPerm * τ) n ↔ σ ∈ avoids τ n := by
  simp only [avoids_iff]
  exact not_congr ⟨fun h => by simpa [←mul_assoc,rev_square] using comp_embed h,comp_embed⟩

/-- With the maximum at p, a 231 straddling the split is detected by a left value
larger than a right value. This is the structural step of the interval recurrence. -/
def free231 (v : Fin n → ℕ) (s : Set (Fin n)) :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ l ∈ s, i < j → j < l → v l < v i → v i < v j → False

theorem split231 (v : Fin n → ℕ) (p : Fin n) (hm : ∀ i, i ≠ p → v i < v p) :
    free231 v Set.univ ↔ free231 v {i | i < p} ∧ free231 v {i | p < i} ∧
      ∀ i j, i < p → p < j → v i ≤ v j := by
  constructor
  · intro h
    refine ⟨fun i _ j _ l _ => h i (by simp) j (by simp) l (by simp),
      fun i _ j _ l _ => h i (by simp) j (by simp) l (by simp), ?_⟩
    intro i j hip hpj
    by_contra! bad
    exact h i (by simp) p (by simp) j (by simp) hip hpj bad (hm i hip.ne)
  · rintro ⟨hl,hr,hs⟩ i _ j _ l _ hij hjl hli hij'
    by_cases h : l < p
    · exact hl i (lt_trans (lt_trans hij hjl) h) j (lt_trans hjl h) l h hij hjl hli hij'
    by_cases h' : p < i
    · exact hr i h' j (lt_trans h' hij) l (lt_trans (lt_trans h' hij) hjl) hij hjl hli hij'
    by_cases e : i = p
    · subst i; exact (hm j hij.ne').not_gt hij'
    by_cases f : l = p
    · subst l; exact (hm i (lt_trans hij hjl).ne).not_gt hli
    exact (hs i l (lt_of_le_of_ne (le_of_not_gt h') e)
      (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm f))).not_gt hli
def free321 {ι β : Type*} [LinearOrder ι] [LinearOrder β] (v : ι → β) :=
  ∀ i j l, i < j → j < l → v l < v j → v j < v i → False

def pat231 : PermN 3 := Equiv.swap 0 1 * Equiv.swap 1 2

private theorem mono3 {α : Type*} [LinearOrder α] {a b c : α} (h : a < b) (g : b < c) :
    StrictMono (![a,b,c] : Fin 3 → α) := by
  have hac := h.trans g
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

theorem avoids231_iff (σ : PermN n) :
    σ ∈ avoids pat231 n ↔ free231 (fun i => (σ i).val) Set.univ := by
  rw [avoids_iff]
  constructor
  · intro h i _ j _ l _ hij hjl hli hij'
    apply h
    refine ⟨![i,j,l],![σ l,σ i,σ j],mono3 hij hjl,mono3 (show σ l < σ i from hli)
      (show σ i < σ j from hij'),?_⟩
    intro x; fin_cases x <;> rfl
  · rintro h ⟨e,f,he,hf,hσ⟩
    apply h (e 0) (by trivial) (e 1) (by trivial) (e 2) (by trivial)
      (he (by decide : (0 : Fin 3) < 1)) (he (by decide : (1 : Fin 3) < 2))
    · change σ (e 2) < σ (e 0); rw [hσ,hσ]; exact hf (by decide)
    · change σ (e 0) < σ (e 1); rw [hσ,hσ]; exact hf (by decide)

theorem avoids321_iff (σ : PermN n) :
    σ ∈ avoids (@Fin.revPerm 3) n ↔ free321 σ := by
  rw [avoids_iff]
  constructor
  · intro h i j l hij hjl hli hij'
    apply h
    refine ⟨![i,j,l],![σ l,σ j,σ i],mono3 hij hjl,mono3 hli hij',?_⟩
    intro x; fin_cases x <;> rfl
  · rintro h ⟨e,f,he,hf,hσ⟩
    apply h (e 0) (e 1) (e 2) (he (by decide : (0 : Fin 3) < 1))
      (he (by decide : (1 : Fin 3) < 2))
    · rw [hσ,hσ]; exact hf (by decide)
    · rw [hσ,hσ]; exact hf (by decide)

/-- The wire subsequence is increasing. Every inverted local pair has an earlier
guard above it. Under these two hypotheses class membership is exactly local sorting. -/
theorem guarded_tracks {ι β : Type*} [LinearOrder ι] [LinearOrder β]
    (v : ι → β) (localRows : Set ι) (hinj : Function.Injective v)
    (wire : StrictMonoOn v localRowsᶜ)
    (guard : ∀ i ∈ localRows, ∀ j ∈ localRows, i < j → v j < v i →
      ∃ g, g < i ∧ v i < v g) :
    free321 v ↔ StrictMonoOn v localRows := by
  constructor
  · intro free i hi j hj lt
    rcases lt_or_gt_of_ne (hinj.ne lt.ne) with ok|bad
    · exact ok
    obtain ⟨g,hg,hv⟩ := guard i hi j hj lt bad
    exact False.elim (free g i j hg lt bad hv)
  · intro sorted i j l hij hjl hlj hji
    by_cases hi : i ∈ localRows <;> by_cases hj : j ∈ localRows <;> by_cases hl : l ∈ localRows
    all_goals first
      | exact (sorted hi hj hij).not_gt hji
      | exact (sorted hj hl hjl).not_gt hlj
      | exact (sorted hi hl (hij.trans hjl)).not_gt (hlj.trans hji)
      | exact (wire hi hj hij).not_gt hji
      | exact (wire hj hl hjl).not_gt hlj
      | exact (wire hi hl (hij.trans hjl)).not_gt (hlj.trans hji)

/-- If every wire is a left-to-right record, the last three positions of
any 4231 are local and form 231. This permits a diagonal exclusion layer. -/
theorem records_avoid4231 (v : Fin n → ℕ) (locals : Set (Fin n))
    (record : ∀ j, j ∉ locals → ∀ i, i < j → v i < v j)
    (sortedBlocks : free231 v locals) :
    ∀ a b c d, a < b → b < c → c < d →
      v d < v b → v b < v c → v c < v a → False := by
  intro a b c d hab hbc hcd hdb hbc' hca
  have loc (j : Fin n) (hj : a < j) (h : v j < v a) : j ∈ locals := by
    by_contra hn
    exact (record j hn a hj).not_gt h
  exact sortedBlocks b (loc b hab (hbc'.trans hca)) c (loc c (hab.trans hbc) hca)
    d (loc d ((hab.trans hbc).trans hcd) (hdb.trans (hbc'.trans hca))) hbc hcd hdb hbc'

private theorem row_count (σ : PermN n) (h : free321 σ) (i : Fin n) :
    (univ.filter (fun j => i < j ∧ σ j < σ i)).card = (σ i).val - i.val := by
  let E := Iio i
  let V := (Iio (σ i)).map σ.symm.toEmbedding
  have memV (j : Fin n) : j ∈ V ↔ σ j < σ i := by simp [V]
  have eq : univ.filter (fun j => i < j ∧ σ j < σ i) = V \ E := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_sdiff,memV,E,mem_Iio]
    constructor
    · rintro ⟨a,b⟩; exact ⟨b,a.not_gt⟩
    · rintro ⟨b,a⟩; exact ⟨lt_of_le_of_ne (le_of_not_gt a) (fun eq => by subst j; simp at b),b⟩
  rw [eq]
  have ec : E.card = i.val := by simp [E]
  have vc : V.card = (σ i).val := by simp [V]
  by_cases sub : E ⊆ V
  · rw [card_sdiff_of_subset sub,ec,vc]
  · obtain ⟨a,ha,ha'⟩ := not_subset.mp sub
    have hi : a < i := mem_Iio.mp ha
    have hia : σ i < σ a := lt_of_le_of_ne (le_of_not_gt ((memV a).not.mp ha'))
      (σ.injective.ne hi.ne')
    have sub' : V ⊆ E := by
      intro j hj
      have b := (memV j).mp hj
      by_contra hn
      have ij : i < j := lt_of_le_of_ne (le_of_not_gt (mt mem_Iio.mpr hn))
        (fun eq => by subst j; simp at b)
      exact h a i j hi ij b hia
    have le := card_le_card sub'
    rw [ec,vc] at le
    simp [sdiff_eq_empty_iff_subset.mpr sub',Nat.sub_eq_zero_of_le le]

theorem inv_excess (σ : PermN n) (h : free321 σ) :
    (MarkedSign.invs σ).card = ∑ i, ((σ i).val - i.val) := by
  rw [← Cumulant.invs_fin]
  unfold Cumulant.invs
  apply sum_congr rfl; intro i _
  rw [←row_count σ h i,card_eq_sum_ones,sum_filter]
  simp

theorem sign_excess (σ : PermN n) (h : free321 σ) :
    (σ.sign : ℤ) = ∏ i, (-1 : ℤ)^((σ i).val - i.val) := by
  rw [MarkedSign.sign_eq, inv_excess σ h, Finset.prod_pow_eq_pow_sum]

def twist (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  fun i j => (-1 : R)^(j.val - i.val) * A i j

theorem det_as_per321 (A : Matrix (Fin n) (Fin n) R) :
    detC (avoids (@Fin.revPerm 3) n) A = perC (avoids (@Fin.revPerm 3) n) (twist A) := by
  unfold detC perC
  apply sum_congr rfl; intro σ h
  rw [PosetDet.term, sign_excess σ ((avoids321_iff σ).mp h)]
  simp [weight,twist,prod_mul_distrib]

/-- The four sectors of an order-preserving two-slot transfer
are empty, the two singleton states, and full. -/
def gate (a b c d : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,0,0,0; 0,a,b,0; 0,c,d,0; 0,0,0,a*d]

theorem swap_gate : gate 1 1 0 1 * gate 1 0 (-1) 1 * gate 1 1 0 1 * gate (-1) 0 0 1 =
    !![1,0,0,0; 0,0,1,0; 0,1,0,0; 0,0,0,-1] := by decide

theorem exclusion_gate : gate 0 1 1 0 * gate 0 1 1 0 =
    !![1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,0] := by decide

end
end AvoidanceClasses
