import Core.PosetDet
import Core.IndependentLayers
import Mathlib.Data.Finset.Sort
namespace PatternLayers
open Equiv Finset
noncomputable section
open Classical
variable {n k : ℕ} {R : Type*} [CommRing R]
abbrev Rows (n k : ℕ) := {s : Finset (Fin n) // s.card = k}
abbrev P (n : ℕ) := Perm (Fin n)

def row (S : Rows n k) := S.val.orderEmbOfFin S.property
def col (σ : P n) (S : Rows n k) := (S.val.map σ.toEmbedding).orderIsoOfFin
  (by simpa using S.property)

def std (σ : P n) (S : Rows n k) : P k :=
  let f (i : Fin k) := (col σ S).symm ⟨σ (row S i),
    mem_map.mpr ⟨_,S.val.orderEmbOfFin_mem S.property i,rfl⟩⟩
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro i j h; apply (row S).injective; apply σ.injective
    exact Subtype.mk.inj ((col σ S).symm.injective h)))

theorem std_lt (σ : P n) (S : Rows n k) (i j : Fin k) :
    std σ S i < std σ S j ↔ σ (row S i) < σ (row S j) := by
  exact (col σ S).symm.lt_iff_lt

def rel (τ : P k) (S : Rows n k) (x y : Fin n) :=
  ∃ i j : Fin k, x=row S i ∧ y=row S j ∧ τ i < τ j

theorem fits (τ : P k) (S : Rows n k) (σ : P n) :
    PosetDet.Fits (rel τ S) (id ∘ σ) ↔ std σ S = τ := by
  constructor
  · intro h
    have mono : StrictMono (fun i => std σ S (τ.symm i)) := by
      intro i j hij
      apply (std_lt ..).mpr
      exact h _ _ ⟨_,_,rfl,rfl,by simpa using hij⟩
    exact Equiv.ext fun i => by simpa using mono.apply_eq (x := τ i)
  · rintro he _ _ ⟨i,j,rfl,rfl,h⟩
    exact (std_lt ..).mp (he ▸ h)

def occ (τ : P k) (σ : P n) : ℕ := (univ.filter (fun S : Rows n k => std σ S = τ)).card
def W (τ : P k) (A : Matrix (Fin n) (Fin n) R) : R :=
  ∑ σ : P n, (occ τ σ : R)*PosetDet.term A σ

theorem chains (τ : P k) (A : Matrix (Fin n) (Fin n) R) :
    W τ A = ∑ S : Rows n k, PosetDet.det (rel τ S) id A := by
  unfold W PosetDet.det
  rw [sum_comm]; apply sum_congr rfl; intro σ _
  unfold occ
  simp_rw [fits]
  rw [←sum_filter,sum_const,nsmul_eq_mul]

theorem group (σ : P n) (f : P k → ℕ) :
    ∑ τ : P k, f τ * occ τ σ = ∑ S : Rows n k, f (std σ S) := by
  classical
  exact (sum_fiberwise_of_maps_to (g := std σ) (t := univ) (fun _ _ => mem_univ _)
    (fun S => f (std σ S))).symm ▸ (by
      apply sum_congr rfl; intro τ _
      calc
        _ = ∑ S ∈ univ.filter (fun S : Rows n k => std σ S=τ), f τ := by simp [occ,mul_comm]
        _ = _ := sum_congr rfl (fun S h => by rw [(mem_filter.mp h).2]))

theorem sum_occ (σ : P n) : ∑ τ : P k, occ τ σ = n.choose k := by
  have h := group σ (fun _ : P k => 1)
  simp only [one_mul,sum_const,card_univ,nsmul_one] at h
  rw [h,Fintype.card_subtype]
  rw [show univ.filter (fun s : Finset (Fin n) => s.card=k) = (univ : Finset (Fin n)).powersetCard k by ext; simp]
  simp [card_powersetCard]

theorem sum_W (k : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    ∑ τ : P k, W τ A = (n.choose k:R)*A.det := by
  classical
  rw [←PosetDet.antichain (v := @id (Fin n))]
  unfold W PosetDet.det
  rw [sum_comm,mul_sum]; apply sum_congr rfl; intro σ _
  rw [←sum_mul,←Nat.cast_sum,sum_occ]
  simp [PosetDet.Fits]

def support (F : Finset (Fin n × Fin n)) := F.image Prod.fst ∪ F.image Prod.snd
def edge (S : Rows n k) : Fin k × Fin k ↪ Fin n × Fin n :=
  (row S).toEmbedding.prodMap (row S).toEmbedding

theorem support_map (S : Rows n k) (F : Finset (Fin k × Fin k)) :
    support (F.map (edge S)) = (support F).map (row S).toEmbedding := by
  ext x
  simp only [support, mem_union, mem_image, mem_map]
  constructor
  · rintro (⟨_,⟨p,hp,rfl⟩,rfl⟩|⟨_,⟨p,hp,rfl⟩,rfl⟩)
    · exact ⟨p.1,Or.inl ⟨p,hp,rfl⟩,rfl⟩
    · exact ⟨p.2,Or.inr ⟨p,hp,rfl⟩,rfl⟩
  · rintro ⟨_,(⟨p,hp,rfl⟩|⟨p,hp,rfl⟩),rfl⟩
    · exact Or.inl ⟨_,⟨p,hp,rfl⟩,rfl⟩
    · exact Or.inr ⟨_,⟨p,hp,rfl⟩,rfl⟩

theorem edge_inv (S : Rows n k) (σ : P n) (p : Fin k × Fin k) :
    edge S p ∈ MarkedSign.invs σ ↔ p ∈ MarkedSign.invs (std σ S) := by
  simp [MarkedSign.invs,edge,std_lt]

theorem row_univ (S : Rows n k) : univ.map (row S).toEmbedding = S.val := by
  apply eq_of_subset_of_card_le
  · intro x hx; obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact S.val.orderEmbOfFin_mem _ i
  · simp [S.property]

def localized (σ : P n) (t : ℕ) (s : Finset (Fin n)) :=
  ((MarkedSign.invs σ).powersetCard t).filter (fun F => support F = s)
def full (t : ℕ) (τ : P k) := (localized τ t univ).card

theorem fiber (σ : P n) (S : Rows n k) (t : ℕ) :
    (localized σ t S.val).card = full t (std σ S) := by
  let e := edge S
  let E : Finset (Fin k × Fin k) ↪ Finset (Fin n × Fin n) :=
    ⟨fun F => F.map e, Finset.map_injective e⟩
  suffices H : (localized (std σ S) t univ).map E = localized σ t S.val by
    rw [←H,card_map]; rfl
  ext H
  simp only [localized,mem_map,mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨F,⟨⟨hF,hc⟩,hs⟩,rfl⟩
    change ((F.map e ⊆ _ ∧ (F.map e).card = t) ∧ support (F.map e) = S.val)
    refine ⟨⟨?_,by simpa using hc⟩,?_⟩
    · intro p hp; obtain ⟨z,hz,rfl⟩ := mem_map.mp hp
      exact (edge_inv S σ _).mpr (hF hz)
    · rw [show e = edge S by rfl,support_map,hs,row_univ]
  · rintro ⟨⟨hH,hc⟩,hs⟩
    let F := univ.filter (fun p => e p ∈ H)
    have hmap : F.map e = H := by
      ext p
      constructor
      · intro h; obtain ⟨z,hz,rfl⟩ := mem_map.mp h
        exact (mem_filter.mp hz).2
      · intro hp
        have ha : p.1 ∈ S.val := hs ▸ mem_union_left _ (mem_image_of_mem Prod.fst hp)
        have hb : p.2 ∈ S.val := hs ▸ mem_union_right _ (mem_image_of_mem Prod.snd hp)
        rw [←row_univ S] at ha hb
        obtain ⟨a,_,h₁⟩ := mem_map.mp ha
        obtain ⟨b,_,h₂⟩ := mem_map.mp hb
        have hz : e (a,b) = p := Prod.ext h₁ h₂
        exact mem_map.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hz ▸ hp⟩,hz⟩
    refine ⟨F,⟨⟨?_,by simpa [←hmap] using hc⟩,?_⟩,hmap⟩
    · intro p hp; exact (edge_inv S σ _).mp (hH (mem_filter.mp hp).2)
    · apply Finset.map_injective (row S).toEmbedding
      rw [←support_map,←row_univ S] at *
      exact (congrArg support hmap).trans hs


theorem choose_patterns (σ : P n) (t : ℕ) :
    (MarkedSign.invs σ).card.choose t =
      ∑ k ∈ range (2*t+1), ∑ τ : P k, full t τ * occ τ σ := by
  let G := (MarkedSign.invs σ).powersetCard t
  let V := (univ : Finset (Finset (Fin n))).filter (fun s => s.card ≤ 2*t)
  have H : Set.MapsTo (@support n) (G : Set _) (V : Set _) := by
    intro F hF
    have hc := (mem_powersetCard.mp hF).2
    have h₁ := card_union_le (F.image Prod.fst) (F.image Prod.snd)
    have h₂ := card_image_le (s := F) (f := Prod.fst)
    have h₃ := card_image_le (s := F) (f := Prod.snd)
    exact mem_filter.mpr ⟨mem_univ _,by unfold support; omega⟩
  have hv : ∀ s ∈ V, s.card ∈ range (2*t+1) := by
    intro s hs; exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hs).2)
  calc
    _ = G.card := (card_powersetCard _ _).symm
    _ = ∑ s ∈ V, (localized σ t s).card := card_eq_sum_card_fiberwise H
    _ = ∑ k ∈ range (2*t+1), ∑ s ∈ V.filter (fun s => s.card=k), (localized σ t s).card :=
      (sum_fiberwise_of_maps_to hv _).symm
    _ = _ := by
      apply sum_congr rfl; intro k hk
      rw [group]
      have he : V.filter (fun s => s.card=k) = univ.filter (fun s : Finset (Fin n) => s.card=k) := by
        have hk₁ := mem_range.mp hk; ext s; simp [V]; omega
      rw [he,sum_subtype (p := fun s : Finset (Fin n) => s.card=k) _ (fun _ => by simp) (fun s => (localized σ t s).card)]
      exact sum_congr rfl (fun S _ => fiber σ S t)

def patternLayer (A : Matrix (Fin n) (Fin n) R) (t : ℕ) :=
  ∑ k ∈ range (2*t+1), ∑ τ : P k, (full t τ : R)*W τ A

theorem layer_W (A : Matrix (Fin n) (Fin n) R) (t : ℕ) :
    IndependentLayers.signedLayer A t = patternLayer A t := by
  unfold IndependentLayers.signedLayer patternLayer W
  simp_rw [mul_sum]
  simp_rw [show ∀ k, (∑ τ : P k, ∑ σ : P n, (full t τ:R) * ((occ τ σ:R)*PosetDet.term A σ)) = ∑ σ : P n, ∑ τ : P k, (full t τ:R) * ((occ τ σ:R)*PosetDet.term A σ) from fun _ => sum_comm]
  rw [sum_comm]; apply sum_congr rfl; intro σ _
  rw [choose_patterns σ t]
  push_cast
  unfold PosetDet.term CumulantPins.term
  simp_rw [mul_sum,sum_mul]
  apply sum_congr rfl; intro k _
  apply sum_congr rfl; intro τ _; ring

theorem mod_eight (A : Matrix (Fin n) (Fin n) R) (hz : (2:R)^3=0) :
    A.permanent = patternLayer A 0 - 2*patternLayer A 1 + 4*patternLayer A 2 := by
  rw [IndependentLayers.permanent_truncated A 3 hz]
  simp [sum_range_succ, layer_W]; ring


theorem full_zero_of_few (τ : P k) {t : ℕ}
    (h : ((univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)).card < t) :
    full t τ = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro F hF
  obtain ⟨⟨hs,hc⟩,_⟩ := (show F ⊆ MarkedSign.invs τ ∧ F.card = t from
    mem_powersetCard.mp (mem_filter.mp hF).1), (mem_filter.mp hF).2
  have hb := card_le_card (hs.trans (show MarkedSign.invs τ ⊆ univ.filter
    (fun p : Fin k × Fin k => p.1<p.2) from fun p hp =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.1⟩))
  omega

theorem three_weight (τ : P 3) : full 2 τ = (MarkedSign.invs τ).card.choose 2 := by
  unfold full localized
  rw [filter_eq_self.mpr,card_powersetCard]
  intro F hF
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hF
  apply eq_univ_of_forall
  intro x; by_contra hx
  have sub : F ⊆ univ.filter (fun p : Fin 3 × Fin 3 =>
      p.1 < p.2 ∧ p.1 ≠ x ∧ p.2 ≠ x) := by
    intro p hp
    refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hs hp)).2.1,?_,?_⟩
    · rintro rfl; exact hx (mem_union_left _ (mem_image_of_mem Prod.fst hp))
    · rintro rfl; exact hx (mem_union_right _ (mem_image_of_mem Prod.snd hp))
  have ha := card_le_card sub
  have hb : (univ.filter (fun p : Fin 3 × Fin 3 =>
      p.1 < p.2 ∧ p.1 ≠ x ∧ p.2 ≠ x)).card = 1 := by fin_cases x <;> decide
  omega

def weightSum (t k : ℕ) (σ : P n) := ∑ τ : P k, full t τ * occ τ σ

theorem choose_two (σ : P n) :
    (MarkedSign.invs σ).card.choose 2 =
      (∑ τ : P 3, (MarkedSign.invs τ).card.choose 2 * occ τ σ) + weightSum 2 4 σ := by
  have z₀ : weightSum 2 0 σ = 0 := sum_eq_zero fun τ _ => by rw [full_zero_of_few τ (by decide : _ < 2),zero_mul]
  have z₁ : weightSum 2 1 σ = 0 := sum_eq_zero fun τ _ => by rw [full_zero_of_few τ (by decide : _ < 2),zero_mul]
  have z₂ : weightSum 2 2 σ = 0 := sum_eq_zero fun τ _ => by rw [full_zero_of_few τ (by decide : _ < 2),zero_mul]
  rw [choose_patterns]
  change ∑ k ∈ range 5, weightSum 2 k σ = _
  simp [sum_range_succ,z₀,z₁,z₂]
  simp [weightSum,three_weight]


def reversal : P 2 := Equiv.swap 0 1

theorem two_weight (τ : P 2) : full 1 τ = if τ = reversal then 1 else 0 := by
  have hf : τ 1 < τ 0 ↔ τ = reversal := by
    constructor
    · intro h; ext i; fin_cases i <;> simp [reversal]; all_goals omega
    · rintro rfl; decide
  have he : MarkedSign.invs τ = if τ 1 < τ 0 then {(0,1)} else ∅ := by
    ext ⟨i,j⟩; fin_cases i <;> fin_cases j <;>
      by_cases h : τ 1 < τ 0 <;> simp [MarkedSign.invs,h]
  by_cases h : τ = reversal
  · subst τ; decide
  · simp [full,localized,he,hf,h]

theorem layer_one (A : Matrix (Fin n) (Fin n) R) : patternLayer A 1 = W reversal A := by
  have hz (k : ℕ) (small : ((univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)).card < 1) :
      (∑ τ : P k, (full 1 τ:R)*W τ A) = 0 := by
    simp [full_zero_of_few _ small]
  unfold patternLayer
  change ∑ k ∈ range 3, _ = _
  simp only [sum_range_succ,sum_range_zero,hz 0 (by decide),hz 1 (by decide),zero_add]
  simp [two_weight,ite_mul]

theorem layer_zero (A : Matrix (Fin n) (Fin n) R) : patternLayer A 0 = A.det := by
  rw [←layer_W,←PosetDet.antichain (v := @id (Fin n))]
  simp [PosetDet.det,PosetDet.Fits,PosetDet.term,IndependentLayers.signedLayer,CumulantPins.term]

theorem layer_two (A : Matrix (Fin n) (Fin n) R) :
    patternLayer A 2 = (∑ τ : P 3, ((MarkedSign.invs τ).card.choose 2:R)*W τ A) +
      ∑ τ : P 4, (full 2 τ:R)*W τ A := by
  have hz (k : ℕ) (small : ((univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)).card < 2) :
      (∑ τ : P k, (full 2 τ:R)*W τ A) = 0 := by simp [full_zero_of_few _ small]
  unfold patternLayer
  change ∑ k ∈ range 5, _ = _
  simp only [sum_range_succ,sum_range_zero,hz 0 (by decide),hz 1 (by decide),hz 2 (by decide),zero_add,three_weight]

theorem permanent_patterns_eight (A : Matrix (Fin n) (Fin n) R) (hz : (2:R)^3 = 0) :
    A.permanent = A.det - 2*W reversal A + 4*((∑ τ : P 3,
      ((MarkedSign.invs τ).card.choose 2:R)*W τ A) + ∑ τ : P 4, (full 2 τ:R)*W τ A) := by
  rw [mod_eight A hz, layer_zero, layer_one, layer_two]

end

def witA : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0,0,1,0; 1,1,0,1; 1,0,1,0; 1,1,0,0]
def witB : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,1,1,1; 1,1,0,1; 1,0,1,0; 1,1,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem carry_example :
    (IndependentLayers.signedLayer witA 0, IndependentLayers.signedLayer witA 1,
      IndependentLayers.signedLayer witA 2) = (1,4,6) ∧
    (IndependentLayers.signedLayer witB 0, IndependentLayers.signedLayer witB 1,
      IndependentLayers.signedLayer witB 2) = (1,4,5) := by decide +kernel

open Finset Equiv
def pathCount (τ : P 4) (up : Bool) : ℕ := (univ.filter fun e : P 4 =>
    e 0 < e 1 ∧ e 2 < e 3 ∧ e 0 < e 2 ∧
    τ (e 1) < τ (e 0) ∧ τ (e 3) < τ (e 2) ∧ decide (τ (e 0) < τ (e 2)) = up).card

set_option maxRecDepth 500000 in
set_option maxHeartbeats 10000000 in
theorem path_formula : ∀ τ : P 4, full 2 τ = pathCount τ false + pathCount τ true := by
  decide +kernel

def starCount (τ : P 4) (s : Fin 3 → Bool × Bool) : ℕ :=
  (univ.filter fun e : P 4 => ∀ i : Fin 3,
    (decide (e 0 < e i.succ), decide (τ (e 0) < τ (e i.succ))) = s i).card

def swapSum (f : P 4 → ℕ) := f 1 + f (swap 0 1) + f (swap 2 3) + f (swap 0 1 * swap 2 3)

set_option maxRecDepth 500000 in
set_option maxHeartbeats 10000000 in
theorem dual_pm : swapSum (full 2) % 2 = 1 := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 10000000 in
theorem dual_stars : ∀ s : Fin 3 → Bool × Bool, swapSum (fun τ => starCount τ s) % 2 = 0 := by
  decide +kernel
open Finset Equiv
noncomputable section
open Classical
theorem on_perm {n k : ℕ} {R : Type*} [CommRing R] (τ : P k) (σ : P n) :
  W τ (fun i j => if j = σ i then (1:R) else 0) = (occ τ σ : R) * (σ.sign : ℤ) := by
  let A : Matrix (Fin n) (Fin n) R := fun i j => if j=σ i then 1 else 0
  change W τ A = _
  unfold W
  rw [sum_eq_single σ]
  · simp [PosetDet.term,A]
  · intro π _ h
    obtain ⟨i,hi⟩ : ∃ i, π i ≠ σ i := by
      by_contra! bad; exact h (Equiv.ext bad)
    have hz : ∏ j, A j (π j) = 0 := prod_eq_zero (mem_univ i) (by simp [A,hi])
    simp [PosetDet.term,hz]
  · simp

def functional (f : P 4 → ZMod 2) := f 1 + f (swap 0 1) + f (swap 2 3) + f (swap 0 1 * swap 2 3)

theorem no_star_sum {m : ℕ} (q : Fin m → Fin 3 → Bool × Bool) (c : Fin m → ZMod 2) :
    ¬∀ τ : P 4, (full 2 τ : ZMod 2) = ∑ i, c i * (starCount τ (q i) : ZMod 2) := by
  intro he
  have hs (i : Fin m) : functional (fun τ => (starCount τ (q i) : ZMod 2)) = 0 := by
    have h := dual_stars (q i)
    have heq : ((swapSum (fun τ => starCount τ (q i)) : ℕ) : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h)
    simpa [functional,swapSum] using heq
  have hp : functional (fun τ => (full 2 τ : ZMod 2)) ≠ 0 := by
    have h := dual_pm
    intro bad
    have heq : ((swapSum (full 2) : ℕ) : ZMod 2) = 0 := by simpa [functional,swapSum] using bad
    have hh := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp heq)
    omega
  apply hp
  unfold functional
  simp_rw [he,←sum_add_distrib]
  apply sum_eq_zero; intro i _
  simpa only [functional,mul_add,mul_zero] using congrArg (c i * ·) (hs i)
end

/-- Row and column comparisons on four named points, with injective labellings. -/
abbrev Test := List (Fin 4 × Fin 4)
def forestCount (τ : P 4) (tests : Test × Test) : ℕ :=
  (Finset.univ.filter fun e : P 4 =>
    tests.1.all (fun p => decide (e p.1 < e p.2)) &&
    tests.2.all (fun p => decide (τ (e p.1) < τ (e p.2)))).card

def correctionForests : List (Test × Test) := [
  ([(0,1)], [(0,1),(0,2),(2,3)]),
  ([(1,0)], [(1,0),(0,2),(2,3)]),
  ([(0,1),(0,2),(2,3)], [(0,1)]),
  ([(1,0),(0,2),(2,3)], [(1,0)]),
  ([(0,1),(0,2)], [(0,1),(0,2),(1,3)]),
  ([(1,0),(0,2)], [(1,0),(0,2),(1,3)]),
  ([(0,1),(0,2),(1,3)], [(0,1),(0,2)]),
  ([(1,0),(0,2),(1,3)], [(1,0),(0,2)])]

/- Residual quartic target, with the eight explicitly oriented corrections. -/
set_option maxRecDepth 500000 in
set_option maxHeartbeats 10000000 in
theorem residual : ∀ τ : P 4, full 2 τ % 2 =
    ((if τ = swap 0 1 * swap 2 3 then 1 else 0) +
     (if τ = swap 0 3 * swap 1 2 then 1 else 0) +
     (correctionForests.map (forestCount τ)).sum) % 2 := by decide +kernel

noncomputable def forestMoment {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (g : Test × Test) :=
  ∑ τ : P 4, (forestCount τ g : ZMod 2) * W τ A

theorem weighted_residual {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (∑ τ : P 4, (full 2 τ : ZMod 2) * W τ A) =
    W (swap 0 1 * swap 2 3 : P 4) A + W (swap 0 3 * swap 1 2 : P 4) A +
    (correctionForests.map (forestMoment A)).sum := by
  classical
  have lin (l : List (Test × Test)) :
      (∑ τ : P 4, ((l.map (forestCount τ)).sum : ZMod 2) * W τ A) =
      (l.map (forestMoment A)).sum := by
    induction l with
    | nil => simp
    | cons g l ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_mul,sum_add_distrib,ih]; rfl
  have coeff (τ : P 4) := (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr (residual τ)
  simp_rw [coeff, Nat.cast_add, add_mul, sum_add_distrib]
  rw [lin]
  simp [ite_mul]
end PatternLayers
