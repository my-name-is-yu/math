import Reader

namespace WeightedCSP.Reader

open Groundwork Groundwork.Prog PaddedDescent.F Finset Eight.SecNetworks Input Wires Access Printed

theorem pairs_fin (x : Word) (f : ℕ → ℕ → ℤ) :
    pairsProduct x f = ∏ p : Fin (vertices x) × Fin (vertices x), f p.1 p.2 := by
  unfold pairsProduct
  simp only [prodL_eq, Fintype.prod_prod_type, Fin.prod_univ_eq_prod_range]
  exact (Fin.prod_univ_eq_prod_range (fun a => ∏ b ∈ range (vertices x), f a b) _).symm

variable (x : Word) [NeZero (domain x)] {g : ℕ} (hg : 0 < g)
private abbrev Gv := Fin (vertices x)

theorem state_decode (G : Fin g) (z : Word) (a : Gv x) :
    (((states x hg G).dec z) a).val = stateAt x g G z a := by
  change ((chunksCode (Equiv.refl _) _ _).dec z a).val = _
  rw [chunks_dec]
  simp only [stateAt,readDigit,node,chunk_eq a.isLt,Equiv.refl_apply]

theorem valid_node (G : Fin g) (z : Word) :
    valid (domain x) (node x g G) z = true ↔ z ∈ (net x hg).S G :=
  valid_iff (Equiv.refl (Fin (vertices x))) _ _

theorem valid_label (G H : Fin g) (w : Word) :
    valid (domain x) (link x g G H) w = true ↔ w ∈ (labels x hg G H).D :=
  valid_iff finProdFinEquiv _ _

theorem label_decode (G H : Fin g) (w : Word) (p : Gv x × Gv x) :
    (((labels x hg G H).dec w) p).val =
      readDigit (domain x) (link x g G H) w (p.2.val + vertices x * p.1.val) := by
  change ((chunksCode finProdFinEquiv _ _).dec w p).val = _
  rw [chunks_dec]
  have hk := (finProdFinEquiv p).isLt
  simp only [readDigit,link,finProdFinEquiv_apply_val] at hk ⊢
  rw [chunk_eq hk]

theorem interaction_read {a b : Gv x} (hab : a ≠ b) (u v : Fin (domain x)) :
    (model x).network.Ψ a b u v = across x a b u v := by
  rcases lt_or_gt_of_ne hab with h|h
  · rw [Instance.interaction _ h]
    simp only [across,model,show a.val<b.val from h,if_true]
    rfl
  · rw [Network.Ψ_comm, Instance.interaction _ h]
    have eq := (model x).symm b a
    change edge x b a = edge x a b at eq
    simp only [across,model,eq,show ¬a.val<b.val from h.not_gt,if_false]

theorem half_read (a b : Gv x) (u t : Fin (domain x)) :
    (model x).network.f a b u t = half x a b u t := by
  simp only [Instance.network,model,half,Fin.lt_def,Fin.ext_iff]

omit [NeZero (domain x)] in
private theorem nodeMask_iff (G : Fin g) (a : Gv x) :
    nodeMask g G a = true ↔ bucket hg a = G := by simp [nodeMask,bucket,Fin.ext_iff]

theorem W_read (G : Fin g) (z : Word) :
    (net x hg).W G z = vertexProduct x g G z * withinProduct x g G z := by
  change (∏ a : Gv x with bucket hg a = G, _) * (∏ p ∈ pairs (Gv x) with _, _) = _
  congr 1
  · unfold vertexProduct
    rw [prodL_eq, ← Fin.prod_univ_eq_prod_range, prod_filter]
    apply prod_congr rfl
    intro a _
    simp only [nodeMask_iff x hg]
    split_ifs
    · exact congrArg (unaryWeight x a) (state_decode x hg G z a)
    · rfl
  · unfold withinProduct
    rw [pairs_fin]
    simp only [pairs, filter_filter, prod_filter]
    apply prod_congr rfl
    intro p _
    by_cases hp : p.1 < p.2 ∧ bucket hg p.1 = G ∧ bucket hg p.2 = G
    · rw [if_pos hp, Instance.interaction _ hp.1]
      simp only [nodeMask_iff x hg, show p.1.val < p.2.val from hp.1,
        hp.2.1, hp.2.2, true_and, model, naming, state_decode]
      try rfl
    · have hno : ¬ (p.1.val < p.2.val ∧ bucket hg p.1 = G ∧ bucket hg p.2 = G ∧ edge x p.1 p.2 = true) :=
        fun h => hp ⟨h.1,h.2.1,h.2.2.1⟩
      simp only [if_neg hp, nodeMask_iff x hg, if_neg hno]

theorem psi_read (G H : Fin g) (hGH : G ≠ H) (z z' : Word) :
    (net x hg).Ψ G H z z' = psi x g G H z z' := by
  change (merged x hg).Ψ G H ((states x hg G).dec z) ((states x hg H).dec z') = _
  rw [Network.merge_Ψ _ _ _ _ hGH]
  unfold psi
  rw [pairs_fin,prod_filter]
  apply prod_congr rfl
  intro p _
  simp only [Bool.and_eq_true,nodeMask_iff x hg]
  split_ifs with h
  · have hne : p.1 ≠ p.2 := fun eq => hGH (h.1.symm.trans ((congrArg (bucket hg) eq).trans h.2))
    rw [interaction_read x hne,state_decode,state_decode]
  · rfl

private theorem val_min {k : ℕ} (a b : Fin k) : ((min a b : Fin k):ℕ) = min a.val b.val := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (show a.val≤b.val from h)]
  · rw [min_eq_right h,min_eq_right (show b.val≤a.val from h)]
private theorem val_max {k : ℕ} (a b : Fin k) : ((max a b : Fin k):ℕ) = max a.val b.val := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right (show a.val≤b.val from h)]
  · rw [max_eq_left h,max_eq_left (show b.val≤a.val from h)]

theorem f_read (G H : Fin g) (z t : Word) :
    (net x hg).f G H z t = side x g G H z t := by
  change (if t ∈ (labels x hg (min G H) (max G H)).D then
    (merged x hg).f G H ((states x hg G).dec z) ((labels x hg (min G H) (max G H)).dec t) else 0) = _
  unfold side
  have iff := valid_label x hg (min G H) (max G H) t
  simp only [val_min,val_max] at iff
  simp only [iff]
  split_ifs
  · change (∏ p : Gv x × Gv x with bucket hg p.1 = G ∧ bucket hg p.2 = H, _) = _
    rw [pairs_fin,prod_filter]
    apply prod_congr rfl
    intro p _
    simp only [Bool.and_eq_true,nodeMask_iff x hg]
    by_cases hc : bucket hg p.1 = G ∧ bucket hg p.2 = H
    · simp only [if_pos hc]
      rw [half_read,state_decode]
      unfold labelAt
      by_cases hh : G < H
      · simp only [if_pos hh, if_pos (show G.val < H.val from hh),label_decode,val_min,val_max]
      · simp only [if_neg hh, if_neg (show ¬G.val < H.val from hh),label_decode,val_min,val_max,Prod.swap]
    · simp only [if_neg hc]
  · rfl

/-- Only an answered query needs to agree. In particular the machine may
compute any integer on invalid queries. -/
theorem answers {q : NetQuery} {a : ℤ} (h : netOracle (net x hg) q = some a) :
    answer x g q = a := by
  rcases q with u | u | u | u
  · rcases u with ⟨i,z⟩
    simp only [netOracle] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i hi hlen
    have eq := Option.some.inj h
    change (if valid _ _ _ then _ else _) = _
    exact (ite_congr (propext (valid_node x hg ⟨i,hi⟩ z)) (fun _ => rfl) (fun _ => rfl)).trans eq
  · rcases u with ⟨i,z⟩
    simp only [netOracle] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    exact (W_read x hg _ _).symm.trans (Option.some.inj h)
  · rcases u with ⟨⟨i,j⟩,z,z'⟩
    simp only [netOracle] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i hlt hm
    exact (psi_read x hg ⟨i,hlt.1⟩ ⟨j,hlt.2⟩ (fun eq => hm.1 (congrArg Fin.val eq)) z z').symm.trans (Option.some.inj h)
  · rcases u with ⟨⟨i,j⟩,z,t⟩
    simp only [netOracle] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    exact (f_read x hg _ _ _ _).symm.trans (Option.some.inj h)

end WeightedCSP.Reader
