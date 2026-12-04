import HafnianJacobi
namespace HafnianMod
open Finset
variable {N : ℕ} {R : Type*} [CommRing R]
theorem partial_matches_ends {S : Finset (Vertex N)} {K : Finset (Edge N)} (hp : Partial S K) :
    K∈matchings (ends K) := by
  apply (matching_iff ..).mpr
  exact ⟨fun e he => mem_upper.mpr ⟨(each_end he).1,(each_end he).2,(mem_upper.mp (hp.1 he)).2.2⟩,
    fun _ hv => card_inc_on hp hv⟩
theorem inside_all (c : Edge N) (hc : c.1 < c.2) :
    (∏ v : Vertex N,vertexSign c v : R) =
      -(rankSign c.1 univ * rankSign c.2 univ) := by
  have point (v : Vertex N) : vertexSign c v =
      ((if v=c.1 then (-1:R) else 1) * (pre c.1 v * pre c.2 v)) := by
    by_cases hv : v=c.1
    · subst v; simp [vertexSign,inside,pre,hc]
    · by_cases hv' : v=c.2
      · subst v; simp [vertexSign,inside,pre,hc.not_gt,hc.ne']
      · have h := congrArg (fun t : R => pre c.1 v * t) (pre_between (R:=R) c.1 c.2 v hv hv')
        rw [←mul_assoc,pre_sq,one_mul] at h
        simpa [hv,ordEdge,hc.le] using h
  simp_rw [point]
  rw [prod_mul_distrib,prod_mul_distrib]
  simp [rankSign]

theorem comp_inside {S : Finset (Vertex N)} {K : Finset (Edge N)} (hp : Partial S K) :
    (compSign K (ends K) : R)=1 := by
  have hm := partial_matches_ends hp
  have coord (c e : Edge N) (hc : c∈K) (he : e∈K) :
      vertexSign c e.1 * vertexSign c e.2 = (factor c e * factor e c : R) := by
    by_cases h : c=e
    · subst e
      simp [vertexSign,inside,factor,cross]
    · have sep {v : Vertex N} (h₁ : inc v c) (h₂ : inc v e) : False := by
        have hsub : {c,e} ⊆ K.filter (inc v) :=
          insert_subset (mem_filter.mpr ⟨hc,h₁⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨he,h₂⟩))
        have hh := (card_le_card hsub).trans (hp.2 v)
        simp [h] at hh
      exact (cross_factor c e (mem_upper.mp (hp.1 hc)).2.2 (mem_upper.mp (hp.1 he)).2.2
        (fun z => sep (Or.inl z.symm) (Or.inl rfl)) (fun z => sep (Or.inr z.symm) (Or.inl rfl))
        (fun z => sep (Or.inl z.symm) (Or.inr rfl)) (fun z => sep (Or.inr z.symm) (Or.inr rfl))).symm
  have pair (c : Edge N) (hc : c∈K) :
      (∏ v∈ends K,vertexSign c v : R) = (∏ e∈K,factor c e) * (∏ e∈K,factor e c) := by
    rw [←prod_endpoints hm,←prod_mul_distrib]
    exact prod_congr rfl fun e he => coord c e hc he
  unfold compSign
  calc _ = ∏ c∈K,((∏ e∈K,factor c e) * (∏ e∈K,factor e c) : R) := prod_congr rfl pair
       _ = (bracket K K : R) * bracket K K := by
         rw [prod_mul_distrib,prod_comm (f:=fun c e => (factor e c : R))]
         rfl
       _ = 1 := by rw [bracket_self,sign,←mul_pow]; simp

theorem endpoint_phase {S : Finset (Vertex N)} {K : Finset (Edge N)} (hp : Partial S K) :
    compSign K (univ\ends K) * ambientSign (ends K) = (-1:R)^K.card := by
  have all : (compSign K univ : R) = (-1:R)^K.card * ambientSign (ends K) := by
    unfold compSign ambientSign
    rw [←prod_endpoints (partial_matches_ends hp)]
    calc _ = ∏ c∈K,((-1:R) * (rankSign c.1 univ * rankSign c.2 univ)) :=
               prod_congr rfl fun c hc => by simpa using inside_all (R:=R) c (mem_upper.mp (hp.1 hc)).2.2
         _ = _ := by rw [prod_mul_distrib,prod_const]
  have split : (compSign K (univ\ends K) : R) * compSign K (ends K)=compSign K univ := by
    unfold compSign
    rw [←prod_mul_distrib]
    exact prod_congr rfl fun _ _ => prod_sdiff (subset_univ _)
  rw [comp_inside hp,mul_one,all] at split
  rw [split,mul_assoc,ambientSign_sq,mul_one]

theorem layer_formula (A U : Matrix (Vertex N) (Vertex N) R) (hu : U*skew A=1)
    {F : Finset (Collision N)} (hg : ∀ p∈F,cross p) (hp : Partial univ (fixedEdges F)) :
    signedLayer A univ F = let K:=fixedEdges F
      (-1:R)^K.card * sign K * mass A K * pfOn A univ * pfOn U (ends K) := by
  rw [common_host A U hu F hg hp]
  dsimp only
  rw [mul_assoc (sign _ * mass A _) (compSign _ _),endpoint_phase hp]
  ring
end HafnianMod
