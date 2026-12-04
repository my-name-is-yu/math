import HafnianMatchings
namespace HafnianMod
open Finset
variable {N : ℕ} {R : Type*} [CommRing R]
def factor (e f : Edge N) : R := if cross (e,f) then -1 else 1
def bracket (K L : Finset (Edge N)) : R := ∏ e∈K, ∏ f∈L, factor e f
theorem bracket_self (K : Finset (Edge N)) : bracket K K = (sign K : R) := by
  unfold bracket sign crossings
  rw [←prod_product']
  simp [factor,Finset.prod_ite]
theorem bracket_union {K L : Finset (Edge N)} (hd : Disjoint K L) :
    (sign (K∪L) : R) = sign K * sign L * (bracket K L * bracket L K) := by
  simp only [←bracket_self,bracket,prod_union hd,prod_mul_distrib]
  ring
def inside (c : Edge N) (v : Vertex N) := c.1<v ∧ v<c.2
instance (c : Edge N) (v : Vertex N) : Decidable (inside c v) := inferInstanceAs (Decidable (_ ∧ _))
def vertexSign (c : Edge N) (v : Vertex N) : R := if inside c v then -1 else 1
set_option linter.unusedTactic false in
theorem cross_factor (c e : Edge N) (hc : c.1<c.2) (he : e.1<e.2)
    (hac : e.1≠c.1) (had : e.1≠c.2) (hbc : e.2≠c.1) (hbd : e.2≠c.2) :
    factor c e * factor e c = (vertexSign c e.1 * vertexSign c e.2 : R) := by
  simp only [factor,cross,vertexSign,inside]
  by_cases h₁ : c.1<e.1 <;> by_cases h₂ : c.1<e.2 <;> by_cases h₃ : e.1<c.2 <;> by_cases h₄ : e.2<c.2 <;>
    simp_all [lt_iff_le_and_ne] <;> first | (exfalso; omega) | (split_ifs <;> grind)

theorem prod_endpoints {S : Finset (Vertex N)} {M : Finset (Edge N)}
    (hM : M∈matchings S) (f : Vertex N→R) :
    ∏ e ∈ M,(f e.1 * f e.2) = ∏ v ∈ S,f v := by
  obtain ⟨hu,hc⟩ := (matching_iff ..).mp hM
  calc _ = ∏ e ∈ M,∏ v ∈ S, if inc v e then f v else 1 := by
             apply prod_congr rfl
             intro e he
             obtain ⟨h₁,h₂,hlt⟩ := mem_upper.mp (hu he)
             have step (v : Vertex N) : (if inc v e then f v else 1) =
                 (if v=e.1 then f v else 1)*(if v=e.2 then f v else 1) := by
               unfold inc
               split_ifs <;> grind
             simp_rw [step]
             rw [prod_mul_distrib]
             simp [h₁,h₂]
       _ = _ := by
             rw [prod_comm]
             apply prod_congr rfl
             intro v hv
             rw [←Finset.prod_filter]
             simp [hc v hv]
def compSign (K : Finset (Edge N)) (S : Finset (Vertex N)) : R :=
  ∏ c∈K,∏ v∈S,vertexSign c v
theorem bracket_complement {S : Finset (Vertex N)} {K L : Finset (Edge N)}
    (hp : Partial S K) (hl : L∈matchings (S\ends K)) :
    bracket K L * bracket L K = (compSign K (S\ends K) : R) := by
  unfold bracket compSign
  rw [prod_comm (s:=L) (t:=K),←prod_mul_distrib]
  apply prod_congr rfl
  intro c ck
  rw [←prod_mul_distrib,←prod_endpoints hl]
  apply prod_congr rfl
  intro e el
  obtain ⟨ha,hb,he⟩ := mem_upper.mp (((matching_iff ..).mp hl).1 el)
  have h₁ := (mem_sdiff.mp ha).2
  have h₂ := (mem_sdiff.mp hb).2
  obtain ⟨ca,cb⟩ := each_end ck
  exact cross_factor c e (mem_upper.mp (hp.1 ck)).2.2 he
    (fun z => h₁ (z ▸ ca)) (fun z => h₁ (z ▸ cb))
    (fun z => h₂ (z ▸ ca)) (fun z => h₂ (z ▸ cb))

def prescribed (A : Matrix (Vertex N) (Vertex N) R)
    (S : Finset (Vertex N)) (K : Finset (Edge N)) :=
  ∑ M ∈ (matchings S).filter (fun M => K⊆M),sign M * mass A M

theorem prescribed_complement (A : Matrix (Vertex N) (Vertex N) R)
    {S : Finset (Vertex N)} {K : Finset (Edge N)} (hp : Partial S K) :
    prescribed A S K = sign K * mass A K * compSign K (S\ends K) * pfOn A (S\ends K) := by
  unfold prescribed pfOn signedLayer
  simp only [empty_subset,if_true,mul_sum]
  apply Finset.sum_bij' (fun M _ => M\K) (fun L _ => K∪L)
  · intro M hm
    obtain ⟨hm,hk⟩ := mem_filter.mp hm
    exact restrict_matching hm hk
  · intro L hl
    exact mem_filter.mpr ⟨extend_matching hp hl,subset_union_left⟩
  · intro M hm
    exact union_sdiff_of_subset (mem_filter.mp hm).2
  · intro L hl
    ext e
    have hd : e∈K → e∈L → False := fun a b => disjoint_left.mp (separate hl) a b
    simp only [mem_sdiff,mem_union]
    tauto
  · intro M hm
    obtain ⟨hm,hk⟩ := mem_filter.mp hm
    let L := M\K
    have hh : K∪L=M := union_sdiff_of_subset hk
    have hl : L∈matchings (S\ends K) := restrict_matching hm hk
    have hs : (sign M : R) = sign K * sign L * compSign K (S\ends K) := by
      rw [←hh,bracket_union (separate hl),bracket_complement hp hl]
    have hm' : mass A M = mass A K * mass A L := by
      rw [←hh,mass,Finset.prod_union (separate hl)]
      rfl
    rw [hs,hm']
    change _ = _ * (sign L * mass A L)
    ring

theorem layer_complement (A : Matrix (Vertex N) (Vertex N) R) (S : Finset (Vertex N))
    (F : Finset (Collision N)) (hg : ∀ p∈F,cross p) (hp : Partial S (fixedEdges F)) :
    signedLayer A S F = sign (fixedEdges F) * mass A (fixedEdges F) *
      compSign (fixedEdges F) (S\ends (fixedEdges F)) * pfOn A (S\ends (fixedEdges F)) := by
  rw [←prescribed_complement A hp,prescribed,signedLayer,Finset.sum_filter]
  apply sum_congr rfl
  intro M _
  have hh : F⊆crossings M ↔ fixedEdges F⊆M := ⟨fun h => (layer_condition.mp h).2,fun h => layer_condition.mpr ⟨hg,h⟩⟩
  simp only [hh]
end HafnianMod
