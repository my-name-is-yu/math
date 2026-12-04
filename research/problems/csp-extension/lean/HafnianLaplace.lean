import HafnianComplement
namespace HafnianMod
open Finset
variable {N : ℕ} {R : Type*} [CommRing R]
def ordEdge (i j : Vertex N) : Edge N := (min i j,max i j)
def skew (A : Matrix (Vertex N) (Vertex N) R) : Matrix (Vertex N) (Vertex N) R := fun i j =>
  if i < j then A i j else if j < i then -(A j i) else 0
def pre (i v : Vertex N) : R := if v < i then -1 else 1
def rankSign (i : Vertex N) (S : Finset (Vertex N)) : R := ∏ v∈S,pre i v

theorem pre_sq (i v : Vertex N) : pre i v * pre i v = (1:R) := by
  unfold pre
  split <;> simp
theorem rankSign_sq (i : Vertex N) (S : Finset (Vertex N)) : rankSign i S * rankSign i S = (1:R) := by
  simp only [rankSign,←prod_mul_distrib,pre_sq,prod_const_one]
theorem pf_empty (A : Matrix (Vertex N) (Vertex N) R) : pfOn A ∅=1 := by
  have hu : upper (∅ : Finset (Fin N))=∅ := by simp [upper]
  have hh : matchings (∅ : Finset (Vertex N))={∅} := by
    ext M
    simp [matchings,hu,covers]
  simp [pfOn,signedLayer,hh,sign,crossings,mass]
theorem singleton_partial {S : Finset (Vertex N)} {e : Edge N} (he : e∈upper S) :
    Partial S {e} := by
  refine ⟨singleton_subset_iff.mpr he,fun v => ?_⟩
  exact (card_filter_le ..).trans (by simp)
theorem ends_ord (i j : Vertex N) : ends {ordEdge i j}={i,j} := by
  rcases le_total i j with h|h <;> simp [ends,ordEdge,h]
  ext x
  simp [or_comm]
theorem mate_count {S : Finset (Vertex N)} {M : Finset (Edge N)} {i : Vertex N}
    (hm : M∈matchings (insert i S)) (hi : i∉S) :
    (S.filter (fun j => ordEdge i j∈M)).card=1 := by
  obtain ⟨hu,hc⟩ := (matching_iff ..).mp hm
  have one := hc i (mem_insert_self ..)
  obtain ⟨e,he⟩ := card_eq_one.mp one
  have he' := mem_filter.mp (show e∈M.filter (inc i) by rw [he]; simp)
  obtain ⟨ea,eb,elt⟩ := mem_upper.mp (hu he'.1)
  have key (j : Vertex N) (hj : ordEdge i j∈M) : ordEdge i j=e := by
    have hi' : inc i (ordEdge i j) := by
      rcases le_total i j with h|h <;> simp [inc,ordEdge,h]
    exact mem_singleton.mp (he ▸ mem_filter.mpr ⟨hj,hi'⟩)
  apply card_eq_one.mpr
  obtain e₁|e₂ := he'.2
  · refine ⟨e.2,?_⟩
    ext j
    simp only [mem_filter,mem_singleton]
    constructor
    · rintro ⟨_,hj⟩
      have hh := key j hj
      by_cases h : i≤j <;> simp [ordEdge,h] at hh <;> grind [Prod.ext_iff,ordEdge]
    · rintro rfl
      have hh : i<e.2 := e₁ ▸ elt
      exact ⟨(mem_insert.mp eb).resolve_left hh.ne',by convert he'.1 using 1; simp [ordEdge,elt.le,←e₁]⟩
  · refine ⟨e.1,?_⟩
    ext j
    simp only [mem_filter,mem_singleton]
    constructor
    · rintro ⟨_,hj⟩
      have hh := key j hj
      by_cases h : i≤j <;> simp [ordEdge,h] at hh <;> grind [Prod.ext_iff,ordEdge]
    · rintro rfl
      have hh : e.1 < i := e₂ ▸ elt
      exact ⟨(mem_insert.mp ea).resolve_left hh.ne,by convert he'.1 using 1; simp [ordEdge,elt.le,←e₂]⟩

theorem pf_split (A : Matrix (Vertex N) (Vertex N) R) (S : Finset (Vertex N))
    (i : Vertex N) (hi : i∉S) :
    pfOn A (insert i S) = ∑ j∈S,prescribed A (insert i S) {ordEdge i j} := by
  unfold pfOn signedLayer prescribed
  simp only [empty_subset,if_true,sum_filter,singleton_subset_iff]
  rw [sum_comm]
  apply sum_congr rfl
  intro M hm
  rw [←sum_filter,sum_const,mate_count hm hi,one_nsmul]

theorem pre_between (i j v : Vertex N) (hi : v≠i) (hj : v≠j) :
    pre i v * vertexSign (ordEdge i j) v = (pre j v : R) := by
  rcases le_total i j with h|h <;> simp only [pre,vertexSign,inside,ordEdge,min_eq_left,min_eq_right,
    max_eq_left,max_eq_right,h] <;> split_ifs <;> grind

theorem pf_insert (A : Matrix (Vertex N) (Vertex N) R) {S : Finset (Vertex N)} {i : Vertex N}
    (hi : i∉S) : rankSign i S * pfOn A (insert i S) =
      ∑ j∈S,skew A i j * rankSign j S * pfOn A (S.erase j) := by
  rw [pf_split A S i hi,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hij : i≠j := fun h => hi (h ▸ hj)
  have edge : ordEdge i j ∈ upper (insert i S) := by
    rcases lt_or_gt_of_ne hij with h|h <;> simp [mem_upper,ordEdge,h.le,h,hj]
  have del : insert i S \ ends {ordEdge i j} = S.erase j := by
    rw [ends_ord]
    ext v
    simp only [mem_sdiff,mem_insert,mem_singleton,mem_erase]
    grind
  rw [prescribed_complement A (singleton_partial edge),del]
  have sign1 : (sign {ordEdge i j} : R)=1 := by
    have hz (e : Edge N) : ¬cross (e,e) := by simp [cross]
    simp [sign,crossings,Finset.filter_singleton,hz]
  have mulpre : (∏ v∈S.erase j,pre i v) * (∏ v∈S.erase j,vertexSign (ordEdge i j) v) =
      (∏ v∈S.erase j,pre j v : R) := by
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro v hv
    exact pre_between i j v (fun h => hi (h ▸ (mem_erase.mp hv).2)) (mem_erase.mp hv).1
  have splitpre (a : Vertex N) : rankSign a S = (pre a j * ∏ v∈S.erase j,pre a v : R) :=
    (mul_prod_erase S _ hj).symm
  simp only [sign1,one_mul,mass,prod_singleton,compSign,splitpre]
  have orient : pre i j * A (ordEdge i j).1 (ordEdge i j).2 = skew A i j * pre j j := by
    rcases lt_or_gt_of_ne hij with h|h <;> simp [pre,skew,ordEdge,h,h.not_gt,h.le]
  linear_combination (norm := ring_nf)
    ((A (ordEdge i j).1 (ordEdge i j).2 * pre i j) * pfOn A (S.erase j)) * mulpre +
    ((∏ v∈S.erase j,pre j v)*pfOn A (S.erase j)) * orient
end HafnianMod
