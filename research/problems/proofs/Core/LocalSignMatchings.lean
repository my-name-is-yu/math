import Core.LocalSignCoefficient
set_option backward.isDefEq.respectTransparency false
namespace LocalSignMatching
open Finset Equiv
noncomputable section
variable {n : ℕ}
/-- Canonical enumeration of the unordered partial matchings. Each edge is
oriented increasingly and the list is sorted by its first endpoint. -/
def Valid (s : Finset (Fin n)) (es : List (E n)) : Prop :=
  (endpoints es).Nodup ∧ (∀ i∈endpoints es,i∈s) ∧
  (∀ e∈es,e.1<e.2) ∧ es.Pairwise (fun e f => e.1<f.1)
def edges (l : ℕ) (s : Finset (Fin n)) : List (List (E n)) := (terms l s).map Prod.snd

private theorem split_edges (l : ℕ) (s : Finset (Fin n)) (ne : s.Nonempty) :
    edges (l+1) s=
      let a := s.min' ne
      let u := s.erase a
      edges l u ++ u.toList.flatMap (fun j => (edges l (u.erase j)).map ((a,j)::·)) := by
  simp only [edges,terms,dif_pos ne,List.map_append,List.map_flatMap,List.map_map,Function.comp_def,attach]

theorem edges_nodup (l : ℕ) (s : Finset (Fin n)) : (edges l s).Nodup := by
  induction l generalizing s with
  | zero => simp [edges,terms]
  | succ l ih =>
    by_cases ne : s.Nonempty
    · let a := s.min' ne
      let u := s.erase a
      rw [split_edges l s ne]
      change (edges l u ++ u.toList.flatMap _).Nodup
      apply List.nodup_append.mpr
      refine ⟨ih _, List.nodup_flatMap.mpr ⟨?_,?_⟩,?_⟩
      · intro j hj
        exact (ih _).map List.cons_injective
      · apply u.nodup_toList.imp
        intro j k jk z zj zk
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp zj
        obtain ⟨y,hy,eq⟩ := List.mem_map.mp zk
        exact jk (congrArg Prod.snd (List.cons.inj eq).1).symm
      · intro x hx y hy eq; subst y
        obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp hy
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
        obtain ⟨t,ht,he⟩ := List.mem_map.mp hx
        have h := (terms_matching l u t ht).2.1 a (by rw [he]; simp [endpoints,a])
        exact (mem_erase.mp h).1 rfl
    · simp [edges,terms,ne]

theorem mem_edges {l : ℕ} {s : Finset (Fin n)} (hs : s.card≤l) (es : List (E n)) :
    es∈edges l s ↔ Valid s es := by
  constructor
  · intro he; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
    have h := terms_matching l s t ht
    exact ⟨h.1,h.2.1,h.2.2,sorted_edges l s t ht⟩
  · induction l generalizing s es with
    | zero =>
      have eq : s=∅ := card_eq_zero.mp (by omega)
      subst s
      intro val; cases es with
      | nil => simp [edges,terms]
      | cons e xs => have := val.2.1 e.1 (by simp [endpoints]); simp at this
    | succ l ih =>
      intro val
      by_cases ne : s.Nonempty
      · let a := s.min' ne
        let u := s.erase a
        have am : a∈s := min'_mem s ne
        have sc : u.card≤l := by have := card_erase_lt_of_mem am; dsimp [u]; omega
        rw [split_edges l s ne]
        apply List.mem_append.mpr
        by_cases absent : a∉endpoints es
        · left; apply ih sc
          exact ⟨val.1,fun p hp => mem_erase.mpr ⟨fun eq => absent (eq ▸ hp),val.2.1 _ hp⟩,val.2.2⟩
        · right; push Not at absent
          cases es with
          | nil => simp [endpoints] at absent
          | cons e xs =>
            have sup (f : E n) (hf : f∈e::xs) : f.1∈s :=
              val.2.1 _ (List.mem_flatMap.mpr ⟨f,hf,by simp⟩)
            have pa := List.pairwise_cons.mp val.2.2.2
            have ea : e.1=a := by
              apply le_antisymm _ (min'_le s e.1 (sup e (by simp)))
              obtain ⟨f,hf,mem⟩ := List.mem_flatMap.mp absent
              have ef : e.1≤f.1 := by
                rcases List.mem_cons.mp hf with rfl|hx
                · rfl
                · exact (pa.1 f hx).le
              simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
              rcases mem with eq|eq
              · exact ef.trans_eq eq.symm
              · exact (ef.trans (val.2.2.1 f hf).le).trans_eq eq.symm
            let j := e.2
            have aj : a<j := ea ▸ (val.2.2.1 e (by simp))
            have ju : j∈u := mem_erase.mpr ⟨aj.ne',val.2.1 _ (by simp [endpoints,j])⟩
            apply List.mem_flatMap.mpr
            refine ⟨j,mem_toList.mpr ju,List.mem_map.mpr ⟨xs,?_,by change (a,j)::xs=e::xs; rw [←ea]⟩⟩
            apply ih ((card_le_card (erase_subset j u)).trans sc)
            have nd : (e.1::e.2::endpoints xs).Nodup := val.1
            obtain ⟨n1,rest⟩ := List.nodup_cons.mp nd
            obtain ⟨n2,nd'⟩ := List.nodup_cons.mp rest
            refine ⟨nd',?_,fun f hf => val.2.2.1 f (by simp [hf]),pa.2⟩
            intro p hp
            have ne1 : p≠a := by intro z; apply n1; exact List.mem_cons_of_mem _ ((z.trans ea.symm) ▸ hp)
            have ne2 : p≠j := by intro z; apply n2; simpa [z,j] using hp
            exact mem_erase.mpr ⟨ne2,mem_erase.mpr ⟨ne1,val.2.1 p (by change p∈e.1::e.2::endpoints xs; simp [hp])⟩⟩
      · have eq := not_nonempty_iff_eq_empty.mp ne; subst s
        cases es with
        | nil => simp [edges,terms]
        | cons e xs => have := val.2.1 e.1 (by simp [endpoints]); simp at this

def allMatchings (n : ℕ) : Finset (List (E n)) := (edges n univ).toFinset
theorem mem_all (es : List (E n)) : es∈allMatchings n ↔ Valid univ es := by
  simp only [allMatchings,List.mem_toFinset]; exact mem_edges (by simp) es
private theorem matching_sum (F : List (E n) → ℤ) :
    ∑ es ∈ allMatchings n,F es=((terms n univ).map (fun t => F t.2)).sum := by
  rw [allMatchings,List.sum_toFinset _ (edges_nodup ..)]
  simp [edges,Function.comp_def]

theorem sign_matchings (σ : P n) :
    (σ.sign:ℤ)=∑ es ∈ allMatchings n,(-2:ℤ)^es.length*epsilon univ es*selected es σ := by
  rw [sign_expansion,matching_sum]
  congr 1; apply List.map_congr_left
  intro t ht
  unfold value selected
  rw [coefficient _ _ _ ht]
  ring

theorem permanent_matchings (A : Matrix (Fin n) (Fin n) ℤ) :
    A.permanent=∑ es ∈ allMatchings n,(-2:ℤ)^es.length*epsilon univ es*
      ∑ σ:P n,selected es σ*(σ.sign:ℤ)*∏ i,A i (σ i) := by
  rw [permanent_rows,matching_sum,←List.sum_ofFn]
  let F (t : Term n) := t.1*(-2:ℤ)^t.2.length*
      ∑ σ:P n,selected t.2 σ*(σ.sign:ℤ)*∏ i,A i (σ i)
  change (List.ofFn (F ∘ (terms n univ).get)).sum=_
  rw [←List.map_ofFn,List.ofFn_get]
  congr 1; apply List.map_congr_left; intro t ht
  dsimp only [F]; rw [coefficient _ _ _ ht]; ring

/-- The same identity holds as a polynomial identity, including over Z/(2^K). -/
theorem permanent_ring {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    A.permanent=∑ es ∈ allMatchings n,(-2:R)^es.length*(epsilon univ es:R)*
      ∑ σ:P n,(selected es σ:R)*((σ.sign:ℤ):R)*∏ i,A i (σ i) := by
  classical
  have h (σ : P n) : ((σ.sign:ℤ):R)=∑ es ∈ allMatchings n,
      (-2:R)^es.length*(epsilon univ es:R)*(selected es σ:R) := by
    exact_mod_cast congrArg (Int.castRingHom R) (sign_matchings σ)
  have sq (σ : P n) : ((σ.sign:ℤ):R)*((σ.sign:ℤ):R)=1 := by
    rcases Int.units_eq_one_or σ.sign with hh|hh <;> simp [hh]
  rw [←Matrix.permanent_transpose A,Matrix.permanent]
  simp only [Matrix.transpose_apply,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro σ _
  have term (es : List (E n)) :
      (-2:R)^es.length*(epsilon univ es:R)*((selected es σ:R)*((σ.sign:ℤ):R)*∏ i,A i (σ i))=
        ((-2:R)^es.length*(epsilon univ es:R)*(selected es σ:R))*(((σ.sign:ℤ):R)*∏ i,A i (σ i)) := by ring
  simp_rw [term]; rw [←Finset.sum_mul,←h,←mul_assoc,sq,one_mul]

/-- Direct truncation in any commutative ring in which 2^K vanishes. -/
theorem permanent_truncated_matchings {R : Type*} [CommRing R] (K : ℕ) (z : (2:R)^K=0)
    (A : Matrix (Fin n) (Fin n) R) :
    A.permanent=∑ es ∈ (allMatchings n).filter (fun es => es.length<K),
      (-2:R)^es.length*(epsilon univ es:R)*
        ∑ σ:P n,(selected es σ:R)*((σ.sign:ℤ):R)*∏ i,A i (σ i) := by
  rw [permanent_ring A,Finset.sum_filter]
  apply sum_congr rfl; intro es _
  by_cases short : es.length<K
  · simp [short]
  · have long : K≤es.length := by omega
    have van : (-2:R)^es.length=0 := by
      rw [show (-2:R)=(-1)*2 by ring,mul_pow,show es.length=K+(es.length-K) by omega,pow_add (2:R),z]
      simp
    simp [short,van]

#print axioms permanent_ring
#print axioms permanent_truncated_matchings
#print axioms mem_all
#print axioms sign_matchings
#print axioms permanent_matchings
end
end LocalSignMatching
