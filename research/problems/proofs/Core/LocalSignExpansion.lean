import Core.LocalSignMatching
import Core.LocalSignBlocks
set_option backward.isDefEq.respectTransparency false
namespace LocalSignMatching
open Finset Equiv
noncomputable section
variable {n : ℕ}
abbrev Term (n : ℕ) := ℤ × List (E n)
def attach (a j : Fin n) (s : Finset (Fin n)) (t : Term n) : Term n :=
  (pref s id j*t.1,(a,j)::t.2)
def terms : ℕ → Finset (Fin n) → List (Term n)
  | 0,_ => [(1,[])]
  | l+1,s =>
    if h:s.Nonempty then
      let a := s.min' h
      let u := s.erase a
      terms l u ++ u.toList.flatMap (fun j => (terms l (u.erase j)).map (attach a j u))
    else [(1,[])]
def ind (σ : P n) (e : E n) : ℤ := if σ e.2<σ e.1 then 1 else 0
def value (σ : P n) (t : Term n) : ℤ :=
  t.1*(-2:ℤ)^t.2.length*(t.2.map (ind σ)).prod
def endpoints (es : List (E n)) : List (Fin n) := es.flatMap (fun p => [p.1,p.2])
private theorem map_flat {α β : Type*} (s : List α) (g : α → List β) (f : β → ℤ) :
    ((s.flatMap g).map f).sum=(s.map (fun a => ((g a).map f).sum)).sum := by
  induction s with | nil => rfl | cons a s ih => simp [ih]
private theorem attach_value (σ : P n) (a j : Fin n) (s : Finset (Fin n)) (t : Term n) :
    value σ (attach a j s t)=(if σ j<σ a then -2 else 0)*pref s id j*value σ t := by
  simp [attach,value,pow_succ,ind]; split <;> ring
private theorem local_sum (l : ℕ) (s : Finset (Fin n)) (σ : P n) (hs : s.card≤l) :
    ((terms l s).map (value σ)).sum=restricted s σ := by
  induction l generalizing s with
  | zero =>
    have := Finset.card_eq_zero.mp (by omega : s.card=0)
    subst s; simp [terms,value,restricted]
  | succ l ih =>
    by_cases ne : s.Nonempty
    · let a := s.min' ne
      let t := s.erase a
      have am : a∈s := min'_mem s ne
      have na : a∉t := notMem_erase a s
      have eqn : insert a t=s := insert_erase am
      have small : t.card ≤ l := by have := card_erase_lt_of_mem am; dsimp [t]; omega
      have least (j) (hj : j∈t) : a<j := lt_of_le_of_ne (min'_le s j (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm
      have step := matching_step t σ na least
      rw [eqn] at step
      rw [step,terms,dif_pos ne]
      change ((terms l t ++ t.toList.flatMap _).map _).sum=_
      rw [List.map_append,List.sum_append,ih _ small,map_flat,sum_map_toList]
      congr 1
      apply sum_congr rfl; intro j hj
      simp only [List.map_map,Function.comp_def,attach_value,List.sum_map_mul_left]
      rw [ih _ ((card_le_card (erase_subset ..)).trans small)]
    · have := not_nonempty_iff_eq_empty.mp ne
      subst s; simp [terms,value,restricted]

theorem sign_expansion (σ : P n) :
    (σ.sign:ℤ)=((terms n univ).map (value σ)).sum :=
  (restricted_full σ).symm.trans (local_sum n univ σ (by simp)).symm

/-- Endpoints are genuinely distinct, and every edge is increasingly oriented. -/
theorem terms_matching (l : ℕ) (s : Finset (Fin n)) (t : Term n) (ht : t∈terms l s) :
    (endpoints t.2).Nodup ∧ (∀ i∈endpoints t.2,i∈s) ∧ (∀ e∈t.2,e.1<e.2) := by
  induction l generalizing s t with
  | zero => simp [terms] at ht; subst t; simp [endpoints]
  | succ l ih =>
    by_cases ne : s.Nonempty
    · let a := s.min' ne
      let u := s.erase a
      have am : a∈s := min'_mem s ne
      rw [terms,dif_pos ne] at ht
      rcases List.mem_append.mp ht with old|added
      · obtain ⟨nd,hv,he⟩ := ih u t old
        exact ⟨nd,fun i hi => (mem_erase.mp (hv i hi)).2,he⟩
      · obtain ⟨j,hj,mem⟩ := List.mem_flatMap.mp added
        have ju : j∈u := mem_toList.mp hj
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
        obtain ⟨nd,hv,he⟩ := ih (u.erase j) z hz
        have ja := (mem_erase.mp ju).1
        have na : a∉endpoints z.2 := fun h => (mem_erase.mp ((mem_erase.mp (hv _ h)).2)).1 rfl
        have nj : j∉endpoints z.2 := fun h => (mem_erase.mp (hv _ h)).1 rfl
        change (a::j::endpoints z.2).Nodup ∧ _ ∧ _
        refine ⟨by simp [ja.symm,na,nj,nd],?_,?_⟩
        · intro i hi; change i∈a::j::endpoints z.2 at hi
          rcases List.mem_cons.mp hi with rfl|hi
          · exact am
          rcases List.mem_cons.mp hi with rfl|hi
          · exact (mem_erase.mp ju).2
          · exact (mem_erase.mp (mem_erase.mp (hv _ hi)).2).2
        · intro e hm; change e∈(a,j)::z.2 at hm
          rcases List.mem_cons.mp hm with rfl|hm
          · exact lt_of_le_of_ne (min'_le s j (mem_erase.mp ju).2) ja.symm
          · exact he e hm
    · simp [terms,ne] at ht; subst t; simp [endpoints]

theorem endpoint_count (es : List (E n)) : (endpoints es).length=2*es.length := by
  induction es with | nil => rfl | cons a es ih => change (endpoints es).length+1+1=2*(es.length+1); rw [ih]; omega

theorem half_layers (t : Term n) (ht : t∈terms n univ) : 2*t.2.length≤n := by
  have z := (terms_matching n univ t ht).1.length_le_card
  simpa [endpoint_count] using z

private theorem sum_get {α : Type*} (s : List α) (f : α → ℤ) :
    ∑ i : Fin s.length,f (s.get i)=(s.map f).sum := by
  rw [←List.sum_ofFn]; change (List.ofFn (f ∘ s.get)).sum=_
  rw [←List.map_ofFn,List.ofFn_get]

def selected (es : List (E n)) (σ : P n) : ℤ := (es.map (ind σ)).prod
def pinnedDet (A : Matrix (Fin n) (Fin n) ℤ) (es : List (E n)) : ℤ :=
  ∑ σ:P n, selected es σ * (σ.sign:ℤ) * ∏ i,A (σ i) i

theorem permanent_exact (A : Matrix (Fin n) (Fin n) ℤ) :
    A.permanent=∑ j : Fin (terms n univ).length,
      let t := (terms n univ).get j
      t.1*(-2:ℤ)^t.2.length*pinnedDet A t.2 := by
  classical
  rw [Matrix.permanent]
  simp only [pinnedDet,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro σ _
  have sq : (σ.sign:ℤ)*(σ.sign:ℤ)=1 := by rcases Int.units_eq_one_or σ.sign with h|h <;> simp [h]
  have z (t : Term n) : t.1*(-2:ℤ)^t.2.length*(selected t.2 σ*(σ.sign:ℤ)*∏ i,A (σ i) i)=
    value σ t*((σ.sign:ℤ)*∏ i,A (σ i) i) := by unfold selected value; ring
  simp_rw [z]
  rw [←Finset.sum_mul,sum_get,←sign_expansion,←mul_assoc,sq,one_mul]

private theorem selected_congr (es : List (E n)) (p q : P n)
    (h : ∀ x∈endpoints es,p x=q x) : selected es p=selected es q := by
  unfold selected
  congr 1; apply List.map_congr_left; intro e he
  have a := h e.1 (List.mem_flatMap.mpr ⟨e,he,by simp⟩)
  have b := h e.2 (List.mem_flatMap.mpr ⟨e,he,by simp⟩)
  simp [ind,a,b]

/-- Truncation gives actual unrestricted local functions in the integer lattice model. -/
theorem local_lower (n d r : ℕ) (rows : 2*d≤r) :
    LocalSign.HasApprox (Fin n) r (d+1) := by
  classical
  let ts : List (Term n) := terms n univ
  let term (j : Fin ts.length) := ts.get j
  let S (j : Fin ts.length) := if (term j).2.length≤d then (endpoints (term j).2).toFinset else ∅
  let g (j : Fin ts.length) (p : P n) := if (term j).2.length≤d then value p (term j) else 0
  refine ⟨Fin ts.length,inferInstance,S,g,?_,?_,?_⟩
  · intro j; dsimp only [S]; split_ifs with h
    · exact ((List.toFinset_card_le _).trans (by rw [endpoint_count]; omega))
    · simp
  · intro j p q h; dsimp only [g]; split_ifs with le
    · have c := selected_congr (term j).2 p q (fun x hx => h x (by simpa [S,le] using hx))
      change _ * selected _ p = _ * selected _ q; rw [c]
    · rfl
  · intro p
    rw [show LocalSign.signZ p=((p.sign:ℤ)) from rfl,sign_expansion,←sum_get,←sum_sub_distrib]
    apply dvd_sum; intro j _
    by_cases h : (term j).2.length≤d
    · change _ ∣ value p (term j)-g j p
      simp [g,h]
    · have pw : (2:ℤ)^(d+1) ∣ (-2:ℤ)^(term j).2.length := by
        rw [show (-2:ℤ)=2*(-1) by decide,mul_pow]
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
      change _ ∣ value p (term j)-g j p
      simpa [value,g,h] using dvd_mul_of_dvd_left (dvd_mul_of_dvd_right pw (term j).1) (((term j).2.map (ind p)).prod)

#print axioms local_lower
#print axioms sign_expansion
#print axioms terms_matching
#print axioms permanent_exact
end
end LocalSignMatching
