import HafnianHost
namespace HafnianMod
open Finset Matrix
variable {N : ℕ} {R : Type*} [CommRing R]
def refEdges (N : ℕ) := (upper (univ : Finset (Vertex N))).filter fun e => e.2=e.1.rev
theorem mem_ref (e : Edge N) : e∈refEdges N ↔ e.1 < e.2 ∧ e.2=e.1.rev := by
  simp [refEdges,mem_upper]
theorem ref_perfect (even : Even N) : refEdges N∈matchings univ := by
  apply (matching_iff ..).mpr
  refine ⟨filter_subset ..,fun v _ => ?_⟩
  have same : (refEdges N).filter (inc v)={ordEdge v v.rev} := by
    ext e
    rcases e with ⟨i,j⟩
    simp only [mem_filter,mem_ref,inc,mem_singleton,ordEdge,Prod.mk.injEq]
    rcases lt_or_gt_of_ne (rev_ne even v) with h|h <;>
      simp [h.le] <;> grind [Fin.rev_rev]
  simp [same]
theorem pf_base (even : Even N) : pfOn (baseMat N : Matrix (Fin N) (Fin N) R) univ=1 := by
  have nc : crossings (refEdges N)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨⟨h₁,h₂⟩,h⟩ := (show (p.1∈refEdges N ∧ p.2∈refEdges N) ∧ cross p from by simpa [crossings] using hp)
    obtain ⟨_,a⟩ := (mem_ref _).mp h₁
    obtain ⟨_,b⟩ := (mem_ref _).mp h₂
    obtain ⟨u,_,w⟩ := h
    rw [a,b,Fin.rev_lt_rev] at w
    exact u.not_gt w
  have hmass : mass (baseMat N : Matrix (Fin N) (Fin N) R) (refEdges N)=1 :=
    prod_eq_one (fun e he => if_pos ((mem_ref _).mp he).2)
  unfold pfOn signedLayer
  simp only [empty_subset,if_true]
  rw [sum_eq_single (refEdges N),hmass,sign,nc]
  · simp
  · intro M hm ne
    have hcard := twice_card_matching hm
    have hcard' := twice_card_matching (ref_perfect even)
    have notSub : ¬ M⊆refEdges N := fun sub => ne (eq_of_subset_of_card_le sub (by omega))
    obtain ⟨e,he,hn⟩ := not_subset.mp notSub
    have h : e.2≠e.1.rev := fun h => hn ((mem_ref _).mpr ⟨(mem_upper.mp (((matching_iff ..).mp hm).1 he)).2.2,h⟩)
    have zero : mass (baseMat N : Matrix (Fin N) (Fin N) R) M=0 := prod_eq_zero he (if_neg h)
    rw [zero,mul_zero]
  · exact fun h => False.elim (h (ref_perfect even))

def ptr (e : Edge N) := e.1.val*N+e.2.val
theorem ptr_inj : Function.Injective (ptr (N:=N)) := by
  rintro ⟨i,j⟩ ⟨a,b⟩ h
  change i.val*N+j.val=a.val*N+b.val at h
  have hh := congrArg (fun x => x%N) h
  simp [Nat.add_mod,Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt b.isLt] at hh
  have hb : j=b := Fin.ext hh
  subst b
  have ha : i=a := Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0<N) (by omega : i.val*N=a.val*N))
  simp [ha]
def slice (A : Matrix (Fin N) (Fin N) R) (t : ℕ) : Matrix (Fin N) (Fin N) R :=
  fun i j => if ptr (i,j)<t then A i j else 0
theorem pf_congr {A B : Matrix (Fin N) (Fin N) R} {S : Finset (Vertex N)}
    (h : ∀ i j,i<j → A i j=B i j) : pfOn A S=pfOn B S := by
  unfold pfOn signedLayer
  simp only [empty_subset,if_true]
  apply sum_congr rfl
  intro M hm
  congr 1
  apply prod_congr rfl
  intro e he
  exact h _ _ (mem_upper.mp (((matching_iff ..).mp hm).1 he)).2.2
def piv (A : Matrix (Fin N) (Fin N) R) (z : R) (h : ℕ) (t : Fin (N*N)) : R :=
  let e := (finProdFinEquiv (m:=N) (n:=N)).symm t
  if e.1 < e.2 then 1-z*A e.1 e.2 *inverse (slice A t.val) z h e.1 e.2 else 1
theorem key_val (t : Fin (N*N)) :
    ptr (finProdFinEquiv.symm t : Edge N)=t.val := by
  let e : Edge N := finProdFinEquiv.symm t
  have hh := congrArg Fin.val (finProdFinEquiv.apply_symm_apply t)
  change e.2.val+N*e.1.val=t.val at hh
  change e.1.val*N+e.2.val=_
  rw [←hh]
  ring
theorem piv_step (even : Even N) (A : Matrix (Fin N) (Fin N) R) {z : R} {h : ℕ} (hz : z^h=0)
    (t : Fin (N*N)) :
    pfOn (shifted (slice A (t.val+1)) z) univ = pfOn (shifted (slice A t.val) z) univ * piv A z h t := by
  let e : Edge N := finProdFinEquiv.symm t
  have ev : ptr e=t.val := key_val t
  have delta : shifted (slice A (t.val+1)) z = alter (shifted (slice A t.val) z) e (z*A e.1 e.2) := by
    ext i j
    change _ + z*(if ptr (i,j)<t.val+1 then A i j else 0) = (_ + z*(if ptr (i,j)<t.val then A i j else 0)) + if (i,j)=e then _ else 0
    by_cases eq : (i,j)=e
    · simp [eq,ev,←congrArg Prod.fst eq,←congrArg Prod.snd eq]
    · have hh : ptr (i,j)≠t.val := fun he => eq (ptr_inj (he.trans ev.symm))
      have same : ptr (i,j)<t.val+1 ↔ ptr (i,j)<t.val := by omega
      simp [eq,same]
  rw [delta]
  by_cases he : e.1 < e.2
  · change _ = _ * (if e.1 < e.2 then _ else _)
    rw [if_pos he,update_pf _ _ (inverse_shifted even _ hz) _ he]
  · change _ = _ * (if e.1 < e.2 then _ else _)
    rw [if_neg he,mul_one]
    apply pf_congr
    intro i j hij
    have ne : (i,j)≠e := fun z => he (z ▸ hij)
    simp [alter,ne]

theorem pf_pivots (even : Even N) (A : Matrix (Fin N) (Fin N) R) {z : R} {h : ℕ} (hz : z^h=0) :
    pfOn (shifted A z) univ = ∏ t : Fin (N*N),piv A z h t := by
  let q (t : ℕ) := if ht : t<N*N then piv A z h ⟨t,ht⟩ else 1
  have partialProd (m : ℕ) (hm : m≤N*N) :
      pfOn (shifted (slice A m) z) univ = ∏ t∈range m,q t := by
    induction m with
    | zero =>
      have s0 : shifted (slice A 0) z=baseMat N := by ext; simp [shifted,slice]
      simp [s0,pf_base even]
    | succ m ih =>
      have lt : m<N*N := by omega
      rw [piv_step even A hz (⟨m,lt⟩ : Fin (N*N)),prod_range_succ,ih (by omega)]
      simp [q,lt]
  have finalSlice : slice A (N*N)=A := by
    ext i j
    have hh := key_val (finProdFinEquiv (i,j))
    rw [Equiv.symm_apply_apply] at hh
    exact if_pos (hh ▸ (finProdFinEquiv (i,j)).isLt)
  have result := partialProd (N*N) le_rfl
  rw [finalSlice,←Fin.prod_univ_eq_prod_range q] at result
  simpa [q] using result
end HafnianMod
