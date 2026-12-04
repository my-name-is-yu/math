import Core.Av321Atlas
import Core.Av321Factors
import Core.Av321PathSum
namespace Av321Compiler
open Finset Equiv AvoidanceClasses
open Classical
noncomputable section
variable {R : Type*} [CommRing R]
abbrev BMask (w : ℕ) := ↥(range w).powerset

def mass (w : ℕ) : (p : List (Op R)) → Mask → (Fin p.length → BMask w) → (Mask → R) → R
  | [],s,_,f => f s
  | g::gs,s,v,f => minor g s (v 0).val * mass w gs (v 0).val (fun i => v i.succ) f

theorem paths_unroll (w : ℕ) (p : List (Op R)) (f : Mask → R) (s : Mask) :
    paths w p f s = ∑ v : Fin p.length → BMask w, mass w p s v f := by
  induction p generalizing s with
  | nil => simp [mass,paths]
  | cons g gs ih =>
    change (∑ t∈(range w).powerset,minor g s t*paths w gs f t)=_
    simp only [List.length_cons] at *
    rw [←(Fin.consEquiv (fun _ : Fin (gs.length+1) => BMask w)).sum_comp,Fintype.sum_prod_type]
    rw [sum_subtype _ (fun _ => Iff.rfl) (fun t => minor g s t*paths w gs f t)]
    apply sum_congr rfl; intro t _
    rw [ih, mul_sum]
    apply sum_congr rfl; intro v _
    simp [mass,Fin.consEquiv]

/-- Multiplicative weight on a conserved sequence with the stated two endpoints. -/
lemma mass_prod (w : ℕ) (p : List (Op R)) (s e : Mask) (v : Fin p.length → BMask w)
    (a : Fin p.length → Mask)
    (first : ∀ t : Fin p.length, t.val=0 → a t=s)
    (next : ∀ t u : Fin p.length, t.val+1=u.val → (v t).val=a u)
    (last : ∀ t : Fin p.length, t.val+1=p.length → (v t).val=e)
    (empty : p=[] → s=e) :
    mass w p s v (delta e) = ∏ t : Fin p.length, minor p[t.val] (a t) (v t).val := by
  induction p generalizing s e with
  | nil => simp [mass,delta,empty rfl]
  | cons g gs ih =>
    simp only [List.length_cons] at *
    rw [Fin.prod_univ_succ]
    change minor g s (v 0).val * mass w gs _ _ _ = minor g (a 0) (v 0).val * _
    rw [first 0 rfl]
    congr 1
    apply ih (a:=fun i => a i.succ)
    · intro t ht; exact (next 0 t.succ (by change 0+1=t.val+1; omega)).symm
    · intro t u h; apply next; change (t.val+1)+1=u.val+1; omega
    · intro t h; apply last; change (t.val+1)+1=gs.length+1; omega
    · intro h; apply last 0; simp [h]

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
abbrev History := Fin (timeCount A) → BMask (width n)

def history (F : Flow A) : History A := fun t =>
  ⟨outs A F t,mem_powerset.mpr (fun _ h => mem_range.mpr ((outs_mem ..).mp h).choose)⟩

theorem history_injective [Nontrivial R] : Function.Injective (history A) := by
  intro F H eq
  have sub (F H : Flow A) (eq : history A F=history A H) : F.rows⊆H.rows := by
    intro r hr; obtain ⟨t,i,_,hi,_⟩ := row_decode A F ⟨r,hr⟩
    have h : i.val∈outs A F t := (outs_mem ..).mpr ⟨i.isLt,hi ▸ hr⟩
    have same := congrArg Subtype.val (congrFun eq t)
    change outs A F t=outs A H t at same
    change r=ri A t i at hi; rw [same] at h; rw [hi]; exact ((outs_mem ..).mp h).choose_spec
  have same := Subset.antisymm (sub F H eq) (sub H F eq.symm)
  apply (flow_equiv A).injective
  apply Subtype.ext
  apply localRows_unique A (F.mem_placements A) (H.mem_placements A)
  rwa [F.localRows_eq,H.localRows_eq]

def score (v : History A) : R := mass (width n) (program A) (home n n) v (delta (home n n))

theorem score_history (F : Flow A) : score A (history A F) = globalWeight A (F.placement A) := by
  rw [flow_factors]
  exact mass_prod _ _ _ _ _ _ (first_cut A F) (cut_conservation A F) (last_cut A F) (fun _ => rfl)

theorem target_of_coverage
    (coverage : ∀ v : History A, score A v ≠ 0 → ∃ F : Flow A, history A F=v) : Target A := by
  apply target_of_per
  nontriviality R
  rw [←path_sum_exact,paths_unroll,per_flow]
  change (∑ v : History A,score A v)=_
  have inj := history_injective A
  symm
  calc
    _ = ∑ F : Flow A,score A (history A F) := by
      apply sum_congr rfl; intro F _; rw [score_history,F.weight_eq]
    _ = _ := by
      rw [←Finset.sum_image (f:=score A) (g:=history A) (s:=Finset.univ) (fun x _ y _ h => inj h)]
      apply sum_subset (subset_univ _)
      intro v _ hv; by_contra nz
      obtain ⟨F,rfl⟩ := coverage v nz
      exact hv (mem_image_of_mem _ (mem_univ _))
end
end Av321Compiler
