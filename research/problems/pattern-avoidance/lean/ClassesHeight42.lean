import ClassesBox39
import ClassesLocal42
import Mathlib.Data.List.NodupEquivFin
namespace PermanentMod.Cycle42
open Equiv Frame41 Classes39
private theorem subsequence {q : List ℕ} {bound d : ℕ} (h : Box.below bound d q=true) :
    ∃ l : List ℕ,l.Sublist q ∧ l.length=d ∧ l.Pairwise (·>·) ∧ ∀ x∈l,x<bound := by
  induction q generalizing bound d with
  | nil =>
    cases d with
    | zero => exact ⟨[],.refl _,rfl,.nil,by simp⟩
    | succ d => simp [Box.below] at h
  | cons a q ih =>
    cases d with
    | zero => exact ⟨[],List.nil_sublist _,rfl,.nil,by simp⟩
    | succ d =>
      simp only [Box.below,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
      rcases h with ⟨ab,h⟩|h
      · obtain ⟨l,sub,len,dec,bd⟩ := ih h
        refine ⟨a::l,sub.cons_cons _,by simp [len],List.pairwise_cons.mpr ⟨bd,dec⟩,?_⟩
        intro x hx; rcases List.mem_cons.mp hx with rfl|hx
        · exact ab
        · exact (bd x hx).trans ab
      · obtain ⟨l,sub,len,dec,bd⟩ := ih h
        exact ⟨l,sub.cons _,len,dec,bd⟩

theorem below_sequence {q : List ℕ} {n b d} {f : Fin n→ℕ}
    (sub : q.Sublist (List.ofFn f)) (h : Box.below b d q=true) : Decreases f d := by
  obtain ⟨l,sl,len,down,_⟩ := subsequence h
  subst d
  obtain ⟨u,eq⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp (sl.trans sub)
  let pick (i : Fin l.length) : Fin n := Fin.cast (List.length_ofFn) (u i)
  have strict : StrictMono pick := fun _ _ ij => u.strictMono ij
  refine ⟨pick,strict,?_⟩
  intro a b ab
  have da := List.pairwise_iff_getElem.mp down a.val b.val a.isLt b.isLt ab
  have at' (i : Fin l.length) : l[i.val]=f (pick i) := by
    change l.get i=f (pick i); rw [eq,List.get_ofFn]
  change f (pick b)<f (pick a); rw [←at',←at']; exact da

def high (q : List ℕ) := Box.below 10 4 q || Box.below 11 4 (q.map (10-·))

theorem high_sub {k} {τ : Perm (Fin k)} {q : List ℕ} (sub : q.Sublist (Cert.word τ)) (h : high q=true) :
    HasDescent τ 4 ∨ HasDescent (flip τ) 4 := by
  simp only [high,Bool.or_eq_true] at h; rcases h with h|h
  · exact Or.inl (below_sequence sub h)
  · have f : (q.map (10-·)).Sublist (List.ofFn (fun i => 10-(τ i).val)) := by
      simpa only [Cert.word,List.map_ofFn] using sub.map (10-·)
    obtain ⟨u,mu,anti⟩ := below_sequence f h
    refine Or.inr ⟨u,mu,fun a b ab => Fin.rev_lt_rev.mpr ?_⟩
    have zz := anti ab
    change 10-(τ (u b)).val<10-(τ (u a)).val at zz
    change (τ (u a)).val<(τ (u b)).val; omega
end PermanentMod.Cycle42
