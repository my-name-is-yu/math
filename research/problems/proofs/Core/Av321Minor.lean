import Core.Av321Adjoint
namespace Av321Compiler
open Equiv Finset
open Classical
noncomputable section
variable {R : Type*} [CommRing R]
def ord {s t : Mask} (h : s.card=t.card) : s ≃o t :=
  (s.orderIsoOfFin rfl).symm.trans (t.orderIsoOfFin h.symm)

def minor (g : Op R) (s t : Mask) : R :=
  if h : s.card=t.card then ∏ j : s,g.entry (ord h j).val j.val else 0

lemma flip_order (i : ℕ) (s : Mask) (h : ¬ (i∈s ∧ i+1∈s)) :
    StrictMonoOn (swap i (i+1)) (s : Set ℕ) := by
  intro x hx y hy lt
  change x∈s at hx; change y∈s at hy
  simp only [swap_apply_def]
  split_ifs <;> first | omega | subst_vars; tauto

lemma flip_ord (i : ℕ) (s : Mask) (h : ¬ (i∈s ∧ i+1∈s)) :
    ∀ j : s, ((ord (show s.card=(flip i s).card by simp [flip])) j).val = swap i (i+1) j.val := by
  let e := s.equivMap (swap i (i+1)).toEmbedding
  let o : s ≃o flip i s := StrictMono.orderIsoOfSurjective e
    (fun a b lt => flip_order i s h a.property b.property lt) e.surjective
  have eq : ord (show s.card=(flip i s).card by simp [flip]) = o := Subsingleton.elim _ _
  rw [eq]; intro j; rfl

lemma diag_prod (i : ℕ) (a b c d : R) (s : Mask) :
    (∏ j∈s,(Op.two i a b c d).entry j j) =
      (if i∈s then a else 1)*(if i+1∈s then d else 1) := by
  have term (j) : (Op.two i a b c d).entry j j =
      (if j=i then a else 1)*(if j=i+1 then d else 1) := by
    by_cases x : j=i <;> by_cases y : j=i+1 <;> simp_all [Op.entry]
  simp_rw [term]; rw [prod_mul_distrib]; simp

lemma off_prod (i : ℕ) (a b c d : R) (s : Mask) :
    (∏ j∈s,(Op.two i a b c d).entry (swap i (i+1) j) j) =
      (if i∈s then c else 1)*(if i+1∈s then b else 1) := by
  have term (j) : (Op.two i a b c d).entry (swap i (i+1) j) j =
      (if j=i then c else 1)*(if j=i+1 then b else 1) := by
    by_cases x : j=i <;> by_cases y : j=i+1 <;> simp_all [Op.entry,swap_apply_def]
  simp_rw [term]; rw [prod_mul_distrib]; simp

lemma minor_same (g : Op R) (s : Mask) : minor g s s = ∏ j∈s,g.entry j j := by
  simp only [minor,show ord (rfl : s.card=s.card)=OrderIso.refl s from Subsingleton.elim ..]
  exact (prod_subtype s (fun _ => Iff.rfl) (fun j => g.entry j j)).symm

lemma minor_flip (i : ℕ) (a b c d : R) (s : Mask) (h : ¬ (i∈s ∧ i+1∈s)) :
    minor (.two i a b c d) s (flip i s) =
      (if i∈s then c else 1)*(if i+1∈s then b else 1) := by
  unfold minor
  rw [dif_pos (show s.card=(flip i s).card by simp [flip])]
  simp_rw [flip_ord i s h]
  exact (prod_subtype _ (by simp) _).symm.trans (off_prod ..)

lemma image_slots {s t : Mask} (e : s ≃o t) (m : ℕ → ℕ) (h : ∀ j : s,(e j).val = m j.val) :
    t = s.image m := by
  ext j; constructor
  · intro hj; exact mem_image.mpr ⟨_, (e.symm ⟨j,hj⟩).property,(h _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨j,hj⟩))⟩
  · rintro hj; obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    rw [←h ⟨k,hk⟩]; exact (e _).property

lemma only_two {s t : Mask} (i : ℕ) (e : s ≃o t)
    (h : ∀ j : s, (e j).val=j.val ∨ ((j.val=i ∨ j.val=i+1) ∧ ((e j).val=i ∨ (e j).val=i+1))) :
    t=s ∨ t=flip i s := by
  by_cases eq : ∀ j : s, (e j).val=j.val
  · exact Or.inl (by simpa using image_slots e id eq)
  right
  obtain ⟨u,hu⟩ := not_forall.mp eq
  obtain ⟨uPos,vPos⟩ := (h u).resolve_left hu
  simp only [flip,map_eq_image]
  apply image_slots e
  intro j
  change (e j).val = swap i (i+1) j.val
  by_cases a : j.val=i <;> by_cases b : j.val=i+1
  · omega
  · rw [a,swap_apply_left]
    rcases h j with h1|⟨_,h2⟩
    all_goals by_contra no
    all_goals have ej : (e j).val=i := by omega
    all_goals rcases uPos with l|l
    all_goals first | have eq' : u=j := Subtype.ext (by omega); subst u; omega |
      have lt : j<u := by change j.val<u.val; omega
      have := e.strictMono lt; change (e j).val<(e u).val at this; omega
  · rw [b,swap_apply_right]
    rcases h j with h1|⟨_,h2⟩
    all_goals by_contra no
    all_goals have ej : (e j).val=i+1 := by omega
    all_goals rcases uPos with l|l
    all_goals first | have eq' : u=j := Subtype.ext (by omega); subst u; omega |
      have lt : u<j := by change u.val<j.val; omega
      have := e.strictMono lt; change (e u).val<(e j).val at this; omega
  · rw [swap_apply_of_ne_of_ne a b]
    exact (h j).resolve_right (by tauto)

theorem minor_kernel (g : Op R) (s t : Mask) : minor g s t = g.pull (delta t) s := by
  cases g with
  | diag a =>
    by_cases eq : t=s
    · subst t; rw [minor_same]; simp [Op.entry,Op.pull,delta]
    simp only [Op.pull,delta,if_neg eq,mul_zero]
    by_contra nz
    unfold minor at nz
    split at nz
    · rename_i hc
      have hh (j : s) : (ord hc j).val=j.val := by
        by_contra h; exact nz (prod_eq_zero (mem_univ j) (by simp [Op.entry,h]))
      exact eq (by simpa using image_slots (ord hc) id hh)
    · exact nz rfl
  | two i a b c d =>
    by_cases eq : t=s
    · subst t; rw [minor_same,diag_prod]
      by_cases x : i∈s <;> by_cases y : i+1∈s <;> simp [Op.pull,delta,x,y]
      all_goals
        intro e
        have v := Finset.ext_iff.mp e i
        simp only [mem_flip,swap_apply_left,x,y,iff_true,iff_false,not_true_eq_false] at v
    by_cases eq' : t=flip i s
    · subst t
      have h : ¬(i∈s ∧ i+1∈s) := fun ⟨a,b⟩ => eq (flip_same i s (iff_of_true a b))
      have h' : i∈s ∨ i+1∈s := by
        by_contra! hh; exact eq (flip_same i s (iff_of_false hh.1 hh.2))
      rw [minor_flip _ _ _ _ _ _ h]
      by_cases x : i∈s <;> by_cases y : i+1∈s <;> simp_all [Op.pull,delta]
    have zero : minor (.two i a b c d) s t=0 := by
      by_contra nz
      unfold minor at nz
      split at nz
      · rename_i hc
        have opts := only_two i (ord hc) (fun j => by
          by_contra! no
          apply nz (prod_eq_zero (mem_univ j) ?_)
          simp only [Op.entry]; split_ifs <;> grind)
        exact opts.elim eq eq'
      · exact nz rfl
    rw [zero]; by_cases x : i∈s <;> by_cases y : i+1∈s <;> simp [Op.pull,delta,x,y,eq,eq']
end
end Av321Compiler
