import UniformPacked

namespace PermanentMod.Uniform.Packed
open Wire Jobs Finset

@[simp] theorem all_true (n : ℕ) (f : ℕ→Bool) :
    allUp n f=true ↔ ∀ i : Fin n,f i=true := by
  simp [allUp,Host.sum_fin,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]

def GoodAt (k j t a : ℕ) : Prop :=
  t<k ∧ a≤2*t ∧
  (∀ e : Fin k, if e.val<t then endpoint k j e 0<a ∧ endpoint k j e 1<a ∧
    ∀ l : Fin t, e.val<l.val → edgeId k j e<edgeId k j l
    else endpoint k j e 0=0 ∧ endpoint k j e 1=0) ∧
  (∀ i : Fin a, ∃ e : Fin t,endpoint k j e 0=i ∨ endpoint k j e 1=i) ∧
  (∀ i : Fin (2*k), if i.val<a then perm k j i<a ∧ (∀ l : Fin a,i.val≠l.val → perm k j i≠perm k j l)
    else perm k j i=0)

abbrev Good (k j : ℕ) := GoodAt k j (level k j) (arity k j)

theorem valid_iff (k j : ℕ) : valid k j=true ↔ Good k j := by
  have hit (t i : ℕ) :
      (!allUp t fun e => endpoint k j e 0!=i && endpoint k j e 1!=i)=true ↔
      ∃ e : Fin t,endpoint k j e 0=i ∨ endpoint k j e 1=i := by
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    change ¬(_ = true) ↔ _
    rw [all_true]
    simp; grind
  unfold valid Good GoodAt
  simp only [Bool.and_eq_true,all_true,decide_eq_true_eq, hit]
  have iteBool (p : Prop) [Decidable p] (a b : Bool) :
      (if p then a else b)=true ↔ (if p then a=true else b=true) := by split <;> rfl
  simp only [iteBool,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq, all_true,
    Bool.not_eq_true',decide_eq_false_iff_not]
  grind

theorem end_index {k} (q : Job k) (e s : ℕ) (he : e<k) (hs : s≤1) :
    endpoint k (index q) e s =
      if s=0 then ((sortedEdges q).getD e 0)/radix k else ((sortedEdges q).getD e 0)%radix k := by
  unfold endpoint; rw [field_index q (by unfold width; omega)]
  simp only [payload,show 2+2*e+s≠0 by omega,show 2+2*e+s≠1 by omega,
    show 2+2*e+s<2+2*k by omega,if_false,if_true,show (2+2*e+s-2)/2=e by omega,
    show (2+2*e+s-2)%2=s by omega]

theorem perm_index {k} (q : Job k) (i : ℕ) (hi : i<2*k) :
    perm k (index q) i=if h : i<q.2.1.val then ((pi q) ⟨i,h⟩).val else 0 := by
  unfold perm; rw [field_index q (by unfold width; omega)]
  simp only [payload,show 2+2*k+i≠0 by omega,show 2+2*k+i≠1 by omega,
    show ¬2+2*k+i<2+2*k by omega,if_false,show 2+2*k+i-(2+2*k)=i by omega]

theorem id_index {k} (q : Job k) {l : ℕ} (hl : l<k) :
    edgeId k (index q) l=(sortedEdges q).getD l 0 := by
  simp [edgeId,end_index q _ _ hl (by decide : 0≤1),end_index q _ _ hl (by decide : 1≤1),Nat.div_add_mod]

/-- A typed enumeration, in the same strict order as the schedule. -/
def imageEquiv {k} (q : Job k) (p : ↥(E q).val) : ↥((E q).val.image (name q)) :=
  ⟨name q p,mem_image_of_mem _ p.property⟩
theorem imageBij {k} (q : Job k) : Function.Bijective (imageEquiv q) :=
  ⟨fun _ _ h => Subtype.ext (name_inj q (congrArg Subtype.val h)),
    fun v => by obtain ⟨p,hp,he⟩ := mem_image.mp v.property; exact ⟨⟨p,hp⟩,Subtype.ext he⟩⟩
noncomputable def edgeEquiv {k} (q : Job k) : Fin q.1.val ≃ ↥(E q).val :=
  let s := (E q).val.image (name q)
  let h : s.card=q.1.val := (Finset.card_image_of_injective _ (name_inj q)).trans q.2.2.1.property
  (s.orderIsoOfFin h).toEquiv.trans (Equiv.ofBijective _ (imageBij q)).symm

end PermanentMod.Uniform.Packed
