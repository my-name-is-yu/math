import UniformRouting
import UniformReindex

noncomputable section
set_option maxHeartbeats 1500000
namespace PermanentMod.Uniform.Incidence
open Wire Packed Jobs Shape Chain Ports Finset WeightedCSP.Factors
variable {k} (q : Job k)
abbrev I := Index (extra (E q)) (Checks (E q))
def ids : I q ≃ Fin (6*q.1.val) :=
  ((Equiv.sumCongr ((tailPort (extra (E q))).trans (positions q)) (checkAddr q)).trans finSumFinEquiv).trans
    (finCongr (by omega))
def endsOf := ends (extra (E q)) (turn (pi q)) (orderSlots q)

theorem id_arc (e : Arc (extra (E q))) : (ids q (.inl e)).val=(position q (tailPort _ e)).val := rfl
theorem id_check (c : Checks (E q)) : (ids q (.inr c)).val=4*q.1.val+(checkAddr q c).val := rfl

theorem row_shape (r : I q) :
    row k (index q) (ids q r)=
      ((position q (endsOf q r).1).val,(position q (endsOf q r).2).val,PermanentMod.Layout.kind (E q) r) := by
  cases r with
  | inl arc =>
    unfold row; simp only [level_index,id_arc,Fin.is_lt,if_true]
    cases arc with
    | inl p =>
      obtain ⟨v,s⟩ := p
      change (if next q (position q ⟨v,s.castSucc⟩)<4*q.1.val then _ else _)=_
      rw [successor,if_pos (position q ⟨v,s.succ⟩).isLt]
      exact congrArg (fun z : ℕ => ((position q ⟨v,s.castSucc⟩).val,z,0)) (successor q v s)
    | inr v =>
      change (if next q (position q ⟨v,Fin.last _⟩)<4*q.1.val then _ else _)=_
      rw [final_port,if_neg (lt_irrefl _)]
      have eq : owner k (index q) (position q ⟨v,Fin.last _⟩)=encodeVar v := (owner_home ..).trans (congrArg encodeVar (home_pos ..))
      change (_,first _ (fun l => decide (owner _ _ l=target _ _ (owner _ _ (position q ⟨v,Fin.last _⟩)))),1+ owner _ _ (position q ⟨v,Fin.last _⟩)%2)=_
      rw [eq,target_var,first_pos]; cases v <;> simp [encodeVar,endsOf,ends,headPort,tailPort,PermanentMod.Layout.kind]
  | inr c =>
    have cidx := id_check q c
    unfold row; rw [level_index,cidx,if_neg (by omega),Nat.add_sub_cancel_left]
    have f (b : Bool) : position q (orderSlots q (c,b))=physical q (c,b) :=
      (positions q).apply_symm_apply _
    change (_,_,_) = ((position q (orderSlots q (c,false))).val,(position q (orderSlots q (c,true))).val,_)
    rw [f,f]
    cases c with
    | inl e =>
      change (4*((2*_)/2)+2*((2*_)%2),_,3+(2*_)%2)=(2*(2*_)+0,2*(2*_)+1,3)
      apply Prod.ext <;> first | omega | apply Prod.ext <;> simp only [checkAddr,Equiv.coe_fn_mk] <;> omega
    | inr e =>
      change (4*((2*_+1)/2)+2*((2*_+1)%2),_,3+(2*_+1)%2)=(2*(2*_+1)+0,2*(2*_+1)+1,4)
      apply Prod.ext <;> first | omega | apply Prod.ext <;> simp only [checkAddr,Equiv.coe_fn_mk] <;> omega

variable {N : ℕ}
def factors (B U : Square N ℤ) : Tables (4*q.1.val) N (6*q.1.val) :=
  numbered (positions q) (ids q) (endsOf q) (weight (extra (E q)) (unaryPair B U) (order (E q)))

theorem values (B U : Square N ℤ) :
    value (factors q B U)=piece B U (E q).val (pi q) := by
  let e := E q
  let p := extra e
  let ed := endsOf q
  let w := weight p (unaryPair B U) (order e)
  let old := Chain.tables p (turn (pi q)) (orderSlots q) (unaryPair B U) (order e)
  have h₁ : value (factors q B U)=value old :=
    (numbered_value (positions q) (ids q) ed w).trans (numbered_value (Fintype.equivFin _) (Fintype.equivFin _) ed w).symm
  rw [h₁,Chain.value_eq,←Shape.value B U e (pi q),Shape.tables,Chain.value_eq]
  apply sum_congr rfl; intro x _
  apply congrArg (_ * ·); apply prod_congr rfl; intro c _
  change order e c (x (orderSlots q (c,false)).1) (x (orderSlots q (c,true)).1)=_
  rw [slot_owner,slot_owner]; rfl

theorem degree (B U : Square N ℤ) : OccurrenceLE (factors q B U) 3 := by
  classical
  intro i
  let v := positions q
  let f := ids q
  let p := extra (E q)
  let s := v.symm i
  let D := turn (pi q)
  let P := orderSlots q
  let cover : Finset (Fin (6*q.1.val)) :=
    {f (.inl ((tailPort p).symm s)),f (.inl ((headPort p D).symm s)),f (.inr (P.symm s).1)}
  apply (card_le_card (t:=cover) ?_).trans card_le_three
  intro j hj
  obtain ⟨_,hj⟩ := mem_filter.mp hj
  have hit : (endsOf q (f.symm j)).1=s ∨ (endsOf q (f.symm j)).2=s := by
    dsimp only [factors,numbered,binary] at hj
    change _=v.symm i ∨ _=v.symm i
    simp only [Equiv.eq_symm_apply]; split at hj
    · exact hj
    · exact hj.symm
  obtain ⟨r,rfl⟩ := f.surjective j
  simp only [Equiv.symm_apply_apply] at hit
  rcases r with r|c
  · change tailPort p r=s ∨ headPort p D r=s at hit
    rcases hit with h|h <;> simp [cover,←h]
  · change P (c,false)=s ∨ P (c,true)=s at hit
    rcases hit with h|h <;> simp [cover,←h]

end PermanentMod.Uniform.Incidence
