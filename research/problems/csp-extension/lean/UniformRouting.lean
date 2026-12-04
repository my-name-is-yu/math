import UniformIncidence

set_option maxHeartbeats 1200000
noncomputable section
namespace PermanentMod.Uniform.Incidence
open Wire Packed Jobs Shape Chain Ports Finset
variable {k} (q : Job k)
abbrev VV := Vars q.2.1.val
abbrev PP := Fin (4*q.1.val)
def home (p : PP q) := Shape.endpoint (E q) ((physical q).symm p)
theorem owner_home (p : PP q) : owner k (index q) p=encodeVar (home q p) := by
  simpa [home] using owner_physical q ((physical q).symm p)

def group (v : VV q) := fibre (home q) v

theorem group_card (v : VV q) : (group q v).card=extra (E q) v+1 := by
  let e : {p // Shape.endpoint (E q) p=v} ≃ ↥(group q v) :=
    {toFun := fun p => ⟨physical q p.val,mem_filter.mpr ⟨mem_univ _,by simp [home,p.property]⟩⟩
     invFun := fun p => ⟨(physical q).symm p.val,(mem_filter.mp p.property).2⟩
     left_inv := fun _ => Subtype.ext (Equiv.symm_apply_apply ..)
     right_inv := fun _ => Subtype.ext (Equiv.apply_symm_apply ..)}
  have h := Fintype.card_congr e
  rw [Fintype.card_coe] at h
  obtain ⟨p,hp⟩ := covers (E q) v
  have pos := Fintype.card_pos_iff.mpr (show Nonempty {p // Shape.endpoint (E q) p=v} from ⟨⟨p,hp⟩⟩)
  unfold extra; omega

def position (p : Port (extra (E q))) : PP q :=
  port (home q) p.1 ((finCongr (group_card q p.1).symm) p.2)

theorem home_pos (p : Port (extra (E q))) : home q (position q p)=p.1 := port_owner ..

def positions : Port (extra (E q)) ≃ PP q := Equiv.ofBijective (position q) (by
  constructor
  · rintro ⟨v,i⟩ ⟨u,j⟩ h
    obtain rfl : v=u := (home_pos q _).symm.trans ((congrArg (home q) h).trans (home_pos q _))
    congr 1
    apply (finCongr (group_card q v).symm).injective
    apply (atRank (home q) v).injective
    exact Subtype.ext h
  · intro p; obtain ⟨i,eq⟩ := supplies (home q) (home q p) p rfl
    refine ⟨⟨home q p,(finCongr (group_card q (home q p))) i⟩,?_⟩
    exact eq)

def orderSlots : Checks (E q) × Bool ≃ Port (extra (E q)) := (physical q).trans (positions q).symm
theorem slot_owner (p) : (orderSlots q p).1=Shape.endpoint (E q) p := by
  rw [←home_pos q (orderSlots q p)]
  change home q (positions q ((positions q).symm (physical q p)))=_
  simp [home]

private theorem scan_test (v : VV q) (l : ℕ) (hl : l<4*q.1.val) :
    owner k (index q) l=encodeVar v ↔ home q ⟨l,hl⟩=v := by
  rw [show owner k (index q) l=encodeVar (home q ⟨l,hl⟩) from owner_home q ⟨l,hl⟩]
  exact (var_inj _).eq_iff

private theorem pos_lt (v : VV q) (i j : Fin (extra (E q) v+1)) :
    position q ⟨v,i⟩<position q ⟨v,j⟩ ↔ i<j := port_lt ..

private theorem hit_port (v : VV q) (p : PP q) (h : home q p=v) :
    ∃ i,position q ⟨v,i⟩=p := by
  obtain ⟨⟨u,i⟩,rfl⟩ := (positions q).surjective p
  obtain rfl : u=v := (home_pos q _).symm.trans h
  exact ⟨i,rfl⟩

theorem first_pos (v : VV q) :
    first (4*q.1.val) (fun l => decide (owner k (index q) l=encodeVar v))=(position q ⟨v,0⟩).val := by
  apply first_is _ _ _ (position q ⟨v,0⟩).isLt (decide_eq_true ((owner_home ..).trans (congrArg encodeVar (home_pos q _))))
  intro l hl; apply decide_eq_false; intro h
  let p : PP q := ⟨l,hl.trans (position q ⟨v,0⟩).isLt⟩
  obtain ⟨i,hi⟩ := hit_port q v p ((scan_test q v l p.isLt).mp h)
  exact (Nat.not_lt_zero _) ((pos_lt ..).mp (show position q ⟨v,i⟩<position q ⟨v,0⟩ by rw [hi]; exact hl))

def next (p : PP q) := first (4*q.1.val) (fun l => p.val<l && owner k (index q) l=owner k (index q) p.val)

theorem successor (v : VV q) (i : Fin (extra (E q) v)) :
    next q (position q ⟨v,i.castSucc⟩)=(position q ⟨v,i.succ⟩).val := by
  have e : owner k (index q) (position q ⟨v,i.castSucc⟩)=encodeVar v := (owner_home ..).trans (congrArg encodeVar (home_pos ..))
  unfold next; rw [e]
  apply first_is _ _ _ (position q ⟨v,i.succ⟩).isLt
  · simp only [Bool.and_eq_true,decide_eq_true_eq]; exact ⟨(pos_lt ..).mpr Fin.castSucc_lt_succ,(owner_home ..).trans (congrArg encodeVar (home_pos ..))⟩
  · intro l hl; apply Bool.eq_false_iff.mpr; intro h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    let p : PP q := ⟨l,hl.trans (position q ⟨v,i.succ⟩).isLt⟩
    obtain ⟨j,hj⟩ := hit_port q v p ((scan_test q v l p.isLt).mp h.2)
    have a := (pos_lt q v i.castSucc j).mp (hj ▸ h.1)
    have b := (pos_lt q v j i.succ).mp (hj ▸ hl)
    change i.val < j.val at a; change j.val < i.val+1 at b; omega

theorem final_port (v : VV q) :
    next q (position q ⟨v,Fin.last _⟩)=4*q.1.val := by
  have e : owner k (index q) (position q ⟨v,Fin.last _⟩)=encodeVar v := (owner_home ..).trans (congrArg encodeVar (home_pos ..))
  unfold next; rw [e]
  apply first_miss; intro l hl; apply Bool.eq_false_iff.mpr; intro h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨j,hj⟩ := hit_port q v ⟨l,hl⟩ ((scan_test q v l hl).mp h.2)
  exact (not_lt_of_ge (Fin.le_last j)) ((pos_lt q v (Fin.last _) j).mp (hj ▸ h.1))

end PermanentMod.Uniform.Incidence
