import Core.SquareCompiler

namespace SignedSquare
open Finset Equiv AvoidanceClasses
open MonotoneSquare (slot place embed)
noncomputable section
open Classical

def signAt (m : Fin 16) (x y : Bool) := m.val.testBit (2*x.toNat+y.toNat)

/-- false is the first band, true the second. -/
def side (r x : ℕ) := decide (r≤x)

def Cells {ι : Type*} (m : Fin 16) (x y : ι → ℕ) (r c : ℕ) :=
  ∀ i j, x i < x j → side r (x i)=side r (x j) → side c (y i)=side c (y j) →
    decide (y j < y i) = signAt m (side r (x i)) (side c (y i))

def fits {n : ℕ} (m : Fin 16) (p : PermN n) := Cells m Fin.val (fun i => (p i).val)
def fixed {n : ℕ} (m : Fin 16) (r c : ℕ) := univ.filter (fun p : PermN n => fits m p r c)
def family (m : Fin 16) : Family := fun n => univ.filter (fun p => ∃ r ≤ n, ∃ c ≤ n, fits m p r c)

def digit : Fin 16 → Fin 8 → Fin 8 := ![
  ![0,4,2,6,1,5,3,7],
  ![2,4,0,6,1,5,3,7],
  ![0,6,2,4,1,5,3,7],
  ![2,6,0,5,1,4,3,7],
  ![0,4,2,6,3,5,1,7],
  ![2,4,0,6,5,3,1,7],
  ![0,6,2,4,3,5,1,7],
  ![2,6,0,4,3,5,1,7],
  ![0,4,2,6,1,7,3,5],
  ![2,4,0,6,1,7,3,5],
  ![0,6,2,4,1,7,5,3],
  ![2,6,0,4,1,7,3,5],
  ![0,4,2,7,3,6,1,5],
  ![2,4,0,6,3,7,1,5],
  ![0,6,2,4,3,7,1,5],
  ![2,6,0,4,3,7,1,5]]

set_option maxRecDepth 100000 in
private theorem digit_inj : ∀ m : Fin 16, ∀ i j : Fin 8, digit m i = digit m j → i=j := by decide
def mark (m : Fin 16) : PermN 8 := Equiv.ofBijective (digit m) (Finite.injective_iff_bijective.mp (fun i j => digit_inj m i j))

def markerCut (n r t : ℕ) : Fin 9 :=
  if t≤0 then 0 else if t≤1 then 1 else if t≤r+2 then 2 else if t≤r+3 then 3 else
  if t≤r+4 then 4 else if t≤r+5 then 5 else if t≤n+6 then 6 else if t≤n+7 then 7 else 8

private theorem slot_side {n r t : ℕ} (hr : r≤n) (i : Fin 8) :
    side t (slot n r i)=side (markerCut n r t).val i.val := by
  unfold markerCut; split_ifs <;> fin_cases i <;> simp only [side,decide_eq_decide] <;> norm_num [slot,Fin.val_ofNat] <;> omega

private theorem slot_mono {n r : ℕ} (hr : r≤n) : StrictMono (slot n r) := by
  intro i j ij; fin_cases i <;> fin_cases j <;> simp_all [slot] <;> omega

private theorem data_side {n r t x : ℕ} (_hx : x<n)
    (h : 2<(markerCut n r t).val ∧ (markerCut n r t).val<6) :
    side t (embed r x)=side r x := by
  unfold markerCut at h; unfold side embed; split_ifs at * <;> simp_all <;> omega

-- Decide on the eight markers only. Kernel reduction, no native evaluator.
private def markOK (m : Fin 16) (r c : Fin 9) : Bool :=
  (List.finRange 8).all fun i => (List.finRange 8).all fun j =>
    !(decide (i<j) && (side r.val i.val == side r.val j.val) &&
        (side c.val (digit m i).val == side c.val (digit m j).val)) ||
      (decide (digit m j < digit m i) == signAt m (side r.val i.val) (side c.val (digit m i).val))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guard_table : ∀ m : Fin 16, ∀ r c : Fin 9, markOK m r c=true →
      2<r.val ∧ r.val<6 ∧ 2<c.val ∧ c.val<6 := by decide

private lemma markOK_iff (m : Fin 16) (r c : Fin 9) :
    markOK m r c=true ↔ Cells m Fin.val (fun i => (digit m i).val) r.val c.val := by
  simp [markOK,Cells,and_imp,or_iff_not_imp_left]

def pad {n r c : ℕ} (hr : r≤n) (hc : c≤n) (m : Fin 16) (p : PermN n) : PermN (n+8) :=
  (place hr).symm.trans ((Equiv.sumCongr p (mark m)).trans (place hc))

@[simp] theorem pad_on {n r c : ℕ} (hr : r≤n) (hc : c≤n) (m : Fin 16) (p : PermN n) (i) :
    pad hr hc m p (place hr i) = place hc ((Equiv.sumCongr p (mark m)) i) := by simp [pad]

private theorem embed_mono (r : ℕ) : StrictMono (embed r) := by
  intro i j ij; unfold embed; split_ifs <;> omega

theorem force {n r c : ℕ} (hr : r≤n) (hc : c≤n) (m : Fin 16) (p : PermN n) (u v : ℕ)
    (H : fits m (pad hr hc m p) u v) : fits m p r c := by
  have markers : Cells m Fin.val (fun i => (digit m i).val) (markerCut n r u).val (markerCut n c v).val := by
    intro i j ij row col
    have z := H (place hr (.inr i)) (place hr (.inr j))
    simp only [pad_on] at z
    change slot n r i < slot n r j → side u (slot n r i)=side u (slot n r j) →
      side v (slot n c (digit m i))=side v (slot n c (digit m j)) →
      decide (slot n c (digit m j)<slot n c (digit m i))=signAt m (side u (slot n r i)) (side v (slot n c (digit m i))) at z
    simpa only [(slot_mono hr).lt_iff_lt,(slot_mono hc).lt_iff_lt,Fin.lt_def,slot_side hr,slot_side hc]
      using z ((slot_mono hr) ij) (by simpa only [slot_side hr] using row) (by simpa only [slot_side hc] using col)
  obtain ⟨a,b,d,e⟩ := guard_table m _ _ ((markOK_iff ..).mpr markers)
  intro i j ij row col
  have z := H (place hr (.inl i)) (place hr (.inl j))
  simp only [pad_on] at z
  change embed r _ < embed r _ → side u (embed r _) = side u (embed r _) →
    side v (embed c _) = side v (embed c _) →
    decide (embed c (p j).val < embed c (p i).val)=signAt m (side u (embed r i.val)) (side v (embed c (p i).val)) at z
  have rs (k : Fin n) := data_side k.isLt ⟨a,b⟩
  have cs (k : Fin n) := data_side k.isLt ⟨d,e⟩
  simpa only [(embed_mono c).lt_iff_lt,rs,cs] using
    z (embed_mono r ij) (by simpa only [rs] using row) (by simpa only [cs] using col)

def mOld (b : Bool) : ℕ := if b then 7 else 2
def mPin (j : Fin 8) : ℕ := if j.val<2 then j.val else if j.val<6 then j.val+1 else j.val+2

private def pairOK (m : Fin 16) (i vi j vj : ℕ) : Prop :=
  i<j → side 5 i=side 5 j → side 5 vi=side 5 vj → decide (vj<vi)=signAt m (side 5 i) (side 5 vi)
private instance (m : Fin 16) (i vi j vj : ℕ) : Decidable (pairOK m i vi j vj) := by
  unfold pairOK; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem templates : ∀ (m : Fin 16) (i j : Fin 8) (u v : Bool),
    pairOK m (mPin i) (mPin (digit m i)) (mPin j) (mPin (digit m j)) ∧
    pairOK m (mPin i) (mPin (digit m i)) (mOld u) (mOld v) ∧
    pairOK m (mOld u) (mOld v) (mPin i) (mPin (digit m i)) := by decide

private lemma template_side {n r : ℕ} (hr : r≤n) (i : Fin 8) :
    side (r+4) (slot n r i)=side 5 (mPin i) := by
  fin_cases i <;> simp [side,slot,mPin] <;> omega

private lemma old_side {r : ℕ} (i : ℕ) : side (r+4) (embed r i)=side r i := by
  unfold side embed; split_ifs <;> simp_all <;> omega
private lemma mini_side (b : Bool) : side 5 (mOld b)=b := by cases b <;> rfl
private lemma mini_mono : StrictMono mPin := by decide
private lemma before {n r : ℕ} (hr : r≤n) (i : Fin n) (j : Fin 8) :
    embed r i.val < slot n r j ↔ mOld (side r i.val) < mPin j := by
  have := i.isLt
  by_cases h : i.val < r
  · have e : ¬ (r ≤ i.val) := by omega
    fin_cases j <;> norm_num [embed,side,h,e,mOld,mPin,slot,Fin.val_ofNat] <;> omega
  · have e : r ≤ i.val := by omega
    fin_cases j <;> norm_num [embed,side,h,e,mOld,mPin,slot,Fin.val_ofNat] <;> omega
private lemma afterM {n r : ℕ} (hr : r≤n) (i : Fin n) (j : Fin 8) :
    slot n r j < embed r i.val ↔ mPin j < mOld (side r i.val) := by
  have := i.isLt
  by_cases h : i.val < r
  · have e : ¬ (r ≤ i.val) := by omega
    fin_cases j <;> norm_num [embed,side,h,e,mOld,mPin,slot,Fin.val_ofNat] <;> omega
  · have e : r ≤ i.val := by omega
    fin_cases j <;> norm_num [embed,side,h,e,mOld,mPin,slot,Fin.val_ofNat] <;> omega

theorem insert_fits {n r c : ℕ} (hr : r≤n) (hc : c≤n) (m : Fin 16) (p : PermN n)
    (h : fits m p r c) : fits m (pad hr hc m p) (r+4) (c+4) := by
  intro x y
  obtain ⟨x,rfl⟩ := (place hr).surjective x
  obtain ⟨y,rfl⟩ := (place hr).surjective y
  simp only [pad_on]
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      change embed r _ < embed r _ → side _ (embed r _) = side _ (embed r _) →
        side _ (embed c _) = side _ (embed c _) →
        decide (embed c (p j).val < embed c (p i).val)=signAt m (side _ (embed r _)) (side _ (embed c _))
      simpa only [old_side,(embed_mono _).lt_iff_lt] using h i j
    | inr j =>
      change embed r i.val < slot n r j → side _ (embed r _) = side _ (slot n r j) →
        side _ (embed c _) = side _ (slot n c (digit m j)) →
        decide (slot n c (digit m j)<embed c (p i).val)=signAt m (side _ (embed r _)) (side _ (embed c _))
      simpa only [pairOK,template_side hr,template_side hc,old_side,mini_side,before hr,afterM hc] using
        (templates m j j (side r i.val) (side c (p i).val)).2.2
  | inr i =>
    cases y with
    | inl j =>
      change slot n r i < embed r j.val → side _ (slot n r i) = side _ (embed r _) →
        side _ (slot n c (digit m i)) = side _ (embed c _) →
        decide (embed c (p j).val<slot n c (digit m i))=signAt m (side _ (slot n r i)) (side _ (slot n c (digit m i)))
      simpa only [pairOK,template_side hr,template_side hc,old_side,mini_side,afterM hr,before hc] using
        (templates m i i (side r j.val) (side c (p j).val)).2.1
    | inr j =>
      change slot n r i < slot n r j → side _ (slot n r i) = side _ (slot n r j) →
        side _ (slot n c (digit m i)) = side _ (slot n c (digit m j)) →
        decide (slot n c (digit m j)<slot n c (digit m i))=signAt m (side _ (slot n r i)) (side _ (slot n c (digit m i)))
      simpa only [pairOK,template_side hr,template_side hc,(slot_mono hr).lt_iff_lt,(slot_mono hc).lt_iff_lt,mini_mono.lt_iff_lt] using
        (templates m i j false false).1

theorem pinned_iff {n r c : ℕ} (hr : r≤n) (hc : c≤n) (m : Fin 16) (p : PermN n) :
    pad hr hc m p ∈ family m _ ↔ p∈fixed m r c := by
  simp only [family,fixed,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨u,_,v,_,h⟩; exact force hr hc m p u v h
  · intro h; exact ⟨r+4,by omega,c+4,by omega,insert_fits hr hc m p h⟩

end
end SignedSquare
