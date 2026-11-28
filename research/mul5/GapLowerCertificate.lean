import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

namespace UnrestrictedBooleanMul.RankOneGapCertificate

abbrev Form := BitVec 15

/-- The six-variable exterior coefficient at the pair (i,j). -/
def exteriorBit (a b : BitVec 6) (i j : Nat) : Bool :=
  xor (a.getLsbD i && b.getLsbD j) (a.getLsbD j && b.getLsbD i)

/-- Pack a finite column of Boolean coefficients from least to most significant. -/
def pack {n : Nat} (f : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (by simp)

@[simp]
theorem pack_bit {n : Nat} (f : Fin n → Bool) (i : Fin n) :
    (pack f).getLsbD i.val = f i := by
  rw [pack, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp [List.getD, i.isLt]

/-- Coefficients in the order 01,02,03,04,05,12,13,14,15,23,24,25,34,35,45. -/
def pairTable : Fin 15 → Fin 6 × Fin 6 :=
  ![(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (1,3), (1,4), (1,5),
     (2,3), (2,4), (2,5), (3,4), (3,5), (4,5)]

def wedge (a b : BitVec 6) : Form :=
  pack fun i => exteriorBit a b (pairTable i).1.val (pairTable i).2.val

/-- Eliminate one selected pivot using the row with that pivot. -/
def clear (x : Form) (pivot : Nat) (row : Form) : Form :=
  if x.getLsbD pivot then x ^^^ row else x

/-- Mod out by the pure-core output span <e01, e23, e02+e13>. -/
def coreQuotient (x : Form) : Form :=
  clear (clear (clear x 0 1) 9 512) 1 66

/-- Remove the two non-core output generators after the core reduction. -/
def totalQuotient (x : Form) : Form :=
  clear (clear (coreQuotient x) 12 4180) 10 1376

/-- Index the ten freely varying bits of the output quotient. -/
def key (x : Form) : BitVec 10 :=
  let q := totalQuotient x
  (q.extractLsb' 13 2) ++ (q.extractLsb' 11 1) ++ (q.extractLsb' 2 7)

/-- Two bits recording which cross directions the original shadow carries. -/
def code (x : Form) : Bool × Bool :=
  (x.getLsbD 12, x.getLsbD 10)

/-- Sparse lookup certificate for exterior products. Each numeral is a
1024-bit truth table on the quotient keys for one two-bit code. -/
def allowed0 : Nat := 11939263225487699034909925097000861394973654970035504920035847191128958267297559808161090539775855679755996108285937594146238080521251742016044436567393479219315660387560094749293370531409519302061640171981352660923587544903316280992316073882256327776150310223423908026252650028138832828205700573936691905535
def allowed1 : Nat := 65838909315826762136095222811131741529942036159989008502528183514854782965228331905162869636398184721672339756538162980039510929510786768864374084994960356273701116249865340189174730199873073432952777853236324078431442276067881820062239072810384793085883396938836441194461670690345067384068308941701906432
def allowed2 : Nat := 23174159552827699595612088645995355799120514334473909402431826602515435791788816678361781710939762579296571217744224550591503292799755891048224349816213321042240749310438517210496852782963506578205382337546765097155937259561579535761903317709373924885148961103536620040702329176493120926875040373737725624560
def allowed3 : Nat := 109725212630746982247360480080267464135832571158896508386987980187295750205528236243041323277224558706752052785141429453651282675816041717652581522450042454522708465859911232114785547295888482566047796824765844779356066574059584440076249354881497129276571140664096912528178918061116633853209970411422351360

def allowedFor (c : Bool × Bool) : Nat :=
  match c with
  | (false,false) => allowed0
  | (false,true) => allowed1
  | (true,false) => allowed2
  | (true,true) => allowed3

def allowed (x : Form) : Bool :=
  (allowedFor (code x)).testBit (key x).toNat

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem every_wedge_allowed (a b : Fin 64) :
    allowed (wedge (BitVec.ofFin a) (BitVec.ofFin b)) = true := by
  fin_cases a <;> revert b <;> decide

theorem certificate_zero_key :
    allowed0.testBit 0 = true ∧ allowed1.testBit 0 = false ∧
    allowed2.testBit 0 = false ∧ allowed3.testBit 0 = false := by decide

theorem certificate_no_three_codes :
    (allowed0 &&& allowed1 &&& allowed2) = 0 ∧
    (allowed0 &&& allowed1 &&& allowed3) = 0 ∧
    (allowed0 &&& allowed2 &&& allowed3) = 0 ∧
    (allowed1 &&& allowed2 &&& allowed3) = 0 := by decide


private theorem clear_other (x row : Form) (i j : Nat) (h : row.getLsbD j = false) :
    (clear x i row).getLsbD j = x.getLsbD j := by
  unfold clear
  by_cases e : x.getLsbD i = true <;> simp_all

private theorem clear_add (x y row : Form) (i : Nat) :
    clear (x ^^^ y) i row = clear x i row ^^^ clear y i row := by
  unfold clear
  cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;>
    simp only [BitVec.getLsbD_xor, hx, hy, Bool.xor_true, Bool.xor_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
    try ac_rfl
  calc
    _ = (x ^^^ y) ^^^ (row ^^^ row) := by simp
    _ = _ := by ac_rfl

theorem core_add (x y : Form) :
    coreQuotient (x ^^^ y) = coreQuotient x ^^^ coreQuotient y := by
  simp only [coreQuotient, clear_add]

theorem total_add (x y : Form) :
    totalQuotient (x ^^^ y) = totalQuotient x ^^^ totalQuotient y := by
  simp only [totalQuotient, core_add, clear_add]

private theorem core_bit_12 (x : Form) : (coreQuotient x).getLsbD 12 = x.getLsbD 12 := by
  unfold coreQuotient
  rw [clear_other _ _ _ _ (by decide), clear_other _ _ _ _ (by decide), clear_other _ _ _ _ (by decide)]

private theorem core_bit_10 (x : Form) : (coreQuotient x).getLsbD 10 = x.getLsbD 10 := by
  unfold coreQuotient
  rw [clear_other _ _ _ _ (by decide), clear_other _ _ _ _ (by decide), clear_other _ _ _ _ (by decide)]

private theorem clear_eq_of_eq_of_same_input_bit (x y row : Form) (i : Nat)
    (hxy : x.getLsbD i = y.getLsbD i) (h : clear x i row = clear y i row) : x = y := by
  unfold clear at h
  rw [← hxy] at h
  split at h
  · exact (BitVec.xor_left_inj _).mp h
  · exact h

/-- Equal full quotient coordinates and equal cross codes give equal
shadows modulo the pure core. -/
theorem total_code_determine_core (x y : Form)
    (hkey : totalQuotient x = totalQuotient y) (hcode : code x = code y) :
    coreQuotient x = coreQuotient y := by
  have h12 : x.getLsbD 12 = y.getLsbD 12 := congrArg Prod.fst hcode
  have h10 : x.getLsbD 10 = y.getLsbD 10 := congrArg Prod.snd hcode
  unfold totalQuotient at hkey
  apply clear_eq_of_eq_of_same_input_bit _ _ (4180 : Form) 12
  · rw [core_bit_12, core_bit_12]
    exact h12
  · apply clear_eq_of_eq_of_same_input_bit _ _ (1376 : Form) 10
    · rw [clear_other _ _ _ _ (by decide), clear_other _ _ _ _ (by decide),
        core_bit_10, core_bit_10]
      exact h10
    · exact hkey

private theorem code_cases (a : Bool × Bool) :
    a = (false,false) ∨ a = (false,true) ∨ a = (true,false) ∨ a = (true,true) := by
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;> simp

private theorem zero_and3 (a b c k : Nat) (hz : (a &&& b &&& c) = 0) :
    ¬ (a.testBit k = true ∧ b.testBit k = true ∧ c.testBit k = true) := by
  rintro ⟨ha,hb,hc⟩
  have hb := congrArg (fun n : Nat => n.testBit k) hz
  simp [Nat.testBit_and, ha, ‹b.testBit k = true›, hc] at hb

private theorem no_three_at_key (k : Nat) (a b c : Bool × Bool)
    (ha : (allowedFor a).testBit k = true)
    (hb : (allowedFor b).testBit k = true)
    (hc : (allowedFor c).testBit k = true) :
    a = b ∨ a = c ∨ b = c := by
  obtain ⟨h012,h013,h023,h123⟩ := certificate_no_three_codes
  have h012 := zero_and3 _ _ _ k h012
  have h013 := zero_and3 _ _ _ k h013
  have h023 := zero_and3 _ _ _ k h023
  have h123 := zero_and3 _ _ _ k h123
  rcases code_cases a with rfl | rfl | rfl | rfl <;>
    rcases code_cases b with rfl | rfl | rfl | rfl <;>
    rcases code_cases c with rfl | rfl | rfl | rfl <;>
    simp_all only [allowedFor, Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true, true_and, and_false, false_and, and_true, and_self] <;> tauto

/-- A fixed quotient class contains at most two distinct signatures modulo
the pure-core target span for forms passing the decomposable certificate. -/
theorem at_most_two_signatures (x y z : Form)
    (hx : allowed x = true) (hy : allowed y = true) (hz : allowed z = true)
    (hxy : totalQuotient x = totalQuotient y) (hxz : totalQuotient x = totalQuotient z) :
    coreQuotient x = coreQuotient y ∨
    coreQuotient x = coreQuotient z ∨ coreQuotient y = coreQuotient z := by
  unfold allowed at hx hy hz
  have hy' : key x = key y := congrArg (fun q : Form => (q.extractLsb' 13 2) ++ (q.extractLsb' 11 1) ++ (q.extractLsb' 2 7)) hxy
  have hz' : key x = key z := congrArg (fun q : Form => (q.extractLsb' 13 2) ++ (q.extractLsb' 11 1) ++ (q.extractLsb' 2 7)) hxz
  rw [← hy'] at hy
  rw [← hz'] at hz
  rcases no_three_at_key _ _ _ _ hx hy hz with h | h | h
  · exact Or.inl (total_code_determine_core _ _ hxy h)
  · exact Or.inr (Or.inl (total_code_determine_core _ _ hxz h))
  · exact Or.inr (Or.inr (total_code_determine_core _ _ (hxy.symm.trans hxz) h))

/-- The output quotient's zero class contains only pure-core decomposables. -/
theorem core_zero_of_zero_key (x : Form) (hx : allowed x = true) (hk : totalQuotient x = 0) :
    coreQuotient x = 0 := by
  have hc : code x = (false,false) := by
    unfold allowed at hx
    have hkkey : key x = 0 := by unfold key; rw [hk]; decide
    rw [hkkey] at hx
    have h00 : (0 : BitVec 10).toNat = 0 := rfl
    rw [h00] at hx
    obtain ⟨_,h1,h2,h3⟩ := certificate_zero_key
    rcases code_cases (code x) with hp | hp | hp | hp
    · exact hp
    · rw [hp] at hx
      change allowed1.testBit 0 = true at hx
      simp_all
    · rw [hp] at hx
      change allowed2.testBit 0 = true at hx
      simp_all
    · rw [hp] at hx
      change allowed3.testBit 0 = true at hx
      simp_all
  exact total_code_determine_core x 0 (by exact hk) (by exact hc)


/-- The finite space generated by rows under XOR. -/
def xorSpan : List Form → Finset Form
  | [] => {0}
  | x :: xs => xorSpan xs ∪ (xorSpan xs).image (x ^^^ ·)

theorem xorSpan_induction {P : Form → Prop} (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a ^^^ b)) (rows : List Form)
    (hrows : ∀ a ∈ rows, P a) (x : Form) (hx : x ∈ xorSpan rows) : P x := by
  induction rows generalizing x with
  | nil =>
    have heq : x = 0 := by simpa [xorSpan] using hx
    rwa [heq]
  | cons y ys ih =>
    simp only [xorSpan, Finset.mem_union, Finset.mem_image] at hx
    have htail : ∀ a ∈ ys, P a := fun a ha => hrows a (List.mem_cons_of_mem y ha)
    rcases hx with hx | ⟨z,hz,rfl⟩
    · exact ih htail x hx
    · exact hadd y z (hrows y (by simp)) (ih htail z hz)

theorem xorSpan_zero (rows : List Form) : 0 ∈ xorSpan rows := by
  induction rows with
  | nil => simp [xorSpan]
  | cons x xs ih => exact Finset.mem_union_left _ ih

theorem xorSpan_mem_of_mem {a : Form} {rows : List Form} (ha : a ∈ rows) :
    a ∈ xorSpan rows := by
  induction rows with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0,xorSpan_zero _,BitVec.xor_zero⟩)
    · exact Finset.mem_union_left _ (ih ha)

theorem xorSpan_add (rows : List Form) (a b : Form)
    (ha : a ∈ xorSpan rows) (hb : b ∈ xorSpan rows) : a ^^^ b ∈ xorSpan rows := by
  induction rows generalizing a b with
  | nil =>
    simp only [xorSpan, Finset.mem_singleton] at ha hb ⊢
    rw [ha,hb,BitVec.xor_self]
    rfl
  | cons c tail ih =>
    simp only [xorSpan, Finset.mem_union, Finset.mem_image] at ha hb ⊢
    rcases ha with ha | ⟨a',ha,rfl⟩ <;> rcases hb with hb | ⟨b',hb,rfl⟩
    · exact Or.inl (ih a b ha hb)
    · exact Or.inr ⟨a^^^b', ih a b' ha hb, by ac_rfl⟩
    · exact Or.inr ⟨a'^^^b, ih a' b ha hb, by ac_rfl⟩
    · refine Or.inl ?_
      have he : (c^^^a')^^^(c^^^b') = a'^^^b' := by
        calc
          _ = (a'^^^b')^^^(c^^^c) := by ac_rfl
          _ = _ := by simp
      rw [he]
      exact ih a' b' ha hb

theorem xorSpan_card_le (rows : List Form) : (xorSpan rows).card ≤ 2 ^ rows.length := by
  induction rows with
  | nil => decide
  | cons x xs ih =>
    simp only [xorSpan, List.length_cons, Nat.pow_succ]
    have h := Finset.card_union_le (s := xorSpan xs) (t := (xorSpan xs).image (x ^^^ ·))
    have h' := Finset.card_image_le (s := xorSpan xs) (f := (x ^^^ ·))
    omega

def targetRows : List Form := [1, 512, 579, 4631, 1889]
def targetSpan := xorSpan targetRows

theorem targetSpan_card : targetSpan.card = 32 := by decide

theorem targetSpan_total_zero (x : Form) (hx : x ∈ targetSpan) :
    totalQuotient x = 0 := by
  refine xorSpan_induction (P := fun x => totalQuotient x = 0)
    (by decide) (fun a b ha hb => ?_) targetRows ?_ x hx
  · rw [total_add, ha, hb, BitVec.xor_self]
    rfl
  · intro y hy
    simp [targetRows] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem every_wedge_allowed' (row : BitVec 6 × BitVec 6) :
    allowed (wedge row.1 row.2) = true := by
  exact every_wedge_allowed row.1.toFin row.2.toFin

private theorem clear_same (x row : Form) (i : Nat) (h : row.getLsbD i = true) :
    (clear x i row).getLsbD i = false := by
  unfold clear
  by_cases e : x.getLsbD i = true <;> simp_all

private theorem core_idempotent (x : Form) : coreQuotient (coreQuotient x) = coreQuotient x := by
  have h0 : (coreQuotient x).getLsbD 0 = false := by
    unfold coreQuotient
    rw [clear_other _ _ _ _ (by decide), clear_other _ _ _ _ (by decide),
      clear_same _ _ _ (by decide)]
  have h1 : (coreQuotient x).getLsbD 1 = false := by
    unfold coreQuotient
    exact clear_same _ _ _ (by decide)
  have h9 : (coreQuotient x).getLsbD 9 = false := by
    unfold coreQuotient
    rw [clear_other _ _ _ _ (by decide), clear_same _ _ _ (by decide)]
  unfold coreQuotient
  change clear (clear (clear (coreQuotient x) 0 1) 9 512) 1 66 = coreQuotient x
  simp only [clear, h0,h1,h9, Bool.false_eq_true, ite_false]

theorem total_core (x : Form) : totalQuotient (coreQuotient x) = totalQuotient x := by
  simp only [totalQuotient, core_idempotent]

private theorem impossible_two_outside_rows (r t u v : Form)
    (hneq : r ≠ t) (hr : r ≠ 0) (ht : t ≠ 0)
    (hr0 : totalQuotient r = 0) (ht0 : totalQuotient t = 0)
    (hu : totalQuotient u ≠ 0) (hv : totalQuotient v ≠ 0)
    (hR : r ∈ xorSpan [u,v]) (hT : t ∈ xorSpan [u,v]) : False := by
  have onlySum (z : Form) (hz : z ∈ xorSpan [u,v]) (hzn : z ≠ 0) (hz0 : totalQuotient z = 0) :
      z = u ^^^ v := by
    simp [xorSpan] at hz
    rcases hz with h | h | h | h
    · subst z
      exact (hu hz0).elim
    · subst z
      exact (hzn rfl).elim
    · subst z
      exact (hv hz0).elim
    · exact h
  exact hneq ((onlySum r hR hr hr0).trans (onlySum t hT ht ht0).symm)

/-- No list of at most six two-factor exterior products spans the five
quadratic output shadows. This is a statement about every factor list,
rather than a bounded search over a selected ambient subfamily. -/
theorem no_six_affine_products (factors : List (BitVec 6 × BitVec 6))
    (hlen : factors.length ≤ 6) : ¬ targetSpan ⊆ xorSpan (factors.map fun r => wedge r.1 r.2) := by
  intro htarget
  let rows := factors.map fun r => wedge r.1 r.2
  let W := xorSpan rows
  change targetSpan ⊆ W at htarget
  have hallowed (q : Form) (hq : q ∈ rows) : allowed q = true := by
    rcases List.mem_map.mp hq with ⟨f,hf,rfl⟩
    exact every_wedge_allowed' f
  have hWcard : W.card ≤ 64 := by
    refine (xorSpan_card_le rows).trans ?_
    change 2 ^ (factors.map fun r => wedge r.1 r.2).length ≤ 2 ^ 6
    rw [List.length_map]
    exact Nat.pow_le_pow_right (by decide) hlen
  have hR : (4631 : Form) ∈ W := htarget (xorSpan_mem_of_mem (by simp [targetRows]))
  have hT : (1889 : Form) ∈ W := htarget (xorSpan_mem_of_mem (by simp [targetRows]))
  have hsome : ∃ e ∈ rows, totalQuotient e ≠ 0 := by
    by_contra! hall
    have h := xorSpan_induction (P := fun x => coreQuotient x = 0)
      (by decide) (fun a b ha hb => by rw [core_add, ha,hb,BitVec.xor_self]; rfl)
      rows (fun q hq => core_zero_of_zero_key q (hallowed q hq) (hall q hq)) 4631 hR
    exact (by decide : coreQuotient (4631 : Form) ≠ 0) h
  obtain ⟨e,he,he0⟩ := hsome
  let shifted := targetSpan.image (e ^^^ ·)
  have hshifted : shifted ⊆ W := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact xorSpan_add rows e y (xorSpan_mem_of_mem he) (htarget hy)
  have hdisj : Disjoint targetSpan shifted := Finset.disjoint_left.mpr (by
    intro z hz1 hz2
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz2
    have ht := targetSpan_total_zero _ hz1
    rw [total_add, targetSpan_total_zero y hy] at ht
    change totalQuotient e ^^^ 0#15 = 0 at ht
    exact he0 (by simpa only [BitVec.xor_zero] using ht))
  have hshift_card : shifted.card = 32 := by
    rw [Finset.card_image_of_injective _ (fun a b h => (BitVec.xor_right_inj e).mp h), targetSpan_card]
  have hsubset : targetSpan ∪ shifted ⊆ W := Finset.union_subset htarget hshifted
  have hwhole : targetSpan ∪ shifted = W := by
    apply Finset.eq_of_subset_of_card_le hsubset
    rw [Finset.card_union_of_disjoint hdisj, targetSpan_card, hshift_card]
    exact hWcard
  have hform (x : Form) (hx : x ∈ W) (hx0 : totalQuotient x ≠ 0) :
      totalQuotient x = totalQuotient e := by
    rw [← hwhole] at hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (hx0 (targetSpan_total_zero x h)).elim
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      rw [total_add, targetSpan_total_zero y hy]
      exact @BitVec.xor_zero 15 (totalQuotient e)
  have hTwo :
      ∃ f ∈ rows, totalQuotient f ≠ 0 ∧
      ∀ q ∈ rows, coreQuotient q = 0 ∨ coreQuotient q = coreQuotient e ∨
        coreQuotient q = coreQuotient f := by
    by_cases hs : ∃ f ∈ rows, totalQuotient f ≠ 0 ∧ coreQuotient f ≠ coreQuotient e
    · obtain ⟨f,hf,hf0,hfe⟩ := hs
      refine ⟨f,hf,hf0,?_⟩
      intro q hq
      by_cases hq0 : totalQuotient q = 0
      · exact Or.inl (core_zero_of_zero_key q (hallowed q hq) hq0)
      · have hqt := hform q (xorSpan_mem_of_mem hq) hq0
        have hft := hform f (xorSpan_mem_of_mem hf) hf0
        rcases at_most_two_signatures q e f (hallowed q hq) (hallowed e he)
          (hallowed f hf) hqt (hqt.trans hft.symm) with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact (hfe h.symm).elim
    · refine ⟨e,he,he0,?_⟩
      intro q hq
      by_cases hq0 : totalQuotient q = 0
      · exact Or.inl (core_zero_of_zero_key q (hallowed q hq) hq0)
      · exact Or.inr (Or.inl (by_contra fun hqne => hs ⟨q,hq,hq0,hqne⟩))
  obtain ⟨f,hf,hf0,hTwo⟩ := hTwo
  let reduced := [coreQuotient e,coreQuotient f]
  have hReduced (x : Form) (hx : x ∈ W) : coreQuotient x ∈ xorSpan reduced := by
    refine xorSpan_induction (P := fun x => coreQuotient x ∈ xorSpan reduced) ?_
      (fun a b ha hb => ?_) rows ?_ x hx
    · change (0 : Form) ∈ xorSpan reduced
      exact xorSpan_zero reduced
    · rw [core_add]
      exact xorSpan_add reduced _ _ ha hb
    · intro q hq
      rcases hTwo q hq with h | h | h <;> rw [h]
      · exact xorSpan_zero reduced
      · exact xorSpan_mem_of_mem (by simp [reduced])
      · exact xorSpan_mem_of_mem (by simp [reduced])
  exact impossible_two_outside_rows (coreQuotient 4631) (coreQuotient 1889)
    _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rwa [total_core]) (by rwa [total_core]) (hReduced _ hR) (hReduced _ hT)

end UnrestrictedBooleanMul.RankOneGapCertificate

#print axioms UnrestrictedBooleanMul.RankOneGapCertificate.every_wedge_allowed
#print axioms UnrestrictedBooleanMul.RankOneGapCertificate.certificate_no_three_codes
#print axioms UnrestrictedBooleanMul.RankOneGapCertificate.total_code_determine_core

#print axioms UnrestrictedBooleanMul.RankOneGapCertificate.at_most_two_signatures
#print axioms UnrestrictedBooleanMul.RankOneGapCertificate.core_zero_of_zero_key

#print axioms UnrestrictedBooleanMul.RankOneGapCertificate.no_six_affine_products
