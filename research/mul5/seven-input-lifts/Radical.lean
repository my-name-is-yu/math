import Witness

namespace SevenInputLifts.Radical
abbrev V := BitVec 7
abbrev Sig := BitVec 6

private theorem pigeon (f : V → Sig) : ∃ x y, x ≠ y ∧ f x = f y := by
  classical
  apply Classical.byContradiction
  intro h
  have inj : ∀ a b : Fin 128, (f (.ofFin a)).toFin = (f (.ofFin b)).toFin → a = b := by
    intro a b eq
    apply Classical.byContradiction
    intro ne
    apply h
    refine ⟨.ofFin a, .ofFin b, ?_, ?_⟩
    · intro eq'; exact ne (congrArg BitVec.toFin eq')
    · exact BitVec.eq_of_toFin_eq eq
  let g := fun a : Fin 128 => (f (.ofFin a)).toFin
  have hn : ((List.finRange 128).map g).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange 128).imp (fun hn heq => hn (inj _ _ heq)))
  have hn' := hn.length_le_of_subset (l₂ := List.finRange 64) (fun x _ => List.mem_finRange x)
  simp at hn'


abbrev Tag := BitVec 3

private theorem sig_zero_bit (i : Nat) : (0 : Sig).getLsbD i = false := @BitVec.getLsbD_zero 6 i

def parity (x : Sig) := x[0] ^^ x[1] ^^ x[2] ^^ x[3] ^^ x[4] ^^ x[5]

def gatePolar (lx rx ly ry : Sig) := (lx &&& ry) ^^^ (rx &&& ly)

def mask (v : Tag) (a b c : Sig) :=
  (if v[0] then a else 0) ^^^ (if v[1] then b else 0) ^^^ (if v[2] then c else 0)

def word (v : Tag) (x : V) : Bool :=
  let t := SevenInputLifts.target x.toFin
  (v[0] && t.1) ^^ (v[1] && t.2.1) ^^ (v[2] && t.2.2)

def polar (v : Tag) (x y : V) := word v x ^^ word v y ^^ word v (x ^^^ y) ^^ word v 0

def radical (v : Tag) : V :=
  match v.toNat with
  | 1 => 103 | 2 => 104 | 3 => 87 | 4 => 64 | 5 => 127 | 6 => 112 | 7 => 79 | _ => 0

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem radical_data : ∀ (v : Fin 8) (d : Fin 128),
    v.val = 0 ∨ d.val = 0 ∨ BitVec.ofFin d = radical (.ofFin v) ∨
    [1,2,4,8,16,32,64].any (polar (.ofFin v) (.ofFin d)) = true := by decide

private theorem unique_rad (v : Tag) (hv : v ≠ 0) (d : V) (hd : d ≠ 0)
    (kernel : ∀ x, polar v d x = false) : d = radical v := by
  rcases radical_data v.toFin d.toFin with h | h | h | h
  · exact False.elim (hv (BitVec.eq_of_toNat_eq h))
  · exact False.elim (hd (BitVec.eq_of_toNat_eq h))
  · exact h
  · simp [kernel] at h

private theorem nonzero_rad : ∀ (v : Fin 8), v.val ≠ 0 → radical (.ofFin v) ≠ 0 := by decide

-- When the selected row has fewer than three pairs, a spare slot carries
-- the top input bit. A zero signature then also forces that bit to vanish.
private def slot (m x : Sig) (t : Bool) (k : Nat) :=
  match ((List.range 6).filter m.getLsbD)[k]? with
  | none => t
  | some i => x.getLsbD i

private def threeBits (a b c : Bool) : Tag :=
  (BitVec.ofBool c) ++ (BitVec.ofBool b) ++ (BitVec.ofBool a)

private def group (m x : Sig) (t : Bool) :=
  threeBits (slot m x t 0) (slot m x t 1) (slot m x t 2)

private def pack (m a b : Sig) (t : Bool) : Sig := group m a t ++ group m b t

private theorem slot_linear (m a b : Sig) (u v : Bool) (k : Nat) :
    slot m (a ^^^ b) (u ^^ v) k = (slot m a u k ^^ slot m b v k) := by
  unfold slot
  split <;> simp

private theorem bits_linear (a b c d e f : Bool) :
    threeBits (a ^^ d) (b ^^ e) (c ^^ f) = threeBits a b c ^^^ threeBits d e f := by
  decide +revert

private theorem group_linear (m a b : Sig) (u v : Bool) :
    group m (a ^^^ b) (u ^^ v) = group m a u ^^^ group m b v := by
  simp only [group, slot_linear, bits_linear]

private theorem pack_linear (m a b c d : Sig) (e f : Bool) :
    pack m (a ^^^ c) (b ^^^ d) (e ^^ f) = (pack m a b e ^^^ pack m c d f) := by
  simp only [pack, group_linear]
  exact (@BitVec.xor_append 3 3 _ _ _ _).symm

private theorem group_zero_table : ∀ (m a : Fin 64) (t : Bool),
    group (.ofFin m) (.ofFin a) t = 0 → (BitVec.ofFin (w := 6) m).cpop ≤ 3 →
    BitVec.ofFin (w := 6) m &&& BitVec.ofFin a = 0 ∧ ((BitVec.ofFin (w := 6) m).cpop = 3 ∨ t = false) := by decide

private theorem pack_zero (m a b : Sig) (t : Bool) (hz : pack m a b t = 0)
    (hw : m.cpop ≤ 3) : m &&& (a ||| b) = 0 ∧ (m.cpop = 3 ∨ t = false) := by
  have hsplit : ∀ x y : Fin 8, (BitVec.ofFin (w := 3) x ++ BitVec.ofFin (w := 3) y) = (0 : Sig) →
      BitVec.ofFin x = (0 : Tag) ∧ BitVec.ofFin y = (0 : Tag) := by decide
  obtain ⟨ha,hb⟩ := hsplit (group m a t).toFin (group m b t).toFin hz
  obtain ⟨ma, hc⟩ := group_zero_table m.toFin a.toFin t ha hw
  obtain ⟨mb, _⟩ := group_zero_table m.toFin b.toFin t hb hw
  change m &&& a = 0 at ma
  change m &&& b = 0 at mb
  exact ⟨by rw [BitVec.and_or_distrib_left, ma, mb]; decide, hc⟩

private theorem no_bit (m a b c d : Bool) (h : (m && (a || b)) = false) :
    (m && ((a && d) ^^ (b && c))) = false := by decide +revert

private theorem mask_annihilates (m a b c d : Sig) (h : m &&& (a ||| b) = 0) :
    parity (m &&& gatePolar a b c d) = false := by
  suffices z : m &&& gatePolar a b c d = 0 by rw [z]; decide
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i _
  have hh := congrArg (fun z : Sig => z.getLsbD i) h
  simp only [gatePolar, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor,
    sig_zero_bit] at hh ⊢
  exact no_bit _ _ _ _ _ hh

def Linear (l : V → Sig) := ∀ x y, l (x ^^^ y) = l x ^^^ l y

/-- A putative three-product representation of any nonzero component has
a nontrivial common factor kernel. Its only possible nonzero member is rad v.
The nonzero radical supplies one padding bit for rows using fewer than three products. -/
structure PolarData where
  form : Tag → V → V → Bool
  rad : Tag → V
  unique : ∀ v, v ≠ 0 → ∀ d, d ≠ 0 → (∀ x, form v d x = false) → d = rad v
  nonzero : ∀ v, v ≠ 0 → rad v ≠ 0

private theorem row_constraint (D : PolarData) (v : Tag) (hv : v ≠ 0) (m : Sig) (l r : V → Sig)
    (ll : Linear l) (lr : Linear r)
    (rep : ∀ x y, D.form v x y = parity (m &&& gatePolar (l x) (r x) (l y) (r y))) :
    3 ≤ m.cpop ∧ (m.cpop = 3 → m &&& (l (D.rad v) ||| r (D.rad v)) = 0) := by
  by_cases hw : m.cpop ≤ 3
  · have bits : ∀ d : Fin 128, (BitVec.ofFin d : V) ≠ 0 →
        ∃ j : Fin 7, (BitVec.ofFin d : V).getLsbD j = true := by decide
    obtain ⟨j,hbit⟩ := bits (D.rad v).toFin (D.nonzero v hv)
    let g := fun x : V => pack m (l x) (r x) (x.getLsbD j)
    obtain ⟨a,b,hne,he⟩ := pigeon g
    have nz : a ^^^ b ≠ 0 := fun eq => hne (BitVec.xor_eq_zero_iff.mp eq)
    have z : pack m (l (a ^^^ b)) (r (a ^^^ b)) ((a ^^^ b).getLsbD j) = 0 := by
      change pack m (l a) (r a) (a.getLsbD j) = pack m (l b) (r b) (b.getLsbD j) at he
      rw [ll, lr, BitVec.getLsbD_xor, pack_linear, he]
      simp
    obtain ⟨hits, count⟩ := pack_zero _ _ _ _ z hw
    have eq := D.unique v hv (a ^^^ b) nz (fun x => by
      rw [rep]; exact mask_annihilates _ _ _ _ _ hits)
    rw [eq] at hits count
    change (D.rad v).getLsbD j = true at hbit
    have three : m.cpop = 3 := count.elim id (fun h => Bool.noConfusion (hbit.symm.trans h))
    exact ⟨by rw [three]; exact BitVec.le_refl _, fun _ => hits⟩
  · have order : ∀ n : Fin 64, ¬ (BitVec.ofFin n : Sig) ≤ 3 →
        3 ≤ (BitVec.ofFin n : Sig) ∧ ((BitVec.ofFin n : Sig) = 3 → False) := by decide
    obtain ⟨le,ne⟩ := order m.cpop.toFin hw
    exact ⟨le, fun he => (ne he).elim⟩



structure Star where
  a : Tag
  b : Tag
  c : Tag
  d : Tag

-- Four nonzero combinations pairing to one with each possible missing column.
def star (i : Fin 7) : Star :=
  match i.val with
  | 0 => ⟨1, 3, 5, 7⟩
  | 1 => ⟨2, 3, 6, 7⟩
  | 2 => ⟨1, 2, 5, 6⟩
  | 3 => ⟨4, 5, 6, 7⟩
  | 4 => ⟨1, 3, 4, 6⟩
  | 5 => ⟨2, 3, 4, 5⟩
  | _ => ⟨1, 2, 4, 7⟩

private abbrev tripleRows (s : Star) (a b c : Sig) : Prop :=
  (mask s.a a b c).cpop = 3 ∧ (mask s.b a b c).cpop = 3 ∧
  (mask s.c a b c).cpop = 3 ∧ (mask s.d a b c).cpop = 3

private def maskBit (i : Tag) (a b c : Bool) :=
  (i[0] && a) ^^ (i[1] && b) ^^ (i[2] && c)

private theorem bit_of_mask (i : Tag) (a b c : Sig) (k : Nat) :
    (mask i a b c).getLsbD k = maskBit i (a.getLsbD k) (b.getLsbD k) (c.getLsbD k) := by
  unfold mask maskBit
  cases hi : i[0] <;> cases hj : i[1] <;> cases hk : i[2] <;> simp [*]

private def label (i : Fin 7) : Tag := BitVec.ofNat 3 (i.val+1)

private theorem missing (col : Fin 6 → Tag) : ∃ i, ∀ j, col j ≠ label i := by
  classical
  apply Classical.byContradiction
  intro fail
  let labels := (List.finRange 7).map label
  let cols := (List.finRange 6).map col
  have nd : labels.Nodup := by decide
  have sub : labels ⊆ cols := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    apply Classical.byContradiction
    intro h
    exact fail ⟨i, fun j eq => h (List.mem_map.mpr ⟨j, List.mem_finRange _, eq⟩)⟩
  have bad := nd.length_le_of_subset sub
  simp [labels,cols] at bad

private def bitVal (b : Bool) : Nat := if b then 1 else 0
private def weightN (m : Sig) :=
  bitVal (m.getLsbD 0) + bitVal (m.getLsbD 1) + bitVal (m.getLsbD 2) +
  bitVal (m.getLsbD 3) + bitVal (m.getLsbD 4) + bitVal (m.getLsbD 5)
private theorem weightN_eq : ∀ v : Fin 64, (BitVec.ofFin v : Sig).cpop.toNat = weightN (.ofFin v) := by decide

private theorem choose_star (a b c : Sig) (weight : ∀ v : Tag, v ≠ 0 → 3 ≤ (mask v a b c).cpop) :
    ∃ i, tripleRows (star i) a b c := by
  obtain ⟨i, absent⟩ := missing (fun j => threeBits (a.getLsbD j) (b.getLsbD j) (c.getLsbD j))
  let s := star i
  let m := fun v => mask v a b c
  have localBound : ∀ (i : Fin 7) (p q r : Bool), threeBits p q r ≠ label i →
      bitVal (maskBit (star i).a p q r) + bitVal (maskBit (star i).b p q r) +
      bitVal (maskBit (star i).c p q r) + bitVal (maskBit (star i).d p q r) ≤ 2 := by decide
  have bound (k : Nat) (hk : k < 6) :
      bitVal ((m s.a).getLsbD k) + bitVal ((m s.b).getLsbD k) +
      bitVal ((m s.c).getLsbD k) + bitVal ((m s.d).getLsbD k) ≤ 2 := by
    simp only [m, bit_of_mask]
    exact localBound i _ _ _ (absent ⟨k,hk⟩)
  have total : weightN (m s.a) + weightN (m s.b) + weightN (m s.c) + weightN (m s.d) ≤ 12 := by
    have h0 := bound 0 (by decide)
    have h1 := bound 1 (by decide)
    have h2 := bound 2 (by decide)
    have h3 := bound 3 (by decide)
    have h4 := bound 4 (by decide)
    have h5 := bound 5 (by decide)
    unfold weightN
    omega
  have vertices : ∀ k, (star k).a ≠ 0 ∧ (star k).b ≠ 0 ∧ (star k).c ≠ 0 ∧ (star k).d ≠ 0 := by decide
  obtain ⟨ha,hb,hc,hd⟩ := vertices i
  have lower (v : Tag) (hv : v ≠ 0) : 3 ≤ weightN (m v) := by
    rw [← weightN_eq (m v).toFin]
    exact weight v hv
  have h1 := lower s.a ha
  have h2 := lower s.b hb
  have h3 := lower s.c hc
  have h4 := lower s.d hd
  have convert (v : Tag) (h : weightN (m v) = 3) : (m v).cpop = 3 := by
    apply BitVec.eq_of_toNat_eq
    exact (weightN_eq (m v).toFin).trans h
  exact ⟨i, convert s.a (by omega), convert s.b (by omega), convert s.c (by omega), convert s.d (by omega)⟩

private theorem star_labels : ∀ i, let s := star i
    s.a ≠ 0 ∧ s.b ≠ 0 ∧ s.c ≠ 0 ∧ s.d ≠ 0 ∧
    s.a ^^^ s.b ^^^ s.c ^^^ s.d = 0 := by decide

private theorem star_data : ∀ i, let s := star i
    radical s.a ^^^ radical s.b ^^^ radical s.c = radical s.d ∧
    polar s.a (radical s.b) (radical s.c) = true := by decide

private theorem mask_relation (a b c : Sig) (i j k t : Tag) (sum : i ^^^ j ^^^ k ^^^ t = 0) :
    mask i a b c ^^^ mask j a b c ^^^ mask k a b c ^^^ mask t a b c = 0 := by
  have h : ∀ (i j k t : Fin 8) (p q r : Bool),
      BitVec.ofFin i ^^^ BitVec.ofFin j ^^^ BitVec.ofFin k ^^^ BitVec.ofFin t = (0 : Tag) →
      (maskBit (.ofFin i) p q r ^^ maskBit (.ofFin j) p q r ^^
       maskBit (.ofFin k) p q r ^^ maskBit (.ofFin t) p q r) = false := by decide
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro x _
  simp only [BitVec.getLsbD_xor, sig_zero_bit, bit_of_mask]
  exact h i.toFin j.toFin k.toFin t.toFin _ _ _ sum

private theorem linear_relation (l : V → Sig) (h : Linear l) (a b c d : V)
    (sum : a ^^^ b ^^^ c = d) : l a ^^^ l b ^^^ l c ^^^ l d = 0 := by
  rw [← sum, h, h]
  simp

private theorem edge_polar (ma mb mc md xa xb xc xd ya yb yc yd : Sig)
    (ms : ma ^^^ mb ^^^ mc ^^^ md = 0) (xs : xa ^^^ xb ^^^ xc ^^^ xd = 0)
    (ys : ya ^^^ yb ^^^ yc ^^^ yd = 0)
    (ha : ma &&& (xa ||| ya) = 0) (hb : mb &&& (xb ||| yb) = 0)
    (hc : mc &&& (xc ||| yc) = 0) (hd : md &&& (xd ||| yd) = 0) :
    parity (ma &&& gatePolar xb yb xc yc) = false := by
  have bit : ∀ (m n o p a b c d e f g h : Bool),
      (m ^^ n ^^ o ^^ p) = false → (a ^^ b ^^ c ^^ d) = false → (e ^^ f ^^ g ^^ h) = false →
      (m && (a || e)) = false → (n && (b || f)) = false →
      (o && (c || g)) = false → (p && (d || h)) = false →
      (m && ((b && g) ^^ (f && c))) = false := by decide
  suffices z : ma &&& gatePolar xb yb xc yc = 0 by rw [z]; decide
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i _
  let get := fun v : Sig => v.getLsbD i
  have m := congrArg get ms
  have x := congrArg get xs
  have y := congrArg get ys
  have a := congrArg get ha
  have b := congrArg get hb
  have c := congrArg get hc
  have d := congrArg get hd
  simp only [get, gatePolar, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor,
    sig_zero_bit] at m x y a b c d ⊢
  exact bit _ _ _ _ _ _ _ _ _ _ _ _ m x y a b c d

/-- An obstruction for any seven-input triple satisfying the stated
radical identities. The six linear left and right factors are unrestricted. -/
theorem radical_obstruction (D : PolarData)
    (obstruction : ∀ i, let s := star i
      D.rad s.a ^^^ D.rad s.b ^^^ D.rad s.c = D.rad s.d ∧
      D.form s.a (D.rad s.b) (D.rad s.c) = true) (a b c : Sig) (l r : V → Sig) (ll : Linear l) (lr : Linear r)
    (rep : ∀ v x y, D.form v x y = parity (mask v a b c &&& gatePolar (l x) (r x) (l y) (r y))) : False := by
  have rows := fun v hv => row_constraint D v hv (mask v a b c) l r ll lr (rep v)
  obtain ⟨i, hrows⟩ := choose_star a b c (fun v h => (rows v h).1)
  let s := star i
  obtain ⟨ha,hb,hc,hd,ms⟩ := star_labels i
  obtain ⟨rs,nonzero⟩ := obstruction i
  obtain ⟨wa,wb,wc,wd⟩ := hrows
  have zero := edge_polar _ _ _ _ _ _ _ _ _ _ _ _ (mask_relation a b c _ _ _ _ ms)
    (linear_relation l ll _ _ _ _ rs) (linear_relation r lr _ _ _ _ rs)
    ((rows s.a ha).2 wa) ((rows s.b hb).2 wb) ((rows s.c hc).2 wc) ((rows s.d hd).2 wd)
  have actual := rep s.a (D.rad s.b) (D.rad s.c)
  exact Bool.noConfusion (nonzero.symm.trans (actual.trans zero))


private theorem scalar_add (m a b : Sig) :
    parity (m &&& (a ^^^ b)) = (parity (m &&& a) ^^ parity (m &&& b)) := by
  have dist : m &&& (a ^^^ b) = (m &&& a) ^^^ (m &&& b) := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases m.getLsbD i <;> simp
  rw [dist]
  unfold parity
  simp only [BitVec.getElem_xor]
  simp only [Bool.xor_assoc, Bool.xor_left_comm]

private theorem product_derivative (a b c d u v : Sig) :
    ((a ^^^ u) &&& (b ^^^ v)) ^^^ ((c ^^^ u) &&& (d ^^^ v)) ^^^
    ((a ^^^ c ^^^ u) &&& (b ^^^ d ^^^ v)) ^^^ (u &&& v) = gatePolar a b c d := by
  have alg : ∀ (a b c d u v : Bool),
      (((a ^^ u) && (b ^^ v)) ^^ ((c ^^ u) && (d ^^ v)) ^^
      ((a ^^ c ^^ u) && (b ^^ d ^^ v)) ^^ (u && v)) = ((a && d) ^^ (b && c)) := by decide
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i _
  simp only [gatePolar, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  exact alg _ _ _ _ _ _

private theorem affine_cancels (a b c d i j k t : Bool)
    (h : (i ^^ j ^^ k ^^ t) = false) :
    ((a ^^ i) ^^ (b ^^ j) ^^ (c ^^ k) ^^ (d ^^ t)) = (a ^^ b ^^ c ^^ d) := by
  decide +revert

def component (v t : Tag) := (v[0] && t[0]) ^^ (v[1] && t[1]) ^^ (v[2] && t[2])

def targetVector (x : V) :=
  let t := SevenInputLifts.target x.toFin
  threeBits t.1 t.2.1 t.2.2

def readout (a b c gate : Sig) :=
  threeBits (parity (a &&& gate)) (parity (b &&& gate)) (parity (c &&& gate))

private theorem word_vector : ∀ (i : Fin 8) (x : Fin 128),
    word (.ofFin i) (.ofFin x) = component (.ofFin i) (targetVector (.ofFin x)) := by decide

private theorem component_add (v a b : Tag) :
    component v (a ^^^ b) = (component v a ^^ component v b) := by
  have table : ∀ i a b : Fin 8, component (.ofFin i) (.ofFin a ^^^ .ofFin b) =
      (component (.ofFin i) (.ofFin a) ^^ component (.ofFin i) (.ofFin b)) := by decide
  exact table v.toFin a.toFin b.toFin

private theorem scalar_add_left (m a b : Sig) : parity ((a ^^^ b) &&& m) =
    (parity (a &&& m) ^^ parity (b &&& m)) := by
  rw [BitVec.and_comm (a ^^^ b) m, BitVec.and_comm a m, BitVec.and_comm b m, scalar_add]

private theorem component_readout (v : Tag) (a b c g : Sig) :
    component v (readout a b c g) = parity (mask v a b c &&& g) := by
  have bits : ∀ (i : Fin 8) (x y z : Bool), component (.ofFin i) (threeBits x y z) =
      ((((BitVec.ofFin i : Tag)[0] && x) ^^ ((BitVec.ofFin i : Tag)[1] && y)) ^^
      ((BitVec.ofFin i : Tag)[2] && z)) := by decide
  unfold readout mask
  rw [bits v.toFin, scalar_add_left, scalar_add_left]
  have z : parity 0#6 = false := by decide
  change ((((v[0] && _) ^^ (v[1] && _)) ^^ (v[2] && _))) = _
  cases v[0] <;> cases v[1] <;> cases v[2] <;> simp [z]

def vectorPolar (f : V → Tag) (i : Tag) (x y : V) :=
  component i (f x) ^^ component i (f y) ^^ component i (f (x ^^^ y)) ^^ component i (f 0)

/-- A physical six-AND lower bound for any triple carrying a radical
obstruction. Every pair of affine factors and every affine output adjustment
are allowed. Shorter representations can be padded by zero products. -/
theorem flat_lower_of_radicals (D : PolarData) (f : V → Tag)
    (compat : ∀ i x y, D.form i x y = vectorPolar f i x y)
    (obstruction : ∀ i, let s := star i
      D.rad s.a ^^^ D.rad s.b ^^^ D.rad s.c = D.rad s.d ∧
      D.form s.a (D.rad s.b) (D.rad s.c) = true)
    (a b c u v : Sig) (l r : V → Sig) (ll : Linear l) (lr : Linear r)
    (offset : V → Tag) (affine : ∀ x y, offset x ^^^ offset y ^^^ offset (x ^^^ y) ^^^ offset 0 = 0)
    (computes : ∀ x, f x = readout a b c ((l x ^^^ u) &&& (r x ^^^ v)) ^^^ offset x) : False := by
  apply radical_obstruction D obstruction a b c l r ll lr
  have rep (i x) : component i (f x) =
      (parity (mask i a b c &&& ((l x ^^^ u) &&& (r x ^^^ v))) ^^ component i (offset x)) := by
    rw [computes, component_add, component_readout]
  have aff (i x y) :
      (component i (offset x) ^^ component i (offset y) ^^ component i (offset (x ^^^ y)) ^^
       component i (offset 0)) = false := by
    rw [← component_add, ← component_add, ← component_add, affine]
    have h : ∀ t : Fin 8, component (.ofFin t) 0 = false := by decide
    exact h i.toFin
  intro i x y
  have l0 : l 0 = 0 := by have z := ll 0 0; simpa using z
  have r0 : r 0 = 0 := by have z := lr 0 0; simpa using z
  rw [compat]
  unfold vectorPolar
  rw [rep i x, rep i y, rep i (x ^^^ y), rep i 0, affine_cancels _ _ _ _ _ _ _ _ (aff i x y)]
  rw [ll x y, lr x y, l0, r0]
  have zeroXor (s : Sig) : (0 : Sig) ^^^ s = s := @BitVec.zero_xor 6 s
  rw [zeroXor, zeroXor, ← scalar_add, ← scalar_add, ← scalar_add, product_derivative]

/-- The literal slope-283 target of Witness.lean has no six-product affine circuit. -/
theorem no_six_flat_circuit (a b c u v : Sig) (l r : V → Sig) (ll : Linear l) (lr : Linear r)
    (offset : V → Tag) (affine : ∀ x y, offset x ^^^ offset y ^^^ offset (x ^^^ y) ^^^ offset 0 = 0)
    (computes : ∀ x, targetVector x = readout a b c ((l x ^^^ u) &&& (r x ^^^ v)) ^^^ offset x) : False := by
  let D : PolarData := ⟨polar, radical, unique_rad, fun v h => nonzero_rad v.toFin (fun z => h (BitVec.eq_of_toNat_eq z))⟩
  apply flat_lower_of_radicals D targetVector _ star_data a b c u v l r ll lr offset affine computes
  intro i x y
  change polar i x y = vectorPolar targetVector i x y
  unfold polar vectorPolar
  rw [word_vector i.toFin x.toFin, word_vector i.toFin y.toFin,
      word_vector i.toFin (x ^^^ y).toFin, word_vector i.toFin (0 : V).toFin]

#print axioms flat_lower_of_radicals
#print axioms no_six_flat_circuit
end SevenInputLifts.Radical
