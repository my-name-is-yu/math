import BooleanShadows
import FiveGateSelection
import FiveBlockModel

/-! Six-input truth tables versus semantic affine-product shadows. -/
namespace FiveShadowBridge

open BooleanShadows FiveGateSelection
abbrev B := Fin 6 → F

def bit (b : Bool) : F := if b then 1 else 0

@[simp] theorem bit_true : bit true = 1 := rfl

def code (x : B) : BitVec 6 :=
  BitVec.ofBoolListLE [decide (x 0 = 1), decide (x 1 = 1), decide (x 2 = 1),
    decide (x 3 = 1), decide (x 4 = 1), decide (x 5 = 1)]

def point (b : BitVec 6) : B := fun j => bit (b.getLsbD j)

theorem point_code (x : B) : point (code x) = x := by
  have hc : ∀ t : F, bit (decide (t = 1)) = t := by decide
  funext j
  fin_cases j <;> simp only [point,code,BitVec.getLsb_ofBoolListLE] <;> exact hc _

theorem code_point (b : BitVec 6) : code (point b) = b := by
  revert b; decide

def eval (t : Table) : B → F := fun x => bit (t.getLsbD (code x).toNat)
def shadow (t : Table) : Shadow B := (affines B).mkQ (eval t)

theorem eval_add (a b : Table) : eval (a ^^^ b) = eval a + eval b := by
  funext x
  have h : ∀ u v : Bool, bit (u ^^ v) = bit u + bit v := by decide
  simp [eval, h]

theorem eval_mul (a b : Table) : eval (a &&& b) = eval a * eval b := by
  funext x
  have h : ∀ u v : Bool, bit (u && v) = bit u * bit v := by decide
  simp [eval, h]

theorem eval_injective : Function.Injective eval := by
  intro a b e
  ext i hi
  have eq := congrFun e (point (BitVec.ofNat 6 i))
  have h : (BitVec.ofNat 6 i).toNat = i := Nat.mod_eq_of_lt hi
  have inj : Function.Injective bit := by decide
  exact inj (by simpa [eval,code_point,h,BitVec.getLsbD_eq_getElem] using eq)

def basisVector (j : Fin 6) : B := Pi.single j 1

private theorem expand (x : B) : x =
    x 0 • basisVector 0 + x 1 • basisVector 1 + x 2 • basisVector 2 +
    x 3 • basisVector 3 + x 4 • basisVector 4 + x 5 • basisVector 5 := by
  ext j; fin_cases j <;> simp [basisVector, Pi.single_apply]

set_option maxRecDepth 32768 in
private theorem aff_table : ∀ (r x : Fin 64) (c : Bool),
    bit ((aff (.ofFin r) c).getLsbD x.val) =
      let u := point (.ofFin r)
      let v := point (.ofFin x)
      v 0 * u 0 + v 1 * u 1 + v 2 * u 2 + v 3 * u 3 + v 4 * u 4 + v 5 * u 5 + bit c := by
  intro r x c
  have hx : ∀ u v : Bool, bit (u ^^ v) = bit u + bit v := by decide
  have get (r : Table) (u : Bool) : bit ((if u then r else 0 : Table).getLsbD x.val) =
      bit (r.getLsbD x.val) * bit u := by cases u <;> simp [bit]
  have cols : ∀ j : Fin 64,
    (0xffffffffffffffff : Table).getLsbD j.val = true ∧
    (0xaaaaaaaaaaaaaaaa : Table).getLsbD j.val = (BitVec.ofFin j : BitVec 6).getLsbD 0 ∧
    (0xcccccccccccccccc : Table).getLsbD j.val = (BitVec.ofFin j : BitVec 6).getLsbD 1 ∧
    (0xf0f0f0f0f0f0f0f0 : Table).getLsbD j.val = (BitVec.ofFin j : BitVec 6).getLsbD 2 ∧
    (0xff00ff00ff00ff00 : Table).getLsbD j.val = (BitVec.ofFin j : BitVec 6).getLsbD 3 ∧
    (0xffff0000ffff0000 : Table).getLsbD j.val = (BitVec.ofFin j : BitVec 6).getLsbD 4 ∧
    (0xffffffff00000000 : Table).getLsbD j.val = (BitVec.ofFin j : BitVec 6).getLsbD 5 := by decide
  obtain ⟨a,b,d,e,f,g,h⟩ := cols x
  have toggle : aff (.ofFin r) c = ((if c then (0xffffffffffffffff : Table) else 0) ^^^ lin (.ofFin r)) := by
    change (if c then ~~~lin (.ofFin r) else lin (.ofFin r)) =
      ((if c then BitVec.allOnes 64 else 0) ^^^ lin (.ofFin r))
    cases c with
    | false => simp
    | true => exact BitVec.allOnes_xor.symm
  rw [toggle]
  simp only [lin, BitVec.getLsbD_xor,hx,get,a,b,d,e,f,g,h,point,
    ← BitVec.getLsbD_eq_getElem, bit_true]
  ring_nf
  rfl


theorem encode_affine {f : B → F} (hf : f ∈ affines B) :
    ∃ (r : BitVec 6) (c : Bool), eval (aff r c) = f := by
  obtain ⟨l,c,h⟩ := hf
  let coeff : B := fun i => l (basisVector i)
  let cb := decide (c = 1)
  have hc : bit cb = c := (by decide : ∀ c : F, bit (decide (c=1)) = c) c
  refine ⟨code coeff,cb,?_⟩
  funext x
  change bit ((aff (code coeff) cb).getLsbD (code x).toNat) = f x
  have ha := aff_table (code coeff).toFin (code x).toFin cb
  simp only [BitVec.ofFin_toFin,point_code] at ha
  change bit ((aff (code coeff) cb).getLsbD (code x).toFin.val) = f x
  rw [ha,h,hc]
  have hl := congrArg l (expand x)
  simp only [map_add, map_smul, smul_eq_mul] at hl
  exact congrArg (fun t : F => t + c) hl.symm

theorem encode_product {q : Shadow B} (hq : IsProduct B q) :
    ∃ p : Gate, shadow p.table = q := by
  obtain ⟨f,hf,g,hg,rfl⟩ := hq
  obtain ⟨a,c,ea⟩ := encode_affine hf
  obtain ⟨b,d,eb⟩ := encode_affine hg
  exact ⟨⟨a,b,c,d⟩, by simp [shadow, Gate.table,eval_mul,ea,eb]; rfl⟩


theorem target_eval (i : Fin 5) : eval (target i) = FiveBlock.H i := by
  have table : ∀ j : Fin 5, ∀ n : Fin 64,
      bit ((target j).getLsbD n.val) = FiveBlock.H j (point (.ofFin n)) := by decide
  funext x
  have h := table i (code x).toFin
  simpa only [eval,BitVec.ofFin_toFin,point_code] using h

theorem target_shadow (i : Fin 5) : shadow (target i) = FiveBlock.output i := by
  simp [shadow, FiveBlock.output, target_eval]

theorem shadow_add (a b : Table) : shadow (a ^^^ b) = shadow a + shadow b := by
  simp only [shadow, eval_add, map_add]

def bank (gs : List Gate) : Submodule F (Shadow B) where
  carrier := {v | ∃ t, Readout gs t ∧ shadow t = v}
  zero_mem' := by
    refine ⟨aff 0 false,.affine _ _,?_⟩
    have eq : eval (aff 0 false) = 0 := by funext x; simp [eval, aff, lin, bit]
    unfold shadow; rw [eq,map_zero]
  add_mem' := by
    rintro a b ⟨t,ht,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨_, .add ht hw, shadow_add t w⟩
  smul_mem' := by
    rintro a v ⟨t,ht,rfl⟩
    have two : ∀ a : F, a = 0 ∨ a = 1 := by decide
    rcases two a with rfl | rfl
    · refine ⟨aff 0 false,.affine _ _,?_⟩
      have eq : eval (aff 0 false) = 0 := by funext x; simp [eval, aff, lin, bit]
      unfold shadow; rw [eq,map_zero]; simp
    · exact ⟨_,ht,by simp⟩

theorem readout_of_span {n : ℕ} (gs : Fin n → Gate) (t : Table)
    (h : shadow t ∈ Submodule.span F (Set.range (fun j => shadow (gs j).table))) :
    Readout (List.ofFn gs) t := by
  let bank := bank (List.ofFn gs)
  have inc : Submodule.span F (Set.range (fun j => shadow (gs j).table)) ≤ bank := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨j,rfl⟩
    exact ⟨_,.gate (by simp),rfl⟩
  obtain ⟨w,hw,e⟩ := inc h
  have zero : shadow (t ^^^ w) = 0 := by
    rw [shadow_add, e]
    have p (v : Shadow B) : v + v = 0 := by
      have z : (1 + 1 : F) = 0 := by decide
      calc v + v = (1+1 : F) • v := by rw [add_smul,one_smul]
           _ = 0 := by rw [z,zero_smul]
    exact p _
  have affeq : eval (t ^^^ w) ∈ affines B := by
    exact (Submodule.Quotient.mk_eq_zero _).mp zero
  obtain ⟨r,c,he⟩ := encode_affine affeq
  have ta := eval_injective he
  have hcancel : (t ^^^ w) ^^^ w = t := by simp [BitVec.xor_assoc]
  rw [← hcancel, ← ta]
  exact .add (.affine _ _) hw


section Labels
variable (hadd : ∀ a b : Table, label (a ^^^ b) = label a ^^^ label b)
  (haff : ∀ (r : BitVec 6) (c : Bool), label (aff r c) = 0)
  (htarget : ∀ i : Fin 5, label (target i) = 0)

include hadd haff in
theorem label_well_defined (a b : Table) (h : shadow a = shadow b) : label a = label b := by
  have reduced : eval (a ^^^ b) ∈ affines B := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change shadow (a ^^^ b) = 0
    rw [shadow_add, h]
    have z : (1+1 : F) = 0 := by decide
    calc shadow b + shadow b = (1+1 : F) • shadow b := by rw [add_smul,one_smul]
         _ = 0 := by rw [z,zero_smul]
  obtain ⟨r,c,e⟩ := encode_affine reduced
  have e' := congrArg label (eval_injective e)
  rw [hadd, haff] at e'
  simpa [BitVec.xor_assoc] using (congrArg (fun z => z ^^^ label b) e').symm

def labelSpace (k : Label) : Submodule F (Shadow B) where
  carrier := {v | ∃ t : Table, shadow t = v ∧ (label t = 0 ∨ label t = k)}
  zero_mem' := by
    refine ⟨aff 0 false,?_,Or.inl (haff _ _)⟩
    have e : eval (aff 0 false) = 0 := by funext x; simp [eval,aff,lin,bit]
    unfold shadow; rw [e,map_zero]
  add_mem' := by
    rintro x y ⟨t,rfl,ht⟩ ⟨w,rfl,hw⟩
    refine ⟨t ^^^ w,shadow_add _ _,?_⟩
    rw [hadd]
    rcases ht with ht|ht <;> rcases hw with hw|hw <;> simp [ht,hw]
  smul_mem' := by
    rintro c v ⟨t,rfl,h⟩
    have two : ∀ a : F, a = 0 ∨ a = 1 := by decide
    rcases two c with rfl|rfl
    · refine ⟨aff 0 false,?_, Or.inl (haff _ _)⟩
      have e : eval (aff 0 false) = 0 := by funext x; simp [eval,aff,lin,bit]
      unfold shadow; rw [e,map_zero]; simp
    · exact ⟨t,by simp,h⟩

theorem in_labelSpace (k : Label) (t : Table) :
    shadow t ∈ labelSpace hadd haff k ↔ label t = 0 ∨ label t = k := by
  constructor
  · rintro ⟨w,he,hw⟩
    exact label_well_defined hadd haff _ _ he ▸ hw
  · exact fun ht => ⟨_,rfl,ht⟩

include htarget in
theorem target_in_labelSpace (k : Label) (i : Fin 5) :
    FiveBlock.output i ∈ labelSpace hadd haff k :=
  ⟨target i, target_shadow i, Or.inl (htarget i)⟩

include hadd haff htarget in
theorem selected_outside {n : ℕ} (gs : Fin n → Shadow B)
    (hprod : ∀ i, IsProduct B (gs i)) (ht : FiveBlock.S ≤ Submodule.span F (Set.range gs))
    (select : ∀ gs : List Gate, (∀ i, Readout gs (target i)) →
      ∃ p ∈ gs, ∃ q ∈ gs, label p.table ≠ 0 ∧ label q.table ≠ 0 ∧ label p.table ≠ label q.table) :
    ∃ i j : Fin n, gs i ∉ FiveBlock.S ∧
      gs j ∉ Submodule.span F (Set.range (fun o : Option (Fin 5) =>
          o.casesOn' (gs i) FiveBlock.output)) := by
  classical
  choose g hg using fun i => encode_product (hprod i)
  have hval : (fun i => shadow (g i).table) = gs := funext hg
  obtain ⟨p,hp,q,hq,lp,lq,diff⟩ := select (List.ofFn g) (fun i => by
    apply readout_of_span
    rw [hval,target_shadow]
    exact ht (Submodule.subset_span ⟨_,rfl⟩))
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
  refine ⟨i,j,?_,?_⟩
  · intro h
    have inc : FiveBlock.S ≤ labelSpace hadd haff 0 := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨t,rfl⟩
      exact target_in_labelSpace hadd haff htarget _ _
    have hk := inc h
    rw [←hg i,in_labelSpace] at hk
    exact hk.elim lp lp
  · intro h
    let k := label (g i).table
    have inc : Submodule.span F (Set.range (fun o : Option (Fin 5) =>
        o.casesOn' (gs i) FiveBlock.output)) ≤ labelSpace hadd haff k := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨o,rfl⟩
      rcases o with _|t
      · exact ⟨_, hg i, Or.inr rfl⟩
      · exact target_in_labelSpace hadd haff htarget _ _
    have hk := inc h
    rw [←hg j,in_labelSpace] at hk
    exact hk.elim lq (Ne.symm diff)

end Labels

/-- Every semantic list of flat products computing the five outputs contains
two original gates representing independent directions beyond the outputs. -/
theorem select_distinct {n : ℕ} (gs : Fin n → Shadow B)
    (hprod : ∀ i, IsProduct B (gs i)) (ht : FiveBlock.S ≤ Submodule.span F (Set.range gs)) :
    ∃ i j : Fin n, gs i ∉ FiveBlock.S ∧
      gs j ∉ Submodule.span F (Set.range (fun o : Option (Fin 5) =>
          o.casesOn' (gs i) FiveBlock.output)) :=
  selected_outside label_add (fun r c => (aff_zero r c).1) target_zero gs hprod ht select_two

#print axioms select_distinct
end FiveShadowBridge
