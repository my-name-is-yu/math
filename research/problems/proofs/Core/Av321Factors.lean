import Core.Av321Cuts
namespace Av321Compiler
open Finset Equiv AvoidanceClasses
open Classical
noncomputable section
variable {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)

def liftOut (F : Flow A) (t : Fin (timeCount A)) (i : ↥(outs A F t)) : F.rows :=
  ⟨ri A t ⟨i.val,((outs_mem ..).1 i.property).choose⟩,((outs_mem ..).1 i.property).choose_spec⟩
def liftIn (F : Flow A) (t : Fin (timeCount A)) (j : ↥(ins A F t)) : F.cols :=
  ⟨ci A t ⟨j.val,((ins_mem ..).1 j.property).choose⟩,((ins_mem ..).1 j.property).choose_spec⟩

theorem liftOut_mono (F : Flow A) (t : Fin (timeCount A)) : StrictMono (liftOut A F t) :=
  fun i j h => Nat.add_lt_add_left (Nat.add_lt_add_left (show i.val<j.val from h) 1) _
theorem liftIn_mono (F : Flow A) (t : Fin (timeCount A)) : StrictMono (liftIn A F t) :=
  fun i j h => Nat.add_lt_add_left (show i.val<j.val from h) _

def outEquiv (F : Flow A) : (Σ t, ↥(outs A F t)) ≃ F.rows :=
  Equiv.ofBijective (fun z => liftOut A F z.1 z.2) (by
    constructor
    · rintro ⟨t,i⟩ ⟨u,j⟩ eq
      obtain ⟨rfl,h⟩ := ri_inj A (congrArg Subtype.val eq)
      congr; exact Subtype.ext (congrArg Fin.val h)
    · intro r; obtain ⟨t,i,_,eq,_⟩ := row_decode A F r
      have h : i.val ∈ outs A F t := (outs_mem ..).mpr ⟨i.isLt,eq ▸ r.property⟩
      exact ⟨⟨t,⟨i.val,h⟩⟩,Subtype.ext eq.symm⟩)

lemma matching_slice (F : Flow A) (t : Fin (timeCount A)) (i : ↥(outs A F t)) :
    ∃ j, F.matching (liftOut A F t i) = liftIn A F t j := by
  obtain ⟨u,k,j,h1,h2⟩ := row_decode A F (liftOut A F t i)
  obtain ⟨rfl,_⟩ := ri_inj A h1
  have h : j.val∈ins A F t := (ins_mem ..).mpr ⟨j.isLt,h2 ▸ (F.matching _).property⟩
  exact ⟨⟨j,h⟩,Subtype.ext h2⟩

def sliceMap (F : Flow A) (t : Fin (timeCount A)) (i : ↥(outs A F t)) : ↥(ins A F t) :=
  (matching_slice A F t i).choose

theorem slice_spec (F : Flow A) (t : Fin (timeCount A)) (i : ↥(outs A F t)) :
    F.matching (liftOut A F t i) = liftIn A F t (sliceMap A F t i) := (matching_slice ..).choose_spec

def sliceIso (F : Flow A) (t : Fin (timeCount A)) : outs A F t ≃o ins A F t :=
  StrictMono.orderIsoOfSurjective (sliceMap A F t) (fun i j lt => (liftIn_mono A F t).lt_iff_lt.mp
    (by rw [←slice_spec A F t i,←slice_spec A F t j]; exact F.matching.strictMono (liftOut_mono A F t lt)))
    (by intro j
        let c := liftIn A F t j
        let r := F.matching.symm c
        obtain ⟨u,i,k,h1,h2⟩ := row_decode A F r
        have h3 : ci A t ⟨j.val,((ins_mem ..).1 j.property).choose⟩=ci A u k := by
          change c.val=_; simpa [r] using h2
        obtain ⟨rfl,_⟩ := ci_inj A h3
        let a : ↥(outs A F t) := ⟨i.val,(outs_mem ..).mpr ⟨i.isLt,h1 ▸ r.property⟩⟩
        refine ⟨a,(liftIn_mono A F t).injective ?_⟩
        rw [←slice_spec,show liftOut A F t a=r by exact Subtype.ext h1.symm]
        exact F.matching.apply_symm_apply _)

theorem slice_weight (F : Flow A) (t : Fin (timeCount A)) :
    (∏ i : ↥(outs A F t), board A (liftOut A F t i).val (F.matching (liftOut A F t i)).val) =
      minor (program A)[t.val] (ins A F t) (outs A F t) := by
  let e := sliceIso A F t
  have h : (ins A F t).card=(outs A F t).card := by simpa using Fintype.card_congr e.symm.toEquiv
  unfold minor
  rw [dif_pos h,show ord h=e.symm from Subsingleton.elim ..]
  apply Fintype.prod_equiv e.toEquiv
  intro i
  rw [slice_spec]
  simp only [OrderIso.coe_toEquiv,OrderIso.symm_apply_apply]
  exact cell_entry A t ⟨i.val,((outs_mem ..).1 i.property).choose⟩ ⟨(e i).val,((ins_mem ..).1 (e i).property).choose⟩

theorem flow_factors (F : Flow A) :
    globalWeight A (F.placement A) =
      ∏ t : Fin (timeCount A), minor (program A)[t.val] (ins A F t) (outs A F t) := by
  rw [F.weight_eq,← (outEquiv A F).prod_comp,Fintype.prod_sigma]
  apply prod_congr rfl; intro t _
  exact slice_weight A F t
end
end Av321Compiler
