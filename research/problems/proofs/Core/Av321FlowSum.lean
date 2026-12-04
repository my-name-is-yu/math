import Core.Av321Witness
namespace Av321Compiler
open Finset Equiv AvoidanceClasses
open Classical
noncomputable section
variable {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)

def extract (p : ↥(placements A)) : Flow A := by
  let s := localRows A p.val
  let e := s.equivMap p.val.toEmbedding
  have mono : StrictMono e := fun i j lt =>
    (supported_iff_sorted A _ (mem_filter.mp p.property).2).mp (mem_filter.mp p.property).1
      (by simpa [s,locals,localRows] using i.property) (by simpa [s,locals,localRows] using j.property) lt
  let o := StrictMono.orderIsoOfSurjective e mono e.surjective
  refine ⟨s, s.map p.val.toEmbedding,o,?_,?_,?_⟩
  · have same (i) (h : i∉s) : rk A i=ck A (p.val i) := by simpa [s,localRows] using h
    ext z; constructor
    · intro hz; obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      rw [mem_compl] at hi
      exact mem_image.mpr ⟨p.val i,mem_compl.mpr (by simpa using hi),(same i hi).symm⟩
    · intro hz; obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      let i := p.val.symm j
      have eq : p.val i=j := p.val.apply_symm_apply _
      have hi : i∉s := fun hi => (mem_compl.mp hj) (eq ▸ mem_map_of_mem _ hi)
      exact mem_image.mpr ⟨i,mem_compl.mpr hi,(same i hi).trans (congrArg (ck A) eq)⟩
  · intro i; change rk A i.val≠ck A (p.val i.val)
    simpa [s,localRows] using i.property
  · intro i; exact (mem_filter.mp p.property).2 _

theorem extract_rows (p : ↥(placements A)) : (extract A p).rows=localRows A p.val := rfl

theorem flow_ext {F H : Flow A} (rows : F.rows=H.rows) (cols : F.cols=H.cols) : F=H := by
  cases F; cases H; cases rows; cases cols; congr <;> apply Subsingleton.elim

def flow_equiv [Nontrivial R] : Flow A ≃ ↥(placements A) where
  toFun F := ⟨F.placement A,F.mem_placements A⟩
  invFun p := extract A p
  left_inv F := by
    apply flow_ext
    · exact F.localRows_eq A
    · change (localRows A _).map (F.placement A).toEmbedding=F.cols
      rw [F.localRows_eq]
      ext j
      constructor
      · intro h; obtain ⟨i,hi,rfl⟩ := mem_map.mp h
        change F.placement A i∈F.cols
        rw [show F.placement A i=(F.matching ⟨i,hi⟩).val from F.local_apply A ⟨i,hi⟩]
        exact (F.matching _).property
      · intro h; let i := F.matching.symm ⟨j,h⟩
        exact mem_map.mpr ⟨i.val,i.property,(F.local_apply A i).trans (congrArg Subtype.val (F.matching.apply_symm_apply ⟨j,h⟩))⟩
  right_inv p := by
    apply Subtype.ext
    exact localRows_unique A ((extract A p).mem_placements A) p.property ((extract A p).localRows_eq A)

noncomputable instance [Nontrivial R] : Fintype (Flow A) :=
  Fintype.ofEquiv ↥(placements A) (flow_equiv A).symm

theorem per_flow [Nontrivial R] :
    perC (av _) (board A) = ∑ F : Flow A, ∏ i : F.rows, board A i.val (F.matching i).val := by
  rw [per_supported,sum_subtype _ (fun _ => Iff.rfl) (globalWeight A)]
  symm; apply Fintype.sum_equiv (flow_equiv A)
  exact fun F => (F.weight_eq A).symm
end
end Av321Compiler
