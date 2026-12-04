import UniformWire
import UniformJobs
import Mathlib.Data.Finset.Sort

namespace PermanentMod.Uniform.Packed
open Jobs Wire Finset
/-- Mixed-radix codes are used only as array addresses. Every field fits in
one digit. Two codes with identical fields have the same index. -/
abbrev Digits (k : ℕ) := Fin (width k) → Fin (radix k)
def pack {k : ℕ} (f : Digits k) : Fin (codeCount k) := finFunctionFinEquiv f

theorem read_pack {k} (f : Digits k) (i : Fin (width k)) :
    Wire.fieldAt k (pack f) i = (f i).val := by
  unfold Wire.fieldAt; rw [min_eq_left i.isLt.le]
  exact congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply f) i)

theorem ext {k} {i j : Fin (codeCount k)} (h : ∀ u : Fin (width k),
    Wire.fieldAt k i u = Wire.fieldAt k j u) : i=j := by
  apply (finFunctionFinEquiv (m:=radix k) (n:=width k)).symm.injective
  funext u; apply Fin.ext
  change i.val/(radix k)^u.val%radix k=j.val/(radix k)^u.val%radix k
  simpa only [Wire.fieldAt,min_eq_left u.isLt.le] using h u

/-- Encode an edge in increasing row-major order over a common radix. -/
def name {k} (q : Job k) (p : Edge q.2.1.val) := radix k*p.1.val+p.2.val

theorem name_inj {k} (q : Job k) : Function.Injective (name q) := by
  have ha : q.2.1.val<radix k := by unfold radix; have := q.2.1.isLt; have := q.1.isLt; omega
  intro x y h
  have d (p : Edge q.2.1.val) : name q p/radix k=p.1.val := by
    rw [name,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (p.2.isLt.trans ha),zero_add]
  have m (p : Edge q.2.1.val) : name q p%radix k=p.2.val := by simp [name,Nat.mod_eq_of_lt (p.2.isLt.trans ha)]
  exact Prod.ext (Fin.ext (by rw [←d x,h,d])) (Fin.ext (by rw [←m x,h,m]))

def sortedEdges {k} (q : Job k) := ((E q).val.image (name q)).sort

theorem sorted_length {k} (q : Job k) : (sortedEdges q).length=q.1.val := by
  rw [sortedEdges,length_sort,card_image_of_injective _ (name_inj q)]
  exact q.2.2.1.property

def payload {k} (q : Job k) (i : ℕ) :=
  if i=0 then q.1.val else if i=1 then q.2.1.val else if i<2+2*k then
    let e := (sortedEdges q).getD ((i-2)/2) 0
    if (i-2)%2=0 then e/radix k else e%radix k
  else if h : i-(2+2*k)<q.2.1.val then ((pi q) ⟨_,h⟩).val else 0

theorem payload_lt {k} (q : Job k) (i : ℕ) : payload q i<radix k := by
  have ht := q.1.isLt
  have ha : q.2.1.val<radix k := by have := q.2.1.isLt; unfold radix; omega
  have hpos : 0<radix k := by unfold radix; omega
  have hget (l : ℕ) : (sortedEdges q).getD l 0 < radix k*radix k := by
    by_cases h : l<(sortedEdges q).length
    · simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
      have mem := List.getElem_mem h
      obtain ⟨p,_,hp⟩ := Finset.mem_image.mp (show (sortedEdges q)[l] ∈ (E q).val.image (name q) by exact (Finset.mem_sort (· ≤ ·)).mp mem)
      rw [←hp,name]
      have le : p.1.val+1≤radix k := by have := p.1.isLt; omega
      calc _ < radix k*p.1.val+radix k := Nat.add_lt_add_left (p.2.isLt.trans ha) _
           _ = radix k*(p.1.val+1) := by ring
           _ ≤ _ := Nat.mul_le_mul_left _ le
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt h),hpos]
  unfold payload; split_ifs
  · unfold radix; omega
  · exact ha
  · apply (Nat.div_lt_iff_lt_mul hpos).mpr; exact hget _
  · exact Nat.mod_lt _ hpos
  · exact (pi q _).isLt.trans ha
  · exact hpos

def index {k} (q : Job k) : Fin (codeCount k) := pack fun i => ⟨payload q i,(payload_lt ..)⟩

theorem field_index {k} (q : Job k) {i : ℕ} (hi : i<width k) :
    Wire.fieldAt k (index q) i=payload q i := read_pack _ ⟨i,hi⟩

theorem level_index {k} (q : Job k) : level k (index q)=q.1.val := by
  rw [level,field_index q (by unfold width; omega)]; simp [payload]
theorem arity_index {k} (q : Job k) : arity k (index q)=q.2.1.val := by
  rw [arity,field_index q (by unfold width; omega)]; simp [payload]

end PermanentMod.Uniform.Packed
