import UniformCells
import UniformValid

namespace PermanentMod.Uniform.Wire
open Groundwork WeightedCSP Jobs PermanentMod.Layout
abbrev Row := PermanentMod.Layout.Row
def triple (r : Row) : List ℕ := [r.1,r.2.1,r.2.2]
def part (r : Row) (s : ℕ) := (triple r).getD s 0

theorem triples_length (l : List Row) : (l.flatMap triple).length=3*l.length := by
  induction l with
  | nil => rfl
  | cons a l h => simp [triple,List.flatMap_cons,h, Nat.mul_add]

theorem triples_get (l : List Row) (i s : ℕ) (hi : i<l.length) (hs : s<3) :
    (l.flatMap triple).getD (3*i+s) 0=part l[i] s := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => interval_cases s <;> rfl
    | succ i =>
      change (_ :: _ :: _ :: l.flatMap triple).getD _ _=_
      rw [show 3*(i+1)+s=(3*i+s)+1+1+1 by omega]
      exact ih i (by simpa using hi)

def effective (k j : ℕ) := if valid k j then level k j else 0
theorem effective_le (k j : ℕ) : effective k j≤k := by
  unfold effective; split <;> rename_i h
  · have := (Packed.valid_iff k j).mp h; exact this.1.le
  · omega

def rowList (k j : ℕ) := (List.range (6*effective k j)).map (row k j)
theorem data_as (k j : ℕ) : data k j (valid k j)=
    [4*effective k j,6*effective k j,1,0,effective k j]++(rowList k j).flatMap triple := by
  simp only [data,rowList,effective,List.flatMap_map]; rfl

variable {N k : ℕ} (A : Square N ℤ) (i : Fin (N+1)) (j : ℕ)
local notation "y" => core (input k A) j

theorem core_get (u val : ℕ) (len : u<(data k j (valid k j)).length)
    (read : (data k j (valid k j)).getD u 0=val) (bound : val≤8*k+10) :
    Program.fget y i u=val := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem len,Option.getD_some] at read
  exact (core_fields A i j u len (read ▸ bound)).trans read

theorem head (r : ℕ) (hr : r<5) :
    Program.fget y i r=([4*effective k j,6*effective k j,1,0,effective k j]:List ℕ).getD r 0 := by
  have h := effective_le k j
  apply core_get
  · rw [data_as,List.length_append]; simp only [List.length_cons,List.length_nil]; omega
  · rw [data_as]; interval_cases r <;> rfl
  · interval_cases r <;> simp [List.getD_eq_getElem?_getD] <;> omega

theorem row_field (r s : ℕ) (hr : r<6*effective k j) (hs : s<3)
    (b : part (row k j r) s ≤ 8*k+10) :
    Program.fget y i (5+3*r+s)=part (row k j r) s := by
  apply core_get _ _ _ _ _ _ _ b
  · rw [data_as,List.length_append,triples_length]; simp [rowList]; omega
  · rw [data_as,show 5+3*r+s=3*r+s+1+1+1+1+1 by omega]
    change ((rowList k j).flatMap triple).getD (3*r+s) 0=_
    rw [triples_get _ r s (by simpa [rowList] using hr) hs]
    simp [rowList]

/-- A proof about port addresses alone suffices to identify the raw
serialization consumed by the bounded-occurrence counter. -/
theorem build_core {t} (ht : effective k j=t) (F : Factors.Tables (4*t) N (6*t))
    (rr : ∀ r : Fin (6*t), ∃ u v : Fin (4*t),
      u.val=(row k j r).1 ∧ v.val=(row k j r).2.1 ∧ (row k j r).2.2≤4 ∧
      PermanentMod.Layout.factor ((evalB (Program.residues A k) k i).map ZMod.val)
        ((evalU (Program.residues A k) k i).map ZMod.val) (row k j r) u v=F r) :
    Program.build (y,i.val)=Raw.encode F (Program.wBits y) := by
  subst t
  have h := effective_le k j
  have h₀ := head (k:=k) A i j 0 (by decide)
  have h₁ := head (k:=k) A i j 1 (by decide)
  change Program.fget y i 0=4*effective k j at h₀
  change Program.fget y i 1=6*effective k j at h₁
  have rows (r : Fin (6*effective k j)) : Program.rowData y i r=Raw.record (F r) := by
    obtain ⟨u,v,hu,hv,kind,eq⟩ := rr r
    let R := row k j r
    have p₀ := row_field A i j r 0 r.isLt (by decide) (show R.1≤8*k+10 by rw [←hu]; have := u.isLt; omega)
    have p₁ := row_field A i j r 1 r.isLt (by decide) (show R.2.1≤8*k+10 by rw [←hv]; have := v.isLt; omega)
    have p₂ := row_field A i j r 2 r.isLt (by decide) (show R.2.2≤8*k+10 by exact kind.trans (by omega))
    change Program.fget y i (5+3*r.val)=R.1 at p₀
    rw [show 5+3*r.val+1=6+3*r.val by omega] at p₁
    rw [show 5+3*r.val+2=7+3*r.val by omega] at p₂
    change Program.fget y i _=R.2.1 at p₁
    change Program.fget y i _=R.2.2 at p₂
    rw [Program.rowData,p₀,p₁,p₂,←eq,core_n]
    unfold Raw.record; rw [Prepare.map_range]
    unfold PermanentMod.Layout.factor Factors.binary
    by_cases ord : u≤v
    · have lo : R.1≤R.2.1 := hu ▸ hv ▸ ord
      simp only [dif_pos ord,if_pos lo,min_eq_left lo,max_eq_right lo]
      apply congrArg₂ List.cons (congrArg Nat.cast hu.symm)
      apply congrArg₂ List.cons (congrArg Nat.cast hv.symm)
      apply congrArg List.ofFn; funext f
      let l := (finProdFinEquiv.symm f).1; let t := (finProdFinEquiv.symm f).2
      have e := core_cells (k:=k) A i j l t
      change chooseWeight R.2.2 (Program.Bcell y i l t) (Program.Ucell y i l t) l t=_
      rw [e.1,e.2]; rfl
    · have lo : ¬R.1≤R.2.1 := hu ▸ hv ▸ ord
      simp only [dif_neg ord,if_neg lo,min_eq_right (le_of_not_ge lo),max_eq_left (le_of_not_ge lo)]
      apply congrArg₂ List.cons (congrArg Nat.cast hv.symm)
      apply congrArg₂ List.cons (congrArg Nat.cast hu.symm)
      apply congrArg List.ofFn; funext f
      let l := (finProdFinEquiv.symm f).2; let t := (finProdFinEquiv.symm f).1
      have e := core_cells (k:=k) A i j l t
      change chooseWeight R.2.2 (Program.Bcell y i l t) (Program.Ucell y i l t) l t=_
      rw [e.1,e.2]; rfl
  unfold Program.build Raw.encode Serial.wrap
  simp only [h₀,h₁,core_n]
  have rd : (List.range (6*effective k j)).flatMap (Program.rowData y i)=Raw.rows F := by
    simp only [Raw.rows,List.flatMap_def,Prepare.map_range,List.map_ofFn]
    exact congrArg List.flatten (congrArg List.ofFn (funext rows))
  rw [rd]; simp [pow_two]

end PermanentMod.Uniform.Wire
