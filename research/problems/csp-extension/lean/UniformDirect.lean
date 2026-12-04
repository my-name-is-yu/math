import UniformStatement
import PermanentProgramPoly
import PermanentProgramCorrect
import PermanentTimeArithmetic

namespace PermanentMod.Uniform.Direct
open WeightedCSP WeightedCSP.Input Groundwork Groundwork.Prog PermanentMod.Host PermanentMod.Layout Finset
abbrev W := List Bool
def dim (x : W) := field (tail x)
def prec (x : W) := field x
def count (x : W) := (dim x)^(dim x)
def digit (x : W) (j i : ℕ) := (j / (dim x)^(min i (dim x))) % dim x
def cell (x : W) (i j : ℕ) := natAt (tail (tail x)) (prec x) (i*dim x+j)
def collisions (x : W) (j : ℕ) := sumUp (dim x) fun i => sumUp (dim x) fun l =>
  if i=l then 0 else if digit x j i=digit x j l then 1 else 0
def term (p : W × ℕ) : ℤ :=
  if collisions p.1 p.2=0 then (prodUp (dim p.1) fun i => cell p.1 (digit p.1 p.2 i) i : ℕ) else 0
def finish (p : W×ℤ) := toWord (prec p.1) (p.2%(2:ℤ)^(prec p.1)).toNat

@[simp] theorem dim_input {N} (A : Square N ℤ) (k : ℕ) : dim (input k A)=N := by
  simp [dim,input,PermanentMod.input]
@[simp] theorem prec_input {N} (A : Square N ℤ) (k : ℕ) : prec (input k A)=k := by simp [prec,input]

theorem cell_input {N} (A : Square N ℤ) (k : ℕ) (i j : Fin N) :
    cell (input k A) i j=((A i j)%(2:ℤ)^k).toNat := by
  have h := Program.read_input A k i j
  rw [Program.source,(framing ..).2] at h
  unfold cell
  rw [prec_input,dim_input]
  simpa [input] using h

theorem digit_input {N} (A : Square N ℤ) (k : ℕ) (f : Fin N → Fin N) (i : Fin N) :
    digit (input k A) (finFunctionFinEquiv f) i=(f i).val := by
  simp only [digit,dim_input,min_eq_left i.isLt.le]
  exact congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply f) i)

theorem no_collision {N} (A : Square N ℤ) (k : ℕ) (f : Fin N → Fin N) :
    collisions (input k A) (finFunctionFinEquiv f)=0 ↔ Function.Injective f := by
  simp only [collisions,dim_input,sum_fin,digit_input,Fin.val_inj,Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Nat.zero_le _), Finset.mem_univ,true_implies]
  constructor
  · intro h i l he
    by_contra no
    have := h i l
    simp [no,he] at this
  · intro inj i l
    by_cases eq : i=l
    · simp [eq]
    · simp [eq,show f i≠f l from fun z => eq (inj z)]

theorem sum_correct {N} (A : Square N ℤ) (k : ℕ) :
    (∑ j ∈ range (count (input k A)),term (input k A,j))=(Program.residues A k).permanent := by
  classical
  rw [count,dim_input,←Fin.sum_univ_eq_sum_range,←Equiv.sum_comp finFunctionFinEquiv]
  let e : Equiv.Perm (Fin N) ≃ {f : Fin N → Fin N // Function.Injective f} :=
    { toFun := fun p => ⟨p,p.injective⟩
      invFun := fun f => Equiv.ofBijective f.val ((Finite.injective_iff_bijective).mp f.property)
      left_inv := fun _ => Equiv.ext fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Matrix.permanent,←e.symm.sum_comp]
  let val (f : Fin N → Fin N) := ∏ i, Program.residues A k (f i) i
  change _=∑ f : {f : Fin N → Fin N // Function.Injective f},val f.val
  rw [←Finset.sum_subtype (univ.filter (fun f : Fin N → Fin N => Function.Injective f)) (by simp) val,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f _
  simp only [term,no_collision,dim_input,prod_fin,digit_input,cell_input,val]
  split <;> simp [Program.residues]

end PermanentMod.Uniform.Direct
