import UniformFactors
import UniformRaw
import UniformScalar
import UniformWireTime

noncomputable section
set_option maxHeartbeats 1200000
namespace PermanentMod.Uniform.Wire
open Finset Jobs Packed Incidence WeightedCSP WeightedCSP.Factors Shape Chain
variable {N k : ℕ} (A : Square N ℤ) (i : Fin (N+1)) (q : Job k)
local notation "j" => Fin.val (index q)
local notation "x" => input k A
local notation "y" => core x j
local notation "B" => evalB (Program.residues A k) k i
local notation "U" => evalU (Program.residues A k) k i
local notation "F" => Incidence.factors q (liftNat B) (liftNat U)

theorem table_build : Program.build (y,i.val)=Raw.encode F (Program.wBits y) := by
  apply build_core A i j (show effective k j=q.1.val by simp only [effective,valid_index,ite_true,level_index])
  intro r
  obtain ⟨e,rfl⟩ := (ids q).surjective r
  let p := positions q
  let lo := p (endsOf q e).1
  let hi := p (endsOf q e).2
  rw [row_shape]
  refine ⟨lo,hi,rfl,rfl,?_,?_⟩
  · rcases e with (_|(v|v))|(_|_) <;> simp [PermanentMod.Layout.kind]
  · simp only [PermanentMod.Layout.factor,Incidence.factors,numbered,Equiv.symm_apply_apply]
    congr 1
    funext a b
    rcases e with (_|(v|v))|(_|_) <;>
      simp [PermanentMod.Layout.kind,PermanentMod.Layout.chooseWeight,unaryPair,order,
        Chain.weight,liftNat,Fin.ext_iff]

theorem table_bits : BitsLE F (Program.wBits y) := by
  let _ : NeZero (Scalar.modulus N k) := ⟨(Scalar.modulus_pos N k).ne'⟩
  have lim (r : ZMod (Scalar.modulus N k)) : |(r.val:ℤ)|≤(2:ℤ)^(Program.wBits y) := by
    rw [abs_of_nonneg (by positivity),Program.wBits,core_m,Nat.size_eq_bits_len]
    exact_mod_cast (r.val_lt.trans_le (Nat.lt_size_self _).le).le
  apply numbered_width; intro e a b
  rcases e with (_|(v|v))|(_|_)
  · dsimp [Chain.weight]; split <;> simp [one_le_pow₀ (by norm_num : (1:ℤ)≤2)]
  · exact lim _
  · exact lim _
  all_goals dsimp [Chain.weight,order]; split <;> simp [one_le_pow₀ (by norm_num : (1:ℤ)≤2)]

def coord (i : Fin (N+1)) (r : Fin (codeCount k)) : ℕ := (finProdFinEquiv (i,r)).val
theorem uncoord (r : Fin (codeCount k)) :
    job x (coord i r)=r ∧ point x (coord i r)=i := by
  have pos : 0<codeCount k := by unfold codeCount radix; positivity
  change (job x (r.val+codeCount k*i.val)=_) ∧ point x (r.val+codeCount k*i.val)=_
  simp [job,point,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt r.isLt,Nat.mod_eq_of_lt r.isLt]

theorem core_weight : Program.weight (y,i.val)=
    Scalar.kernel N i*((evalB (Program.residues A k) k i).det.val:ℤ) := by
  have h₂ := head (k:=k) A i j 2 (by decide)
  have h₃ := head (k:=k) A i j 3 (by decide)
  change Program.fget y i 2=1 at h₂
  change Program.fget y i 3=0 at h₃
  rw [Program.weight,core_i,core_det,core_n,h₂,h₃,Program.choose_ok (by omega : i.val≤N)]
  simp only [Scalar.kernel,Nat.add_zero,Int.natCast_one,mul_one,neg_one_pow_eq_ite,Nat.even_iff]
  split <;> simp

theorem weighted_value : weight (x,coord i (index q))*value F =
    Jobs.answer (Program.residues A k) k i q := by
  have e := uncoord A i (index q)
  simp only [weight,Direct.prec_input,e.1,e.2,valid_index,if_true,scalar_index,core_weight]
  rw [Jobs.answer,Incidence.values,integralTables,Shape.value]; ring

def emptyF (N : ℕ) : Tables 0 N 0 := fun r => Fin.elim0 r
theorem empty_build (r : Fin (codeCount k)) (bad : valid k r=false) :
    Program.build (core x r,i.val)=Raw.encode (emptyF N) (Program.wBits (core x r)) := by
  apply build_core A i r (t:=0) (by simp [effective,bad])
  intro s; exact Fin.elim0 s

end PermanentMod.Uniform.Wire
