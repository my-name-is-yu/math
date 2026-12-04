import UniformWirePoly
import PermanentFinish

namespace PermanentMod.Uniform.Wire
open Groundwork WeightedCSP WeightedCSP.Input PermanentMod.Layout Host Scalar Jobs
def info (k j : ℕ) := Serial.header k (Serial.header 1 (Serial.header (8*k+10)
  ((data k j (valid k j)).flatMap (toWord (8*k+10)))))

theorem core_frame (x : W) (j : ℕ) :
    infoPart (core x j)=info (Direct.prec x) j ∧ raw (core x j)=tail x := by
  simp [infoPart,raw,core,info]

variable {N k : ℕ} (A : Square N ℤ) (i : Fin (N+1)) (j : ℕ)
local notation "x" => input k A
local notation "y" => core x j

@[simp] theorem core_k : PermanentMod.Layout.prec y=k := by simp [PermanentMod.Layout.prec,(core_frame ..).1,info]
@[simp] theorem core_n : Program.n y=N := by simp [Program.n,(core_frame ..).2,input,PermanentMod.input]
@[simp] theorem core_count : PermanentMod.Layout.count y=1 := by simp [PermanentMod.Layout.count,(core_frame ..).1,info]
@[simp] theorem core_i : Program.iVal y i=i := by simp [Program.iVal,min_eq_left (by omega : i.val≤N)]
@[simp] theorem core_z : Program.z y i=scale N k*i := by simp [Program.z]
@[simp] theorem core_m : Program.m y=modulus N k := by simp [Program.m]
@[simp] theorem core_h : Program.h y=rounds N k := by simp [Program.h]

theorem core_array : Program.array y=Program.array (Program.source A k) := by
  unfold Program.array
  simp only [core_k,core_n,Program.n_source,Program.prec_source,(core_frame ..).2]
  rw [Program.source,(framing ..).2]; simp [input]

theorem core_fields (r : ℕ) (hr : r<(data k j (valid k j)).length)
    (hb : (data k j (valid k j))[r]≤8*k+10) :
    Program.fget y i r=(data k j (valid k j))[r] := by
  have fit : (data k j (valid k j))[r]<2^(8*k+10) := hb.trans_lt Nat.lt_two_pow_self
  simp only [Program.fget,Program.jVal,core_count,Nat.mod_one, PermanentMod.Layout.get,core_k,zero_mul,zero_add,
    PermanentMod.Layout.width, tableData,(core_frame ..).1, Direct.prec_input,info,Serial.tail_prefix,Serial.field_prefix]
  rw [List.flatMap_def,natAt_flat hr fit,min_eq_left hb]

theorem core_cells (u v : Fin N) :
    Program.Bcell y i u v = (evalB (Program.residues A k) k i u v).val ∧
    Program.Ucell y i u v = (evalU (Program.residues A k) k i u v).val := by
  let _ : NeZero (modulus N k) := ⟨(modulus_pos N k).ne'⟩
  let a := Program.array (Program.source A k)
  have hl := Program.array_ok A k (modulus N k)
  have base (u v : Fin N) : (atCell N a u v : ZMod (modulus N k)) = ((Program.residues A k u v:ℤ):ZMod _) :=
    congrArg (fun M : Square N (ZMod (modulus N k)) => M u v) hl
  have nil := scalar_nil N k i
  have hh := Host.inverse_ok N (modulus N k) (scale N k*i) N (rounds N k) (modulus_pos N k) a
  have inv : readMat N (modulus N k) (Program.inverse y i)=evalU (Program.residues A k) k i := by
    rw [Program.inverse,core_n,core_m,core_z,core_h,core_array,hh]
    have eq (P : Square N (ZMod (modulus N k))) : Border.prefixRows P N=P := by ext v w; simp [Border.prefixRows]
    rw [eq]; change Border.neumann (readMat N _ a) _ _=_
    rw [show readMat N (modulus N k) a=(Program.residues A k).map (Int.castRingHom _) from hl]; rfl
  have vd (b : ℕ) (r : ZMod (modulus N k)) (h : (b:ZMod _)=r) : cap (modulus N k) b=r.val := by
    rw [←h,ZMod.val_natCast,cap,max_eq_right (by have := modulus_pos N k; omega)]
  constructor
  · rw [Program.Bcell,core_m,core_z,core_n,core_array]
    apply vd
    rw [Nat.cast_add,Nat.cast_mul,base]
    change _=(1:Square N (ZMod (modulus N k))) u v+((scale N k*i:ℕ):ZMod (modulus N k))*((Program.residues A k u v:ℤ):ZMod (modulus N k))
    congr 1
    by_cases eq : u=v
    · subst v; simp
    · simp [eq,Fin.val_ne_of_ne eq]
  · rw [Program.Ucell,core_n,core_m]
    exact vd _ _ (congrArg (fun M : Square N (ZMod (modulus N k)) => M u v) inv)

theorem core_det : Host.detVal (Program.n y) (Program.m y) (Program.z y i)
    (Program.h y) (Program.array y)=(evalB (Program.residues A k) k i).det.val := by
  rw [core_n,core_m,core_z,core_h,core_array]
  have hh := Host.det_ok N _ (scale N k*i) _ (modulus_pos N k) (scalar_nil N k i) (Program.array (Program.source A k))
  rw [Program.array_ok] at hh
  change _=(evalB (Program.residues A k) k i).det at hh
  let _ : NeZero (modulus N k) := ⟨(modulus_pos N k).ne'⟩
  rw [←hh,ZMod.val_natCast,Nat.mod_eq_of_lt]
  unfold Host.detVal Host.cap; rw [max_eq_right (modulus_pos N k)]
  exact Nat.mod_lt _ (modulus_pos N k)

end PermanentMod.Uniform.Wire
