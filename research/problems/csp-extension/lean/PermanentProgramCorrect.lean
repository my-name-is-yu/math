import PermanentProgram

noncomputable section
namespace PermanentMod.Program
open Groundwork Groundwork.Prog WeightedCSP WeightedCSP.Input Layout Scalar Jobs
variable {N k : ℕ}

def residues (A : Square N ℤ) (k : ℕ) : Square N ℤ :=
  Matrix.of fun i j => ((A i j) % (2:ℤ)^k).toNat
def source (A : Square N ℤ) (k : ℕ) := frame k ++ input k A

@[simp] theorem n_source (A : Square N ℤ) (k : ℕ) : n (source A k)=N := by
  simp only [n,source,(framing ..).2,input,Serial.field_prefix]
@[simp] theorem prec_source (A : Square N ℤ) (k : ℕ) : prec (source A k)=k := prec_frame ..
@[simp] theorem count_source (A : Square N ℤ) (k : ℕ) : count (source A k)=jobs k := count_frame ..

theorem residue_per (A : Square N ℤ) (k : ℕ) :
    (residues A k).permanent%(2:ℤ)^k = A.permanent%(2:ℤ)^k := by
  let f := Int.castRingHom (ZMod (2^k))
  have eq : (residues A k).map f = A.map f := by
    ext i j
    change (((A i j % (2:ℤ)^k).toNat:ℤ):ZMod (2^k))=(A i j:ZMod (2^k))
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
    simpa using ZMod.intCast_mod (A i j) (2^k)
  have h := congrArg Matrix.permanent eq
  simp only [Matrix.permanent,Matrix.map_apply,←map_prod,←map_sum] at h
  exact_mod_cast (ZMod.intCast_eq_intCast_iff' _ _ _).mp h

def key (i : Fin (N+1)) (j : Fin (jobs k)) := i.val*jobs k+j.val
theorem index_ok (A : Square N ℤ) (i : Fin (N+1)) (j : Fin (jobs k)) :
    iVal (source A k) (key i j) = i ∧ jVal (source A k) (key i j)=j := by
  have h := Nat.zero_lt_of_lt j.isLt
  have eq : (i.val*jobs k+j.val)/jobs k=i.val := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ h,Nat.div_eq_of_lt j.isLt,zero_add]
  simp only [iVal,jVal,key,count_source,n_source,eq,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt j.isLt,min_eq_left (show i.val≤N by omega),and_self]

theorem read_input (A : Square N ℤ) (k : ℕ) (i j : Fin N) :
    natAt (tail (raw (source A k))) k (i.val*N+j.val)=((A i j)%(2:ℤ)^k).toNat := by
  rw [source,(framing ..).2,input,Serial.tail_prefix,←Encode.pair_pos i j]
  let xs := List.ofFn (Encode.paired fun i j => (A i j % (2:ℤ)^k).toNat)
  have eq : List.ofFn (Encode.paired fun i j => toWord k ((A i j)%(2:ℤ)^k).toNat) = xs.map (toWord k) := by
    rw [show xs = _ from rfl,List.map_ofFn]; rfl
  rw [eq]
  have hi : (Encode.pair i j).val<xs.length := by simp [xs]
  have read : xs[(Encode.pair i j).val]=((A i j)%(2:ℤ)^k).toNat := by simp [xs]
  rw [natAt_flat hi (by rw [read]; exact (Int.toNat_lt (Int.emod_nonneg _ (by positivity))).2 (by exact_mod_cast (Int.emod_lt_of_pos (A i j) (by positivity : (0:ℤ)<2^k)))),read]

theorem array_ok (A : Square N ℤ) (k m : ℕ) :
    Host.readMat N m (array (source A k))=(residues A k).map (Int.castRingHom _) := by
  ext i j
  unfold array
  simp only [n_source,prec_source,Host.readMat,Matrix.of_apply,Host.matrix_at,read_input,
    residues,Matrix.map_apply,Int.coe_castRingHom,Int.cast_natCast]

variable (A : Square N ℤ) (i : Fin (N+1)) (j : Fin (jobs k))
local notation "x" => source A k
local notation "y" => key i j

theorem z_key : z x y = scale N k*i := by simp [z,(index_ok A i j).1]
theorem m_source : m x = modulus N k := by simp [m]
theorem h_source : h x = rounds N k := by simp [h]
theorem inv_key : Host.readMat N (modulus N k) (inverse x y) = evalU (residues A k) k i := by
  unfold inverse
  rw [n_source,m_source,z_key,h_source,Host.inverse_ok _ _ _ _ _ (modulus_pos N k),array_ok]
  have eq (P : Square N (ZMod (modulus N k))) : Border.prefixRows P N=P := by ext u v; simp [Border.prefixRows]
  rw [eq]; rfl

theorem castB (u v : Fin N) : (Bcell x y u v : ZMod (modulus N k)) = evalB (residues A k) k i u v := by
  rw [Bcell,m_source,Host.cast_cap (modulus_pos N k),n_source,z_key]
  have data := congrArg (fun M : Square N (ZMod (modulus N k)) => M u v) (array_ok A k (modulus N k))
  change (Host.atCell N (array x) u v : ZMod (modulus N k)) = _ at data
  rw [Nat.cast_add,Nat.cast_mul,data]
  change _ = (1:Square N (ZMod (modulus N k))) u v + _ * _
  congr 1
  by_cases eq : u=v
  · subst v; simp
  · simp [eq,Fin.val_ne_of_ne eq]

theorem castU (u v : Fin N) : (Ucell x y u v : ZMod (modulus N k)) = evalU (residues A k) k i u v := by
  rw [Ucell,m_source,n_source,Host.cast_cap (modulus_pos N k)]
  exact congrArg (fun M : Square N (ZMod (modulus N k)) => M u v) (inv_key A i j)

theorem valB (u v : Fin N) : Bcell x y u v=(evalB (residues A k) k i u v).val := by
  let _ : NeZero (modulus N k) := ⟨(modulus_pos N k).ne'⟩
  rw [←castB A i j,ZMod.val_natCast,Nat.mod_eq_of_lt]
  unfold Bcell Host.cap; rw [m_source,max_eq_right (modulus_pos N k)]
  exact Nat.mod_lt _ (modulus_pos N k)

theorem valU (u v : Fin N) : Ucell x y u v=(evalU (residues A k) k i u v).val := by
  let _ : NeZero (modulus N k) := ⟨(modulus_pos N k).ne'⟩
  rw [←castU A i j,ZMod.val_natCast,Nat.mod_eq_of_lt]
  unfold Ucell Host.cap; rw [m_source,max_eq_right (modulus_pos N k)]
  exact Nat.mod_lt _ (modulus_pos N k)

theorem det_key :
    Host.detVal (n x) (m x) (z x y) (h x) (array x) = (evalB (residues A k) k i).det.val := by
  let _ : NeZero (modulus N k) := ⟨(modulus_pos N k).ne'⟩
  rw [n_source,m_source,z_key,h_source]
  have hh := Host.det_ok N _ (scale N k*i) _ (modulus_pos N k) (scalar_nil N k i) (array x)
  rw [array_ok] at hh
  change _=(evalB (residues A k) k i).det at hh
  rw [←hh,ZMod.val_natCast,Nat.mod_eq_of_lt]
  unfold Host.detVal Host.cap; rw [max_eq_right (modulus_pos N k)]
  exact Nat.mod_lt _ (modulus_pos N k)

end PermanentMod.Program
