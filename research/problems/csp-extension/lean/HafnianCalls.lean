import PermanentProgramCorrect
import HafnianTables
import HafnianNumeric
namespace HafnianMod
noncomputable section
open Finset Matrix WeightedCSP.Factors
variable {N k m : ℕ}
def lifted {m : ℕ} (A : Matrix (Fin N) (Fin N) (ZMod m)) : Matrix (Fin N) (Fin N) ℤ :=
  A.map fun z => (z.val:ℤ)
theorem cast_local [NeZero m] (A U : Matrix (Fin N) (Fin N) (ZMod m)) (q : Job k) :
    ((WeightedCSP.Factors.value (tables (lifted A) (lifted U) q) : ℤ) : ZMod m) =
      ∑ x : Placement q.1.val N,localVal A U (fixedEdges q.2.1.val) q.2.2.val x.val := by
  rw [table_value,Int.cast_sum]
  simp [localVal,lifted]
theorem jobs_sum [NeZero m] (A U : Matrix (Fin N) (Fin N) (ZMod m)) (hu : U*skew A=1) (k : ℕ) :
    truncated k A=∑ q : Job k,(shapeSign q.2.1 q.2.2.val : ZMod m)*pfOn A univ *
      ((WeightedCSP.Factors.value (tables (lifted A) (lifted U) q) : ℤ) : ZMod m) := by
  rw [shapes_sum A U hu,Fintype.sum_sigma]
  apply sum_congr rfl; intro r _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl; intro F _
  rw [Finset.sum_subtype (p:=fun L : Finset (Edge r.val) => L∈matchings univ) (matchings univ) (by simp)]
  apply sum_congr rfl; intro L _
  rw [cast_local]
abbrev Residue (N k : ℕ) := ZMod (Numeric.modSize N k)
instance residue_nonzero (N k : ℕ) : NeZero (Numeric.modSize N k) := ⟨(Numeric.mod_pos ..).ne'⟩
def residues {N} (A : Matrix (Fin N) (Fin N) ℤ) (k : ℕ) := PermanentMod.Program.residues A k
def hostInput (A : Matrix (Fin N) (Fin N) ℤ) (k : ℕ) : Matrix (Fin N) (Fin N) (Residue N k) :=
  (residues A k).map (Int.castRingHom _)
def point (N k i : ℕ) := PermanentMod.Scalar.scale (N/2) k * i
def iterations (N k : ℕ) := PermanentMod.Scalar.rounds (N/2) k
def hostB (A : Matrix (Fin N) (Fin N) ℤ) (k i : ℕ) := shifted (hostInput A k) (point N k i : Residue N k)
def hostU (A : Matrix (Fin N) (Fin N) ℤ) (k i : ℕ) := inverse (hostInput A k) (point N k i : Residue N k) (iterations N k)
theorem point_nil (N k i : ℕ) : (point N k i : Residue N k)^iterations N k=0 := by
  exact_mod_cast (ZMod.natCast_eq_zero_iff ..).mpr (Numeric.nil N k i)
def callTables (A : Matrix (Fin N) (Fin N) ℤ) (k i : ℕ) (q : Job k) :=
  tables (lifted (hostB A k i)) (lifted (hostU A k i)) q
def callWeight (A : Matrix (Fin N) (Fin N) ℤ) (i : ℕ) (q : Job k) : ℤ :=
  PermanentMod.Scalar.kernel (N/2) i * shapeSign q.2.1 q.2.2.val * (pfOn (hostB A k i) univ).val
theorem call_identity (A : Matrix (Fin N) (Fin N) ℤ) (even : Even N) (k : ℕ) :
    ((numerator k (residues A k) : ℤ) : Residue N k)=
    ∑ i : Fin (N/2+1),∑ q : Job k,((callWeight A i.val q * value (callTables A k i.val q) : ℤ) : Residue N k) := by
  unfold numerator
  rw [Int.cast_sum,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [eval_truncated,Int.cast_mul]
  let f := Int.castRingHom (Residue N k)
  have eq : ((shifted (residues A k) ((PermanentMod.Scalar.scale (N/2) k:ℤ)*i)).map f)=hostB A k i := by
    ext u v
    change f ((if v=u.rev then 1 else 0)+_*(residues A k u v)) = (if v=u.rev then 1 else 0)+_*(f (residues A k u v))
    simp [point,f,apply_ite]
  rw [show (↑(truncated k (shifted (residues A k) ((PermanentMod.Scalar.scale (N/2) k:ℤ)*i))) : Residue N k) =
    truncated k (hostB A k i) from (map_truncated f ..).trans (congrArg _ eq)]
  have hu : hostU A k i * skew (hostB A k i)=1 := inverse_shifted even _ (point_nil N k i)
  rw [jobs_sum (hostB A k i) _ hu k,mul_sum]
  apply sum_congr rfl
  intro q _
  simp [callWeight,callTables,mul_assoc]

theorem residue_haf (A : Matrix (Fin N) (Fin N) ℤ) (k : ℕ) :
    haf (residues A k)%(2:ℤ)^k=haf A%(2:ℤ)^k := by
  let f := Int.castRingHom (ZMod (2^k))
  have eq : (residues A k).map f=A.map f := by
    ext i j
    change (((A i j % (2:ℤ)^k).toNat:ℤ):ZMod (2^k))=(A i j:ZMod (2^k))
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
    simpa using ZMod.intCast_mod (A i j) (2^k)
  have h := congrArg haf eq
  simp only [haf,hafOn,mass,Matrix.map_apply,←map_prod,←map_sum] at h
  exact_mod_cast (ZMod.intCast_eq_intCast_iff' _ _ _).mp h
end
end HafnianMod
