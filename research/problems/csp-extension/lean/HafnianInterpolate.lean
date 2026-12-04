import HafnianPivots
noncomputable section
namespace HafnianMod
open Finset Polynomial Matrix
variable {N : ℕ} {R D : Type*} [CommRing R] [CommRing D]
def linear (A : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Fin N) (Polynomial R) :=
  fun i j => C ((baseMat N : Matrix (Fin N) (Fin N) R) i j) + C (A i j)*X
def truncated (k : ℕ) (A : Matrix (Fin N) (Fin N) R) :=
  ∑ F : Finset (Collision N) with F.card < k, (-2:R)^F.card*signedLayer A univ F
theorem map_layer (f : R →+* D) (A : Matrix (Fin N) (Fin N) R) (F : Finset (Collision N)) :
    f (signedLayer A univ F)=signedLayer (A.map f) univ F := by
  unfold signedLayer
  rw [map_sum]
  apply sum_congr rfl
  intro M _
  split_ifs <;> simp [sign,mass]
theorem map_truncated (f : R →+* D) (k : ℕ) (A : Matrix (Fin N) (Fin N) R) :
    f (truncated k A)=truncated k (A.map f) := by
  simp [truncated,map_layer,map_ofNat]
theorem degree_entry (A : Matrix (Fin N) (Fin N) R) (i j : Fin N) :
    (linear A i j).natDegree≤1 := by
  apply natDegree_add_le_of_degree_le (by simp)
  exact (natDegree_C_mul_le ..).trans natDegree_X_le
theorem degree_mass (A : Matrix (Fin N) (Fin N) R) (M : Finset (Edge N)) :
    (mass (linear A) M).natDegree≤M.card := by
  apply (natDegree_prod_le ..).trans
  simpa using sum_le_sum (s:=M) (g:=fun _ => 1) (fun e _ => degree_entry A e.1 e.2)
theorem coeff_mass (A : Matrix (Fin N) (Fin N) R) (M : Finset (Edge N)) :
    (mass (linear A) M).coeff M.card=mass A M := by
  have hh := coeff_prod_of_natDegree_le M (fun e => linear A e.1 e.2) 1 (fun e _ => degree_entry A e.1 e.2)
  simpa [linear,mass] using hh
theorem degree_truncated (A : Matrix (Fin N) (Fin N) ℤ) (k : ℕ) :
    (truncated k (linear A)).natDegree≤N/2 := by
  unfold truncated
  apply natDegree_sum_le_of_forall_le
  intro F _
  have const : (-2:Polynomial ℤ)^F.card=C ((-2:ℤ)^F.card) := by simp
  rw [const]
  apply (natDegree_C_mul_le ..).trans
  unfold signedLayer
  apply natDegree_sum_le_of_forall_le
  intro M hm
  split
  · have sg : (sign M : Polynomial ℤ)=C (sign M : ℤ) := by simp [sign]
    rw [sg]
    have hh := twice_card_matching hm
    simp only [card_univ,Fintype.card_fin] at hh
    exact (natDegree_C_mul_le ..).trans ((degree_mass ..).trans (by omega))
  · simp
theorem coeff_truncated (A : Matrix (Fin N) (Fin N) ℤ) (k : ℕ) :
    (truncated k (linear A)).coeff (N/2)=truncated k A := by
  unfold truncated
  rw [finsetSum_coeff]
  apply sum_congr rfl
  intro F _
  have const : (-2:Polynomial ℤ)^F.card=C ((-2:ℤ)^F.card) := by simp
  rw [const,coeff_C_mul,signedLayer,signedLayer,finsetSum_coeff]
  congr 1
  apply sum_congr rfl
  intro M hm
  split
  · have sg : (sign M : Polynomial ℤ)=C (sign M : ℤ) := by simp [sign]
    have hh := twice_card_matching hm
    simp only [card_univ,Fintype.card_fin] at hh
    rw [sg,coeff_C_mul,show N/2=M.card by omega,coeff_mass]
  · simp
theorem trunc_mod (A : Matrix (Fin N) (Fin N) ℤ) (k : ℕ) :
    ((truncated k A : ℤ) : ZMod (2^k))=((haf A : ℤ) : ZMod (2^k)) := by
  let f := Int.castRingHom (ZMod (2^k))
  have eq : f (haf A)=haf (A.map f) := by simp [haf,hafOn,mass]
  change f _=f _
  rw [map_truncated,eq]
  exact (truncation k _ univ).symm
def numerator (k : ℕ) (A : Matrix (Fin N) (Fin N) ℤ) :=
  ∑ i∈range (N/2+1),PermanentMod.Scalar.kernel (N/2) i *
    (truncated k (linear A)).eval ((PermanentMod.Scalar.scale (N/2) k : ℤ)*i)
def denom (N k : ℕ) := (N/2).factorial * (PermanentMod.Scalar.scale (N/2) k)^(N/2)
theorem numerator_eq (A : Matrix (Fin N) (Fin N) ℤ) (k : ℕ) :
    numerator k A = (denom N k : ℤ)*truncated k A := by
  have hh := PermanentMod.Scalar.interpolate _ (degree_truncated A k) (PermanentMod.Scalar.scale (N/2) k)
  rw [coeff_truncated] at hh
  simpa [numerator,denom] using hh
theorem decode (A : Matrix (Fin N) (Fin N) ℤ) (k : ℕ) :
    (numerator k A % ((denom N k:ℤ)*2^k))/(denom N k : ℤ) = haf A % (2:ℤ)^k := by
  have pos : 0 < (denom N k : ℤ) := by exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (pow_pos (PermanentMod.Scalar.scale_pos _ _) _)
  rw [numerator_eq,Int.mul_emod_mul_of_pos _ _ pos,Int.mul_ediv_cancel_left _ pos.ne']
  exact_mod_cast (ZMod.intCast_eq_intCast_iff' _ _ _).mp (trunc_mod A k)
theorem eval_linear (A : Matrix (Fin N) (Fin N) ℤ) (z : ℤ) :
    (linear A).map (evalRingHom z)=shifted A z := by
  ext i j
  change (evalRingHom z) _ = _ + z*A i j
  simp [linear,mul_comm]
theorem eval_truncated (A : Matrix (Fin N) (Fin N) ℤ) (z : ℤ) (k : ℕ) :
    (truncated k (linear A)).eval z=truncated k (shifted A z) := by
  rw [←coe_evalRingHom,map_truncated,eval_linear]
end HafnianMod
