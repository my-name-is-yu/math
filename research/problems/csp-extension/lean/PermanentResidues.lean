import PermanentCalls

noncomputable section
namespace PermanentMod.Residues
open Finset Polynomial Packing
abbrev R (b : ℕ) := ZMod (2^b)
abbrev T (N b : ℕ) := Trunc (R b) N
variable {N b a : ℕ}
instance : NeZero (2^b) := ⟨by positivity⟩

def representative (z : T N b) : Polynomial (R b) := AdjoinRoot.modByMonicHom (monic_X_pow (N+1)) z
def lift (z : T N b) : Polynomial ℕ :=
  ∑ i ∈ range (N+1), monomial i ((representative z).coeff i).val

theorem lift_coeff (z : T N b) (j : ℕ) :
    (lift z).coeff j = if j≤N then ((representative z).coeff j).val else 0 := by
  simp [lift,finsetSum_coeff,coeff_monomial]

theorem lift_good (M : Square N (T N b)) : Good (M.map lift) b := by
  intro i j
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk; simp [Matrix.map_apply,lift_coeff,not_le.mpr hk]
  · intro k; simp only [Matrix.map_apply,lift_coeff]; split
    · exact ZMod.val_lt _
    · positivity

def packHom (N b : ℕ) : Polynomial ℕ →+* T N b :=
  (reduce N).comp (Polynomial.mapRingHom (Nat.castRingHom (R b)))

theorem lift_right (z : T N b) : packHom N b (lift z)=z := by
  have coeffs (j : ℕ) (hj : N<j) : (representative z).coeff j = 0 := by
    nontriviality (R b)
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective z
    simp only [representative,AdjoinRoot.modByMonicHom_mk]
    have e := natDegree_modByMonic_lt p (monic_X_pow (N+1)) (by
      intro h; have en := congrArg natDegree h; simp at en)
    apply coeff_eq_zero_of_natDegree_lt
    have e' : (p %ₘ X^(N+1)).natDegree < N+1 := by simpa using e
    omega
  have p : (lift z).map (Nat.castRingHom (R b)) = representative z := by
    ext j
    rw [coeff_map,lift_coeff]
    split <;> simp_all
  change reduce N ((lift z).map (Nat.castRingHom (R b)))=z
  rw [p]; exact AdjoinRoot.mk_leftInverse (monic_X_pow _) z

theorem map_lift (M : Square N (T N b)) : (M.map lift).map (packHom N b)=M := by
  ext; apply lift_right

/-- Coefficients 0 through N of a packed table result determine the
entire residue-class element used in the signed layer sum. -/
def unpack (N b : ℕ) (s w : ℕ) : T N b :=
  packHom N b (∑ j ∈ range (N+1), monomial j (w / s^j % s))

theorem truncate_map (p : Polynomial ℕ) :
    packHom N b (∑ j ∈ range (N+1), monomial j (p.coeff j)) = packHom N b p := by
  change AdjoinRoot.mk _ _ = AdjoinRoot.mk _ _
  rw [AdjoinRoot.mk_eq_mk]
  apply X_pow_dvd_iff.mpr
  intro j hj
  simp [coeff_sub,coeff_map,Polynomial.finsetSum_coeff,coeff_monomial,hj]

theorem unpack_value (B U : Square N (T N b)) (E : Pattern a) (π : Equiv.Perm (Fin a)) :
    let F := packedTables b (B.map lift) (U.map lift) E π
    unpack N b (base N a b) (WeightedCSP.Factors.value F).toNat = piece B U E.val π := by
  intro F
  dsimp only [F,packedTables]
  unfold unpack
  simp_rw [packed_value _ _ (lift_good B) (lift_good U) E π]
  rw [truncate_map,map_piece,map_lift,map_lift]

end PermanentMod.Residues
