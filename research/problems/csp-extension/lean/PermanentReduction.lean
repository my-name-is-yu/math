import PermanentResidues

noncomputable section
namespace PermanentMod
open Finset Polynomial Matrix Packing Residues
variable {N : ℕ}

theorem map_signed {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T)
    (A : Square N S) (p : Equiv.Perm (Fin N)→Prop) [DecidablePred p] :
    φ (signedSum A p)=signedSum (A.map φ) p := by
  simp [signedSum,term,apply_ite]

theorem map_layer {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T)
    (A : Square N S) (a t : ℕ) : φ (layer A a t)=layer (A.map φ) a t := by
  simp [layer,map_signed]

def liftInt (N b : ℕ) : Polynomial ℤ →+* Residues.T N b :=
  (reduce N).comp (Polynomial.mapRingHom (Int.castRingHom (R b)))

theorem top_int {b : ℕ} (p : Polynomial ℤ) : top (liftInt N b p)=(p.coeff N : R b) := by
  change top (reduce N _) = _
  rw [top_reduce]; simp

def reducedA (b : ℕ) (A : Square N ℤ) : Square N (R b) := A.map (Int.castRingHom _)
def Bmat (b : ℕ) (A : Square N ℤ) : Square N (Residues.T N b) :=
  (linearMatrix A).map (liftInt N b)
def Umat (b : ℕ) (A : Square N ℤ) : Square N (Residues.T N b) :=
  finiteInverse (constantMatrix (reducedA b A)) (variableZ N)

theorem B_is (b : ℕ) (A : Square N ℤ) :
    Bmat b A = 1 + (variableZ N : Residues.T N b) • constantMatrix (reducedA b A) := by
  rw [←reduced_matrix]
  ext i j
  by_cases e : i=j <;> simp [Bmat,liftInt,linearMatrix,reducedA,Matrix.one_apply,e]

theorem BU (b : ℕ) (A : Square N ℤ) : Bmat b A * Umat b A=1 := by
  rw [B_is]; exact inverse_ok _ z_nil

/-- The exact integer before reducing precision. -/
def coeffLayer (A : Square N ℤ) (a t : ℕ) : ℤ := (layer (linearMatrix A) a t).coeff N

def modularNumerator (A : Square N ℤ) (b a t : ℕ) : R b :=
  top (∑ E : Pattern a with E.val.card=t, (Bmat b A).det *
    ∑ π : Equiv.Perm (Fin a), ((π.sign:ℤ):Residues.T N b)*
      unpack N b (base N a b)
        (WeightedCSP.Factors.value (packedTables b ((Bmat b A).map lift)
          ((Umat b A).map lift) E π)).toNat)

theorem numerator_ok (A : Square N ℤ) (b a t : ℕ) : modularNumerator A b a t =
    ((a.factorial:ℤ)*coeffLayer A a t : ℤ) := by
  unfold modularNumerator
  simp_rw [unpack_value]
  rw [←layer_pieces _ _ (BU b A),Bmat,←map_layer]
  have h := top_int (N:=N) (b:=b) (C (a.factorial:ℤ)*layer (linearMatrix A) a t)
  rw [map_mul] at h
  simpa [liftInt,coeffLayer] using h

def recover (A : Square N ℤ) (k a t : ℕ) : R k :=
  ((oddPart a : R k)⁻¹)*
    (((modularNumerator A (k+valuation a) a t).val : ℤ)/(2:ℤ)^valuation a : ℤ)

theorem recover_ok (A : Square N ℤ) (k a t : ℕ) :
    recover A k a t=(coeffLayer A a t : R k) := by
  rw [recover,numerator_ok,ZMod.val_intCast]
  simpa using division a k (coeffLayer A a t)

theorem mod_layers (A : Square N ℤ) (k : ℕ) :
    (A.permanent:R k) = ∑ t ∈ range k, (-2:R k)^t *
      ∑ a ∈ range (2*t+1), (coeffLayer A a t:R k) := by
  let φ := Polynomial.mapRingHom (Int.castRingHom (R k))
  let A' := (linearMatrix A).map φ
  have h₂ : (2:R k)^k=0 := by exact_mod_cast ZMod.natCast_self (2^k)
  have pp : (2:Polynomial (R k))^k=0 := by
    simpa only [map_pow,map_ofNat,map_zero] using congrArg C h₂
  have h := congrArg (fun p : Polynomial (R k) => p.coeff N) (truncated_layers A' k pp)
  have ah : A'.permanent = φ (linearMatrix A).permanent := by simp [A',Matrix.permanent]
  have lhs : A'.permanent.coeff N = (A.permanent:R k) := by rw [ah]; simp [φ,top_permanent]
  have pow (t : ℕ) : (-2:Polynomial (R k))^t = C ((-2:R k)^t) := by rw [map_pow,map_neg,map_ofNat]
  simp only [lhs,finsetSum_coeff,pow,coeff_C_mul] at h
  rw [h]
  apply sum_congr rfl; intro t _
  congr 1
  apply sum_congr rfl; intro a _
  rw [show layer A' a t = φ (layer (linearMatrix A) a t) from (map_layer ..).symm]
  simp [φ,coeffLayer]

/-- Exact algebraic reduction for all N,k. Each numerator uses the ordinary
table values for 4t variables and occurrence bound three. -/
theorem permanent_from_tables (A : Square N ℤ) (k : ℕ) :
    (A.permanent:R k) =
    ∑ t ∈ range k, (-2:R k)^t * ∑ a ∈ range (2*t+1), recover A k a t := by
  simp only [recover_ok,mod_layers]

end PermanentMod
