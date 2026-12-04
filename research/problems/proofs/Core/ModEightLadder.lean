import Core.ModFourRegular
import Core.DCAuditBounded

namespace ModEightLadder
open Module LinearMap
noncomputable section
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
abbrev Pair (k V : Type*) [Field k] [AddCommGroup V] [Module k V] := Module.Dual k V × V
def transfer (D : V →ₗ[k] V) (w : Pair k V) : Pair k V := (w.1.comp D,D w.2)

/-- At the equality threshold a totally singular space is its own polar orthogonal. -/
theorem self_polar (W : Submodule k (Pair k V)) (null : ∀ w ∈ W,w.1 w.2=0)
    (full : finrank k W=finrank k V) : (LinearMap.dualProd k V).orthogonal W=W := by
  let B := LinearMap.dualProd k V
  have inc : W ≤ B.orthogonal W := by
    intro x hx y hy
    have sum := null (x+y) (W.add_mem hx hy)
    simp only [Prod.fst_add,Prod.snd_add,LinearMap.add_apply,map_add,null x hx,null y hy,
      zero_add,add_zero] at sum
    simpa [B,LinearMap.dualProd_apply_apply,add_comm] using sum
  have zero : LinearMap.ker B=⊥ := LinearMap.separatingLeft_iff_ker_eq_bot.mp
    ((LinearMap.separatingLeft_dualProd k V).mpr (Module.Free.chooseBasis k V).eval_injective)
  have dim := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B:=B) W
  rw [zero,inf_bot_eq] at dim
  simp [Module.finrank_prod,Subspace.dual_finrank_eq] at dim
  change B.orthogonal W=W
  apply (Submodule.eq_of_le_of_finrank_le inc _).symm
  change finrank k (B.orthogonal W) ≤ finrank k W
  rw [full] at dim ⊢
  omega

/-- Vanishing of the cubic with one kernel direction makes its transfer preserve W. -/
theorem transfer_mem (W : Submodule k (Pair k V)) (null : ∀ w ∈ W,w.1 w.2=0)
    (full : finrank k W=finrank k V) (D : V →ₗ[k] V)
    (cubic : ∀ w ∈ W,w.1 (D w.2)=0) {x : Pair k V} (hx : x∈W) : transfer D x∈W := by
  rw [← self_polar W null full]
  intro y hy
  have sum := cubic (x+y) (W.add_mem hx hy)
  simp only [Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply,cubic x hx,cubic y hy,
    zero_add,add_zero] at sum
  simpa [transfer,LinearMap.dualProd_apply_apply,add_comm] using sum

/-- All powers of the same kernel-direction matrix have zero contraction, in every characteristic. -/
theorem moments_zero (W : Submodule k (Pair k V)) (null : ∀ w ∈ W,w.1 w.2=0)
    (full : finrank k W=finrank k V) (D : V →ₗ[k] V)
    (cubic : ∀ w ∈ W,w.1 (D w.2)=0) (j : ℕ) (x : Pair k V) (hx : x∈W) :
    x.1 ((D^j) x.2)=0 := by
  induction j using Nat.twoStepInduction generalizing x with
  | zero => simpa using null x hx
  | one => simpa using cubic x hx
  | more n ih _ =>
    have eq := ih (transfer D x) (transfer_mem W null full D cubic hx)
    change x.1 (D ((D^n) (D x.2)))=0 at eq
    rw [show n+2=(n+1)+1 by omega,pow_succ' D (n+1),pow_succ D n]
    exact eq

#print axioms self_polar
#print axioms transfer_mem
#print axioms moments_zero
end
end ModEightLadder

namespace ModEightLadder
open Polynomial
/-- Only the first three Hasse coefficients of an arbitrary polynomial survive at 2 mod 8. -/
theorem eval_two (f : Polynomial (ZMod 8)) :
    f.eval 2 = f.coeff 0+2*f.coeff 1+4*f.coeff 2 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add,coeff_add,hp,hq]; ring
  | monomial n a =>
    obtain _|_|_|n := n
    · simp
    · simp [Polynomial.coeff_monomial,mul_comm]
    · simp [Polynomial.coeff_monomial]; ring
    · simp [Polynomial.coeff_monomial, pow_succ, show (n+1+1+1) ≠ 2 by omega]
      ring_nf
      simp [show (8:ZMod 8)=0 by decide]

/-- Uniform formula for every input in the fibre of a binary point, including affine pencils. -/
theorem affine_fibre {σ : Type*} (f : MvPolynomial σ (ZMod 8)) (a u v : σ → ZMod 8) :
    let g := MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (u i) +
        Polynomial.X^2 * Polynomial.C (v i)) f
    MvPolynomial.eval (fun i => a i+2*u i+4*v i) f=g.coeff 0+2*g.coeff 1+4*g.coeff 2 := by
  dsimp only
  rw [← eval_two]
  let line := fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (u i) +
    Polynomial.X^2 * Polynomial.C (v i)
  change _ = ((Polynomial.evalRingHom (2 : ZMod 8)).comp
    (MvPolynomial.eval₂Hom Polynomial.C line)) f
  apply DFunLike.congr_fun
  apply MvPolynomial.ringHom_ext
  · intro c; simp
  · intro i; simp [line]; ring

#print axioms eval_two
#print axioms affine_fibre
end ModEightLadder

namespace ModEightLadder
open MvPolynomial
abbrev red : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 8) _
/-- A formal error divisible by 4 is constant on each binary fibre, even as a function mod 8. -/
theorem error_constant {σ : Type*} (f g h : MvPolynomial σ (ZMod 8)) (lift : f=g+4*h)
    (a b : σ → ZMod 8) (same : ∀ i, red (a i)=red (b i)) :
    eval a f-eval a g=eval b f-eval b g := by
  have he : red (eval a h)=red (eval b h) := by
    rw [MvPolynomial.map_eval,MvPolynomial.map_eval]
    rw [show (red ∘ a)=(red ∘ b) from _root_.funext same]
  have lemma4 : ∀ x y : ZMod 8,red x=red y → (4:ZMod 8)*x=4*y := by decide
  simpa [lift] using lemma4 _ _ he

/-- A cofactor which is a unit mod 2 corrects either possible high bit. -/
theorem one_entry_correction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod 8)) (i j : ι) (h : red (A.cramer (Pi.single i 1) j) = 1) :
    ∃ B : Matrix ι ι (ZMod 8), B.det=A.det+4 ∧
      ∀ u v, B u v = A u v ∨ B u v = A u v + 4 := by
  classical
  let col : ι → ZMod 8 := fun u => A u j + 4 * (Pi.single i 1 : ι → ZMod 8) u
  refine ⟨A.updateCol j col,?_,?_⟩
  · change A.cramer col j = _
    change A.cramer ((fun u => A u j)+(4:ZMod 8) • Pi.single i 1) j = _
    rw [map_add,map_smul]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have base : A.cramer (fun u => A u j) j=A.det := by
      change (A.updateCol j (fun u => A u j)).det = _
      simp
    rw [base]
    have odd : ∀ x : ZMod 8,red x=1 → (4:ZMod 8)*x=4 := by decide
    rw [odd _ h]
  · intro u v
    by_cases hv : v=j
    · subst v
      by_cases hu : u=i
      · subst u; simp [col]
      · simp [col,Pi.single_eq_of_ne hu]
    · simp [Matrix.updateCol_ne hv]
#print axioms error_constant
#print axioms one_entry_correction
end ModEightLadder

namespace ModEightLadder
open Module LinearMap
noncomputable section
variable {k V E : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup E] [Module k E] [FiniteDimensional k E]

private theorem rank_on_subspace {F Y : Type*} [AddCommGroup F] [Module k F]
    [FiniteDimensional k F] [AddCommGroup Y] [Module k Y] (O : Submodule k F) (G : O →ₗ[k] Y) :
    finrank k (range G) + finrank k (ker G) = finrank k O :=
  LinearMap.finrank_range_add_finrank_ker G

omit [FiniteDimensional k E] in
/-- Four independent second-polar directions occupy four dimensions of W-perp modulo W.
Stated for a general rank rather than just four. -/
theorem quartic_rank_bound (W : Submodule k (Pair k V)) (U : E →ₗ[k] Pair k V)
    (inc : W ≤ (dualProd k V).orthogonal W)
    (lands : ∀ x,U x ∈ (dualProd k V).orthogonal W) :
    let B := dualProd k V
    let P := (B.compl₁₂ U U)
    finrank k (range P) + 2*finrank k W ≤ 2*finrank k V := by
  let B := dualProd k V
  let O := B.orthogonal W
  let W' : Submodule k O := W.comap O.subtype
  let F := U.codRestrict O lands
  let G : O →ₗ[k] Module.Dual k E := B.compl₁₂ O.subtype U
  let P := B.compl₁₂ U U
  change finrank k (range P) + 2*finrank k W ≤ 2*finrank k V
  have incl : W' ≤ ker G := by
    intro x hx
    apply LinearMap.ext
    intro y
    exact lands y x.val hx
  have image : range P ≤ range G := by
    rintro _ ⟨x,rfl⟩
    exact ⟨F x,rfl⟩
  have i := Submodule.finrank_mono incl
  have a := Submodule.finrank_mono image
  have b := rank_on_subspace O G
  have e : finrank k W'=finrank k W := (Submodule.comapSubtypeEquivOfLe inc).finrank_eq
  have zero : LinearMap.ker B=⊥ := separatingLeft_iff_ker_eq_bot.mp
    ((separatingLeft_dualProd k V).mpr (Module.Free.chooseBasis k V).eval_injective)
  have dim := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B:=B) W
  rw [zero,inf_bot_eq] at dim
  simp [Module.finrank_prod,Subspace.dual_finrank_eq] at dim
  change finrank k W + finrank k O = finrank k V + finrank k V at dim
  have i' : finrank k W ≤ finrank k (ker G) := e ▸ i
  have a' : finrank k (range P) ≤ finrank k (range G) := a
  have bound : finrank k (range P) + finrank k W ≤ finrank k O := by
    rw [← b]
    exact Nat.add_le_add a' i'
  calc
    _ = finrank k W + (finrank k (range P)+finrank k W) := by omega
    _ ≤ finrank k W + finrank k O := Nat.add_le_add_left bound _
    _ = 2*finrank k V := by rw [dim]; omega

#print axioms quartic_rank_bound
end
end ModEightLadder

namespace ModEightLadder
open Module LinearMap
noncomputable section
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

def transferLinear (D : V →ₗ[k] V) : Pair k V →ₗ[k] Pair k V :=
  D.dualMap.prodMap D

/-- The remaining bridge from a pencil is explicit: singularity of the kernel, and its
quadratic, mixed cubic and rank-two mixed quartic coefficient tests. -/
theorem four_jet_size [Infinite k]
    (T : ModFourDC.Sq 4 k →ₗ[k] Pair k V) (D : ModFourDC.Sq 4 k → (V →ₗ[k] V))
    (low : ∀ h ∈ ker T, h.rank≤2)
    (null : ∀ y,(T y).1 (T y).2=0)
    (cubic : ∀ h ∈ ker T,∀ y,(T y).1 (D h (T y).2)=0)
    (quartic : ∀ h ∈ ker T,h.rank=2 →
      let U := (transferLinear (D h)).comp T
      4≤finrank k (range ((dualProd k V).compl₁₂ U U))) :
    11 ≤ finrank k V+1 := by
  let W := range T
  have dim := T.finrank_range_add_finrank_ker
  have ambient : finrank k (ModFourDC.Sq 4 k)=16 := by simp [ModFourDC.Sq,Module.finrank_matrix]
  rw [ambient] at dim
  have lowdim := DCAudit.bounded_space (ker T) 2 low
  change finrank k (ker T) ≤ 8 at lowdim
  have inc : W ≤ (dualProd k V).orthogonal W := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    have e := null (x+y)
    simp only [map_add, Prod.fst_add,Prod.snd_add,LinearMap.add_apply,null,zero_add,add_zero] at e
    simpa [dualProd_apply_apply,add_comm] using e
  by_cases has : ∃ h ∈ ker T,h.rank=2
  · obtain ⟨h,hh,rank⟩ := has
    let U := (transferLinear (D h)).comp T
    have lands (x) : U x ∈ (dualProd k V).orthogonal W := by
      rintro _ ⟨y,rfl⟩
      have e := cubic h hh (x+y)
      simp only [map_add,Prod.fst_add,Prod.snd_add,LinearMap.add_apply,cubic h hh,zero_add,add_zero] at e
      simpa [U,transferLinear,dualProd_apply_apply,add_comm] using e
    have hi := quartic h hh rank
    have a := quartic_rank_bound W U inc lands
    change 4 ≤ finrank k (range ((dualProd k V).compl₁₂ U U)) at hi
    change finrank k (range ((dualProd k V).compl₁₂ U U)) + 2*finrank k (range T) ≤ 2*finrank k V at a
    omega
  · have small := DCAudit.bounded_space (ker T) 1 (fun h hh => by
          have bound := low h hh
          have ne : h.rank≠2 := fun eq => has ⟨h,hh,eq⟩
          omega)
    have le := ModFourDC.row_column_bound T null
    change finrank k (ker T) ≤ 4 at small
    have cnt : 16 ≤ finrank k V+4 := by
      rw [← dim]
      exact Nat.add_le_add le small
    omega

#print axioms four_jet_size
end
end ModEightLadder

namespace ModEightLadder
open MvPolynomial
/-- Once a mod-4 formal representation is fixed, the same scalar correction works on
*all* inputs above one binary point. Its coefficient is the high-bit error at this point. -/
theorem fibre_repair {σ : Type*} (f g h cofactor : MvPolynomial σ (ZMod 8))
    (lift : f=g+4*h) (a : σ → ZMod 8) (odd : red (eval a cofactor)=1) :
    ∃ c : ZMod 8,∀ b : σ → ZMod 8,(∀ i,red (a i)=red (b i)) →
      eval b f = eval b (g+C (4*c)*cofactor) := by
  refine ⟨eval a h,?_⟩
  intro b same
  have err := error_constant f g h lift a b same
  have co : red (eval b cofactor)=1 := by
    rw [← odd,MvPolynomial.map_eval,MvPolynomial.map_eval,
      show (red ∘ a)=(red ∘ b) from _root_.funext same]
  have val : ∀ s x : ZMod 8,red x=1 → 4*s*x=4*s := by decide
  simp only [map_add,map_mul,eval_C,val _ _ co]
  have base : eval a f-eval a g=4*eval a h := by simp [lift]
  rw [base] at err
  linear_combination -err

#print axioms fibre_repair
end ModEightLadder

namespace ModEightLadder
open Matrix
/-- The Schur calculation in the s^3=0 jet ring requires no division by a factorial.
Use J=sD; this isolates the first three contractions without differentiating. -/
theorem schur_three_terms {R : Type*} [CommRing R] {r : ℕ} (J : Matrix (Fin r) (Fin r) R)
    (u : Matrix (Fin 1) (Fin r) R) (v : Matrix (Fin r) (Fin 1) R) (nil : J^3=0) :
    (fromBlocks (1+J) v u 0).det =
      -(1+J).det*((u*v) 0 0-(u*J*v) 0 0+(u*J^2*v : Matrix (Fin 1) (Fin 1) R) 0 0) := by
  let K := 1-J+J^2
  have left : K*(1+J)=1 := by
    dsimp [K]
    calc _=1+J^3 := by noncomm_ring
         _=1 := by simp [nil]
  have right : (1+J)*K=1 := by
    dsimp [K]
    calc _=1+J^3 := by noncomm_ring
         _=1 := by simp [nil]
  let _ : Invertible (1+J) := ⟨K,left,right⟩
  rw [det_fromBlocks₁₁,Matrix.det_fin_one]
  change _ * ((0-u*K*v : Matrix (Fin 1) (Fin 1) R) 0 0)=_
  simp [K,Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul]
  ring

#print axioms schur_three_terms
end ModEightLadder
