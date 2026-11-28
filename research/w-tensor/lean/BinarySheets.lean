import BinarySylvester

open scoped BigOperators Polynomial
open Polynomial

namespace WTensor.BinaryCover
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- One parameter works on every rational sheet. U and V can be identical
    across sheets. A finite set of intersection coordinates can be excluded. -/
theorem simultaneous_sheet_roots {S : Type*} [Fintype S] (V U : S → K[X])
    (cop : ∀ s, IsCoprime (V s) (U s)) (deg : ∀ s, (U s).natDegree < (V s).natDegree)
    (avoid : S → Finset K) :
    ∃ bad : Finset K, ∀ e ∉ bad, ∀ s,
      let f := V s + C e * U s
      f.Separable ∧ Fintype.card (f.rootSet K) = (V s).natDegree ∧
        ∀ x ∈ avoid s, f.eval x ≠ 0 := by
  classical
  choose bad hb using fun s => BinaryBlock.cofinite_separable_pencil (cop s)
    (Nat.zero_lt_of_lt (deg s))
  refine ⟨Finset.univ.biUnion (fun s => bad s ∪
    (avoid s).image (fun x => -(V s).eval x / (U s).eval x)), fun e he s => ?_⟩
  have hs : e ∉ bad s ∪ (avoid s).image (fun x => -(V s).eval x / (U s).eval x) :=
    fun h => he (Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,h⟩)
  have sep := hb s e (fun h => hs (Finset.mem_union_left _ h))
  refine ⟨sep, (card_rootSet_eq_natDegree sep (IsAlgClosed.splits_domain _)).trans
    (natDegree_add_eq_left_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt (deg s))), ?_⟩
  intro x hx h
  simp only [eval_add,eval_mul,eval_C] at h
  have u : (U s).eval x ≠ 0 := by
    intro hz
    have v : (V s).eval x = 0 := by simpa [hz] using h
    have := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mp (cop s) x
    simp [v,hz] at this
  apply hs
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  exact ⟨x,hx, (div_eq_iff u).mpr (by linear_combination -h)⟩

/-- Ratios on different sheets are recovered from the ordered tuple and its
    first, nonzero coordinate. The common value of z^c need not separate it. -/
def sheetTuple {I : Type*} (v : I → K) (z : K) : Option I → K
  | none => z
  | some i => v i * z

omit [IsAlgClosed K] [CharZero K] in
theorem sheetTuple_injective {I S : Type*} {v : S → I → K} (hv : Function.Injective v)
    {f : S → K[X]} (hn : ∀ s, (f s).eval 0 ≠ 0) :
    Function.Injective (fun x : (s : S) × (f s).rootSet K =>
      sheetTuple (v x.1) x.2.val) := by
  rintro ⟨s,x⟩ ⟨t,y⟩ h
  have hz : x.val = y.val := congrFun h none
  have xn : x.val ≠ 0 := by
    intro z
    have eq := (mem_rootSet.mp x.property).2
    simp [z,hn s] at eq
  have st : s=t := hv (funext fun i => mul_right_cancel₀ xn
    (show v s i * x.val = v t i * x.val by simpa [sheetTuple,← hz] using congrFun h (some i)))
  subst t
  exact congrArg (Sigma.mk s) (Subtype.ext hz)

/-- All c rotations exist as distinct scalars, including over algebraically
    closed fields with no chosen embedding into the complex numbers. -/
def rotations (K : Type*) [Field K] (c : ℕ) := ((X : K[X])^c-C 1).rootSet K

instance (c : ℕ) : Fintype (rotations K c) := inferInstanceAs (Fintype (Polynomial.rootSet _ _))

theorem rotations_card {c : ℕ} (hc : 0 < c) : Fintype.card (rotations K c) = c := by
  change Fintype.card (((X : K[X])^c-C 1).rootSet K) = c
  rw [card_rootSet_eq_natDegree (separable_X_pow_sub_C 1 (by exact_mod_cast hc.ne') one_ne_zero)
    (IsAlgClosed.splits_domain _),natDegree_X_pow_sub_C]

omit [IsAlgClosed K] [CharZero K] in
theorem rotation_pow {c : ℕ} (ξ : rotations K c) : ξ.val^c=1 := by
  have h := (mem_rootSet.mp ξ.property).2
  simpa using sub_eq_zero.mp (show ξ.val^c - 1=0 by simpa using h)

def ratios {I : Type*} {c : ℕ} (ξ : I → rotations K c) : Option I → K
  | none => 1
  | some i => (ξ i).val

omit [IsAlgClosed K] [CharZero K] in
theorem ratios_pow {I : Type*} {c : ℕ} (ξ : I → rotations K c) (i : Option I) :
    ratios ξ i ^ c = 1 := by cases i <;> simp [ratios,rotation_pow]

/-- A ramified cover z^c=t occurs in every block. The L_i can have multiple
    roots and can repeat. Off a finite parameter set the full final system
    has exactly (c+sum δ_i)c^(m-1) distinct ordered solutions. -/
theorem repeated_cyclic_points {I : Type*} [Fintype I] {c : ℕ} (hc : 0<c)
    (δ : Option I → ℕ) (L : Option I → K[X]) (hd : ∀ i, (L i).natDegree ≤ δ i)
    (h0 : ∀ i, (L i).eval 0 ≠ 0) :
    ∃ bad : Finset K, ∀ a ∉ bad,
      ∃ pts : Fin ((c+∑ i, δ i)*c^Fintype.card I) → (Option I → K),
        Function.Injective pts ∧ ∀ v, (∃ s, pts s=v) ↔
          (∀ i, v i ^c = v none ^c) ∧
            v none ^c * (∏ i, v i ^δ i) + a * (∏ i, (L i).eval (v i)) = 0 := by
  classical
  let D := c + ∑ i, δ i
  let S := I → rotations K c
  let b (s : S) := ∏ i, ratios s i ^ δ i
  have bn (s : S) : b s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ (fun h => by simpa [h,zero_pow hc.ne'] using ratios_pow s i)
  let A (s : S) : K[X] := C (b s)⁻¹ * ∏ i, (L i).comp (C (ratios s i)*X)
  have A0 (s : S) : (A s).eval 0 ≠ 0 := by
    simpa [A,eval_prod,eval_comp] using mul_ne_zero (inv_ne_zero (bn s))
      (Finset.prod_ne_zero_iff.mpr (fun i _ => h0 i) : (∏ i, (L i).eval 0) ≠ 0)
  have Dpos : 0<D := by dsimp [D]; omega
  have deg (s : S) : (A s).natDegree < ((X : K[X])^D).natDegree := by
    rw [natDegree_X_pow]
    apply (natDegree_C_mul_le _ _).trans_lt
    apply (natDegree_prod_le Finset.univ _).trans_lt
    have bound (i : Option I) : ((L i).comp (C (ratios s i)*X)).natDegree ≤ δ i :=
      natDegree_comp_le.trans (by
        have := natDegree_C_mul_le (ratios s i) (X : K[X])
        rw [natDegree_X] at this
        exact (Nat.mul_le_mul (hd i) this).trans (by simp))
    exact (Finset.sum_le_sum (fun i _ => bound i)).trans_lt (by dsimp [D];omega)
  have cop (s : S) : IsCoprime ((X : K[X])^D) (A s) := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mpr
    intro x
    by_cases h : x=0 <;> simp [h,pow_ne_zero,A0 s]
  obtain ⟨bad,hbad⟩ := simultaneous_sheet_roots (fun _ : S => (X : K[X])^D) A cop deg
    (fun _ => {0})
  refine ⟨insert 0 bad, fun a ha => ?_⟩
  have an : a ≠ 0 := fun h => ha (Finset.mem_insert.mpr (.inl h))
  have good := hbad a (fun h => ha (Finset.mem_insert_of_mem h))
  let f (s : S) := (X : K[X])^D + C a * A s
  have card : Fintype.card ((s : S) × (f s).rootSet K) = D*c^Fintype.card I := by
    rw [Fintype.card_sigma]
    simp only [f,(good _).2.1,natDegree_X_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    simp [S,Fintype.card_fun,rotations_card hc,mul_comm]
  let e := (Fintype.equivFinOfCardEq card).symm
  let mk (s : S) (z : K) := sheetTuple (fun i => (s i).val) z
  have mkval (s : S) (z : K) (i : Option I) : mk s z i = ratios s i*z := by
    cases i <;> simp [mk,sheetTuple,ratios]
  have inj : Function.Injective (fun p : (s : S) × (f s).rootSet K => mk p.1 p.2.val) :=
    sheetTuple_injective (f := f) (v := fun (s : S) i => (s i).val)
      (fun _ _ h => _root_.funext fun i => Subtype.ext (congrFun h i))
      (fun s => (good s).2.2 0 (by simp))
  have eqn (s : S) (z : K) :
      b s * (f s).eval z = z^c*(∏ i, mk s z i ^ δ i) + a*(∏ i,(L i).eval (mk s z i)) := by
    simp only [f,eval_add,eval_pow,eval_X,eval_mul,eval_C,A,eval_prod,eval_comp,mkval,mul_pow,
      Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,D,pow_add]
    change b s * (_ + a * ((b s)⁻¹ * _)) = z^c * (b s * _) + a * _
    linear_combination a * (∏ i, (L i).eval (ratios s i*z)) * (mul_inv_cancel₀ (bn s))
  refine ⟨fun j => mk (e j).1 (e j).2.val, inj.comp e.injective, fun v => ⟨?_,?_⟩⟩
  · rintro ⟨j,rfl⟩
    let p := e j
    have root := (mem_rootSet.mp p.2.property).2
    have hroot : (f p.1).eval p.2.val = 0 := by simpa using root
    constructor
    · intro i
      change mk p.1 p.2.val i ^c = p.2.val ^c
      rw [mkval,mul_pow,ratios_pow,one_mul]
    · exact (eqn p.1 p.2.val).symm.trans (by rw [hroot,mul_zero])
  · rintro ⟨rot,eq⟩
    have zn : v none ≠ 0 := by
      intro h
      have vz (i : Option I) : v i=0 := by
        have hh := rot i
        rw [h,zero_pow hc.ne'] at hh
        exact (pow_eq_zero_iff hc.ne').mp hh
      simp only [vz,zero_pow hc.ne',zero_mul,zero_add,mul_eq_zero] at eq
      exact eq.elim an ((Finset.prod_ne_zero_iff.mpr fun i _ => h0 i))
    have hrot (i : I) : (v (some i)/v none)^c=1 := by rw [div_pow,rot,div_self (pow_ne_zero _ zn)]
    have xn : (X^c-C (1:K) : K[X]) ≠ 0 := by
      intro h; have := congrArg natDegree h; rw [natDegree_X_pow_sub_C,natDegree_zero] at this; omega
    let s : S := fun i => ⟨v (some i)/v none,(mem_rootSet_of_ne xn).mpr (by simp [hrot])⟩
    have mv : mk s (v none) = v := by
      funext i; cases i with
      | none => rfl
      | some i => exact div_mul_cancel₀ _ zn
    have root : (f s).eval (v none)=0 :=
      (mul_eq_zero.mp ((eqn s (v none)).trans (by simpa [mv] using eq))).resolve_left (bn s)
    have fnz : f s ≠ 0 := fun h => (good s).2.2 0 (by simp) (by change (f s).eval 0=0;rw [h,eval_zero])
    let p : (s : S) × (f s).rootSet K :=
      ⟨s, v none,(mem_rootSet_of_ne fnz).mpr (by simpa using root)⟩
    exact ⟨e.symm p, by simpa [p] using (show mk (e (e.symm p)).1 (e (e.symm p)).2.val=v by
      rw [e.apply_symm_apply];exact mv)⟩

#print axioms simultaneous_sheet_roots
#print axioms repeated_cyclic_points
end
end WTensor.BinaryCover
