import PermanentHostMatrix

noncomputable section
namespace PermanentMod.Jobs
open Finset Equiv Matrix Scalar Border
variable {N : ℕ}

/-- Exactly one entry per labelled shape, including its small-minor permutation. -/
abbrev Job (k : ℕ) := (t : Fin k) × (a : Fin (2*t.val+1)) ×
  ({E : Pattern a.val // E.val.card=t.val} × Perm (Fin a.val))
abbrev jobs (k : ℕ) := Fintype.card (Job k)

def E {k} (q : Job k) := q.2.2.1.val
def pi {k} (q : Job k) := q.2.2.2
def mulWeight {k} (q : Job k) : ℤ :=
  (-2:ℤ)^q.1.val * ((2*k).factorial/q.2.1.val.factorial : ℕ) * ((pi q).sign : ℤ)

def evalB (A : Square N ℤ) (k i : ℕ) : Square N (ZMod (modulus N k)) :=
  1+((scale N k*i:ℕ):ZMod (modulus N k)) • A.map (Int.castRingHom _)
def evalU (A : Square N ℤ) (k i : ℕ) : Square N (ZMod (modulus N k)) :=
  neumann (A.map (Int.castRingHom _)) ((scale N k*i:ℕ):ZMod (modulus N k)) (rounds N k)

theorem scalar_nil (N k i : ℕ) : ((scale N k*i:ℕ):ZMod (modulus N k))^(rounds N k)=0 := by
  rw [←Nat.cast_pow,ZMod.natCast_eq_zero_iff]
  exact nil_modulus N k i

theorem scalar_inverse (A : Square N ℤ) (k i : ℕ) : evalB A k i * evalU A k i = 1 :=
  neumann_ok _ (scalar_nil N k i)

def scalarMap (N k i : ℕ) : Polynomial ℤ →+* ZMod (modulus N k) :=
  (Int.castRingHom _).comp (Polynomial.evalRingHom ((scale N k:ℤ)*i))

theorem evalB_eq (A : Square N ℤ) (k i : ℕ) :
    (linearMatrix A).map (scalarMap N k i) = evalB A k i := by
  ext u v; by_cases h : u=v <;> simp [scalarMap,linearMatrix,evalB,Matrix.one_apply,h,mul_comm]

theorem scalar_layer (A : Square N ℤ) (k i a t : ℕ) :
    scalarMap N k i (Polynomial.C (a.factorial:ℤ)*layer (linearMatrix A) a t) =
      ∑ E : Pattern a with E.val.card=t, (evalB A k i).det *
        ∑ π : Perm (Fin a), ((π.sign:ℤ):ZMod (modulus N k))*piece (evalB A k i) (evalU A k i) E.val π := by
  rw [map_mul,map_layer,evalB_eq]
  simpa [scalarMap] using layer_pieces _ _ (scalar_inverse A k i) a t

def liftNat {m} (M : Square N (ZMod m)) : Square N ℤ := M.map (fun z => (z.val:ℤ))

def integralTables (A : Square N ℤ) (k i : ℕ) (q : Job k) :=
  Shape.tables (liftNat (evalB A k i)) (liftNat (evalU A k i)) (E q) (pi q)

theorem tables_mod (A : Square N ℤ) (k i : ℕ) (q : Job k) :
    (WeightedCSP.Factors.value (integralTables A k i q) : ZMod (modulus N k)) =
    piece (evalB A k i) (evalU A k i) (E q).val (pi q) := by
  let _ : NeZero (modulus N k) := ⟨(modulus_pos N k).ne'⟩
  rw [integralTables,Shape.value]
  change (Int.castRingHom _) _ = _
  rw [Packing.map_piece]
  simp [liftNat,Matrix.map_map,Function.comp_def]

def answer (A : Square N ℤ) (k i : ℕ) (q : Job k) : ℤ :=
  kernel N i * mulWeight q * ((evalB A k i).det.val:ℤ) * WeightedCSP.Factors.value (integralTables A k i q)

theorem all_jobs (A : Square N ℤ) (k : ℕ) :
    (numerator A k : ZMod (modulus N k)) =
    ∑ i : Fin (N+1), ∑ q : Job k, (answer A k i q : ZMod (modulus N k)) := by
  classical
  let _ : NeZero (modulus N k) := ⟨(modulus_pos N k).ne'⟩
  unfold numerator
  push_cast
  simp_rw [Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  conv_lhs => enter [2,t]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl; intro t _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl; intro a _
  rw [Fintype.sum_prod_type]
  let c : ZMod (modulus N k) := (kernel N i : ℤ)*((-2:ZMod (modulus N k))^t.val)*
      (((2*k).factorial/a.val.factorial:ℕ):ZMod (modulus N k))
  have H := scalar_layer A k i a t
  have linear : ∀ j : {E : Pattern a.val // E.val.card=t.val}, ∀ π : Perm (Fin a.val),
      (answer A k i ⟨t,a,j,π⟩ : ZMod (modulus N k)) =
      c * ((evalB A k i).det * (((π.sign:ℤ):ZMod (modulus N k))*piece (evalB A k i) (evalU A k i) j.val.val π)) := by
    intro j π
    unfold answer
    push_cast
    rw [tables_mod A k i ⟨t,a,j,π⟩]
    simp [mulWeight,E,pi,c]; simp only [←Int.natCast_ediv,Int.cast_natCast]; ring
  calc _ = c * (scalarMap N k i (Polynomial.C (a.val.factorial:ℤ)*layer (linearMatrix A) a t)) := by
         simp [c,scalarMap]; simp only [←Int.natCast_ediv,Int.cast_natCast]; ring
       _ = _ := by
         rw [H,Finset.sum_subtype (F:=inferInstanceAs (Fintype {E : Pattern a.val // E.val.card=t.val})) (p:=fun E : Pattern a.val => E.val.card=t.val) _ (by simp)]
         simp only [mul_sum,linear]

end PermanentMod.Jobs
