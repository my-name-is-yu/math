import BinaryGram
import BinaryHankel

open scoped BigOperators Polynomial
open Polynomial

namespace WTensor

noncomputable section

/-- A binary form is its linear functional on affine weight monomials through
    the degree. Left and right each reserve n slots. Passive slots are ordinary
    binary slots contracted with the zero-coordinate functional in the proof. -/
structure BinaryBlock (K : Type*) [Field K] where
  n : ℕ
  hinges : ℕ
  passive : ℕ
  value : K[X] →ₗ[K] K

namespace BinaryBlock

variable {K : Type*} [Field K]

abbrev Side (b : BinaryBlock K) := Fin (b.n + 1)
abbrev Slot (b : BinaryBlock K) := (Fin b.n ⊕ Fin (b.n + b.passive)) ⊕ Fin b.hinges
abbrev Choice (b : BinaryBlock K) := (b.Side × b.Side) × (Fin b.hinges → Bool)

def bitPower (b : Bool) : K[X] := if b then X else 1

def coordinates (b : BinaryBlock K) (p : b.Slot → Bool) : K :=
  b.value (∏ j, bitPower (p j))

def productTensor {I : Type*} [Fintype I] (bs : I → BinaryBlock K) :
    OrdinaryTensor K (fun _ : (i : I) × (bs i).Slot => Bool) :=
  fun p => ∏ i, (bs i).coordinates (fun j => p ⟨i,j⟩)

private def bits (j : ℕ) {n : ℕ} (k : Fin n) : Bool := decide (k.val < j)

private theorem bits_power {n j : ℕ} (hj : j ≤ n) :
    (∏ k : Fin n, bitPower (K := K) (bits j k)) = X ^ j := by
  induction n with
  | zero => simp_all
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    by_cases h : j ≤ n
    · simpa [bits,bitPower,Nat.not_lt.mpr h] using ih h
    · have h' : j = n+1 := by omega
      subst j
      have e (k : Fin n) : k.val < n+1 := by omega
      simp [bits,bitPower,e,pow_succ]

private def pick (b : BinaryBlock K) (q : b.Choice) : b.Slot → Bool
  | .inl (.inl j) => bits q.1.1 j
  | .inl (.inr j) => bits q.1.2 j
  | .inr j => q.2 j

private theorem picked (b : BinaryBlock K) (q : b.Choice) :
    b.coordinates (b.pick q) =
      b.value (X^q.1.1.val * X^q.1.2.val * ∏ j, bitPower (q.2 j)) := by
  simp only [coordinates,Fintype.prod_sum_type,pick]
  rw [bits_power (by omega), bits_power (by omega)]

abbrev Hinge {I : Type*} (bs : I → BinaryBlock K) := (i : I) × Fin (bs i).hinges
abbrev Basic {I : Type*} (bs : I → BinaryBlock K) := (i : I) → (bs i).Side
abbrev Extra {I : Type*} (bs : I → BinaryBlock K) (h : Hinge bs) :=
  (i : {i : I // i ≠ h.1}) → (bs i).Side

/-- Expanding two side tests and arbitrary independent binary hinge tests
    at once. Used both on the decomposition and on polynomial-valued targets. -/
private theorem local_expand {R L H : Type*} [CommSemiring R] [Fintype L] [Fintype H]
    [DecidableEq H] (l r x y : L → R) (w z : H → Bool → R) :
    (∑ a, l a*x a) * (∑ b, r b*y b) * (∏ h, ∑ k, w h k*z h k) =
      ∑ q : (L × L) × (H → Bool),
        (l q.1.1 * r q.1.2 * ∏ h, w h (q.2 h)) *
        (x q.1.1 * y q.1.2 * ∏ h, z h (q.2 h)) := by
  rw [Fintype.prod_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.prod_mul_distrib]
  ring

private theorem poly_repr (b : BinaryBlock K) (P : K[X]) (hp : P.natDegree ≤ b.n) :
    (∑ j : b.Side, C (P.coeff j) * X^j.val) = P := by
  simp only [C_mul_X_pow_eq_monomial]
  rw [Fin.sum_univ_eq_sum_range (fun j => monomial j (P.coeff j))]
  exact (P.as_sum_range' _ (by omega)).symm

private def localWeight (b : BinaryBlock K) (l r : K[X]) (w : Fin b.hinges → Bool → K)
    (q : b.Choice) := l.coeff q.1.1 * r.coeff q.1.2 * ∏ h, w h (q.2 h)

private theorem target_expand (b : BinaryBlock K) (l r : K[X])
    (hl : l.natDegree ≤ b.n) (hr : r.natDegree ≤ b.n) (w : Fin b.hinges → Bool → K) :
    b.value (l*r*∏ h, (C (w h false) + C (w h true)*X)) =
      ∑ q : b.Choice, b.localWeight l r w q * b.coordinates (b.pick q) := by
  let e := local_expand (R := K[X]) (fun a : b.Side => C (l.coeff a))
    (fun a : b.Side => C (r.coeff a)) (fun a => X^a.val) (fun a => X^a.val)
    (fun h j => C (w h j)) (fun _ => bitPower)
  simp only [poly_repr b l hl, poly_repr b r hr, Fintype.sum_bool, bitPower,
    Bool.false_eq_true, if_false, if_true, mul_one] at e
  simp_rw [add_comm (C (w _ true) * X) (C (w _ false))] at e
  rw [e, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [picked, localWeight, ← map_prod, ← map_mul, ← map_mul, ← smul_eq_C_mul, map_smul]
  rfl

variable {I : Type*} [Fintype I] [DecidableEq I] (bs : I → BinaryBlock K)

abbrev Factors (r : ℕ) := Fin r → ((i : I) × (bs i).Slot) → Bool → K

def leftAtom {r : ℕ} (f : Factors bs r) (s : Fin r) (i : I) (l : K[X]) :=
  ∑ a : (bs i).Side, l.coeff a * ∏ j : Fin (bs i).n, f s ⟨i,.inl (.inl j)⟩ (bits a j)

def rightAtom {r : ℕ} (f : Factors bs r) (s : Fin r) (i : I) (l : K[X]) :=
  ∑ a : (bs i).Side, l.coeff a *
    ∏ j : Fin ((bs i).n+(bs i).passive), f s ⟨i,.inl (.inr j)⟩ (bits a j)

def hingeAtom {r : ℕ} (f : Factors bs r) (s : Fin r) (h : Hinge bs) :=
  f s ⟨h.1,.inr h.2⟩

omit [Fintype I] [DecidableEq I] in
private theorem atom_expand {r : ℕ} (f : Factors bs r) (s : Fin r) (i : I)
    (l v : K[X]) (w : Fin (bs i).hinges → Bool → K) :
    leftAtom bs f s i l * rightAtom bs f s i v *
      (∏ h, ∑ k, w h k * hingeAtom bs f s ⟨i,h⟩ k) =
    ∑ q : (bs i).Choice, (bs i).localWeight l v w q *
      ∏ j, f s ⟨i,j⟩ ((bs i).pick q j) := by
  unfold leftAtom rightAtom
  rw [local_expand]
  simp only [localWeight,Fintype.prod_sum_type,pick,hingeAtom]

/-- Contract the arbitrary ordinary decomposition itself. Every slot has its
    own vector. Side polynomials act by one representative bit pattern per
    weight and hinge tests act by independent binary functionals. -/
theorem separated_moment {r : ℕ} (f : Factors bs r)
    (hf : ∀ p, productTensor bs p = ∑ s, ∏ j, f s j (p j))
    (l v : (i : I) → K[X]) (hl : ∀ i, (l i).natDegree ≤ (bs i).n)
    (hv : ∀ i, (v i).natDegree ≤ (bs i).n) (w : Hinge bs → Bool → K) :
    (∑ s, (∏ i, leftAtom bs f s i (l i)) * (∏ i, rightAtom bs f s i (v i)) *
      ∏ h, ∑ k, w h k * hingeAtom bs f s h k) =
    ∏ i, (bs i).value (l i * v i * ∏ h, (C (w ⟨i,h⟩ false) + C (w ⟨i,h⟩ true)*X)) := by
  classical
  simp_rw [Fintype.prod_sigma, ← Finset.prod_mul_distrib, atom_expand, Fintype.prod_sum,
    target_expand _ _ _ (hl _) (hv _), Fintype.prod_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  simp only [Finset.prod_mul_distrib, ← Finset.mul_sum]
  congr 1
  have h := (hf (fun j => (bs j.1).pick (q j.1) j.2)).symm
  simpa only [productTensor,Fintype.prod_sigma] using h

def hankel (b : BinaryBlock K) : Matrix b.Side b.Side K :=
  fun i j => b.value (X^i.val * X^j.val)

def degree (b : BinaryBlock K) := 2*b.n + b.hinges + b.passive

/-- All hypotheses are one-block polynomial identities or a Hankel minor.
    The companion recurrence supplies the minor below. No condition mentions
    a decomposition or its Gram matrix. -/
structure RowData (b : BinaryBlock K) where
  root : K
  tail : K[X]
  pivot : b.Side
  basic_det : b.hankel.det ≠ 0
  small : 0 < b.hinges → tail.natDegree < b.n
  apolar : 0 < b.hinges → ∀ Q : K[X], Q.natDegree + (b.n+1) ≤ b.degree →
    b.value ((X-C root)^2 * tail * Q) = 0
  detected : 0 < b.hinges → b.value ((X-C root) * tail * X^pivot.val) ≠ 0

private def centered (b : BinaryBlock K) (d : b.RowData) : K[X] := X - C d.root

private def linearWeight (b : BinaryBlock K) (d : b.RowData) (t : K) : K[X] :=
  C (1-t) + C t * b.centered d

private theorem linearWeight_degree (b : BinaryBlock K) (d : b.RowData) (t : K) :
    (b.linearWeight d t).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le
  · simp
  · exact (natDegree_C_mul_le _ _).trans (le_of_eq (natDegree_X_sub_C _))

private theorem mix_bound (b : BinaryBlock K) (d : b.RowData) (t : Fin b.hinges → K)
    (h : Fin b.hinges) (R : K[X]) (hr : R.natDegree ≤ b.n) :
    (R * ∏ j ∈ Finset.univ.erase h, b.linearWeight d (t j)).natDegree + (b.n+1) ≤ b.degree := by
  have h₁ := natDegree_mul_le (p := R) (q := ∏ j ∈ Finset.univ.erase h, b.linearWeight d (t j))
  have h₂ := Polynomial.natDegree_prod_le (Finset.univ.erase h) (fun j => b.linearWeight d (t j))
  have h₃ : (∑ j ∈ Finset.univ.erase h, (b.linearWeight d (t j)).natDegree) ≤
      ∑ _j ∈ Finset.univ.erase h, 1 :=
    Finset.sum_le_sum fun j _ => b.linearWeight_degree d _
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ h),
    Finset.card_univ, Fintype.card_fin] at h₃
  unfold degree
  have := h.isLt
  omega

variable (data : ∀ i, (bs i).RowData)

private def insertSide (h : Hinge bs) (q : Extra bs h) (P : K[X]) (i : I) : K[X] :=
  if hi : i = h.1 then P else X^(q ⟨i,hi⟩).val

private def rowP (h : Hinge bs) (q : Extra bs h) (shift : Bool) :=
  insertSide bs h q (if shift then (bs h.1).centered (data h.1) * (data h.1).tail
    else (data h.1).tail)

private def columnP : (Basic bs ⊕ Sigma (Extra bs)) → I → K[X]
  | .inl q, i => X^(q i).val
  | .inr ⟨h,q⟩, i => insertSide bs h q (X^(data h.1).pivot.val) i

private def atomTests {r : ℕ} (f : Factors bs r) :
    HingeTests K (Hinge bs) (Fin r) (Basic bs) (Extra bs) where
  zeroBit s h := hingeAtom bs f s h false
  oneBit s h := hingeAtom bs f s h true - (data h.1).root * hingeAtom bs f s h false
  basic q s := ∏ i, leftAtom bs f s i (X^(q i).val)
  anchor h q s := ∏ i, leftAtom bs f s i (rowP bs data h q false i)
  shifted h q s := ∏ i, leftAtom bs f s i (rowP bs data h q true i)
  right q s := ∏ i, rightAtom bs f s i (columnP bs data q i)

omit [Fintype I] [DecidableEq I] in
private theorem sideBound {j : I} (a : (bs j).Side) :
    (X^a.val : K[X]).natDegree ≤ (bs j).n := by simp; omega

omit [Fintype I] in
private theorem insertBound (h : Hinge bs) (q : Extra bs h) (P : K[X])
    (hp : P.natDegree ≤ (bs h.1).n) (i : I) :
    (insertSide bs h q P i).natDegree ≤ (bs i).n := by
  unfold insertSide
  split
  · subst i; exact hp
  · exact sideBound bs _

omit [Fintype I] in
private theorem rowBound (h : Hinge bs) (q : Extra bs h) (shift : Bool) (i : I) :
    (rowP bs data h q shift i).natDegree ≤ (bs i).n := by
  have ht := (data h.1).small (by have := h.2.isLt; omega)
  apply insertBound
  cases shift
  · exact ht.le
  · have hdeg : ((bs h.1).centered (data h.1)).natDegree ≤ 1 :=
      le_of_eq (natDegree_X_sub_C _)
    have := natDegree_mul_le (p := (bs h.1).centered (data h.1)) (q := (data h.1).tail)
    simp only [Bool.false_eq_true, if_true, if_false]
    omega

omit [Fintype I] in
private theorem colBound (q : Basic bs ⊕ Sigma (Extra bs)) (i : I) :
    (columnP bs data q i).natDegree ≤ (bs i).n := by
  rcases q with q | ⟨h,q⟩
  · exact sideBound bs _
  · exact insertBound bs _ _ _ (sideBound bs _) _

private def target (l v : I → K[X]) (t : Hinge bs → K) :=
  ∏ i, (bs i).value (l i * v i * ∏ h, (bs i).linearWeight (data i) (t ⟨i,h⟩))

private theorem mixed {r : ℕ} (f : Factors bs r)
    (hf : ∀ p, productTensor bs p = ∑ s, ∏ j, f s j (p j))
    (l v : I → K[X]) (hl : ∀ i, (l i).natDegree ≤ (bs i).n)
    (hv : ∀ i, (v i).natDegree ≤ (bs i).n) (t : Hinge bs → K) :
    (∑ s, (∏ i, leftAtom bs f s i (l i)) * (∏ i, rightAtom bs f s i (v i)) *
      ∏ h, (atomTests bs data f).weight t s h) = target bs data l v t := by
  let w (h : Hinge bs) : Bool → K := fun k =>
    if k then t h else (1-t h) - t h * (data h.1).root
  have e := separated_moment bs f hf l v hl hv w
  have hw s h : (∑ k, w h k * hingeAtom bs f s h k) = (atomTests bs data f).weight t s h := by
    simp [w,Fintype.sum_bool,HingeTests.weight,atomTests]
    ring
  have hp (i : I) (h : Fin (bs i).hinges) :
      C (w ⟨i,h⟩ false) + C (w ⟨i,h⟩ true) * X = (bs i).linearWeight (data i) (t ⟨i,h⟩) := by
    simp [w,linearWeight,centered]
    ring
  simp_rw [hw,hp] at e
  exact e

/-- Inserting a marked bit replaces only that hinge's parameter. -/
private theorem inserted {r : ℕ} (f : Factors bs r)
    (hf : ∀ p, productTensor bs p = ∑ s, ∏ j, f s j (p j))
    (h : Hinge bs) (i : Extra bs h) (j : Basic bs ⊕ Sigma (Extra bs))
    (t : Hinge bs → K) (shift bit : Bool) :
    let D := atomTests bs data f
    D.moment (if shift then D.shifted h i else D.anchor h i) (D.right j) h t
      (fun s => if bit then D.oneBit s h else D.zeroBit s h) =
      target bs data (rowP bs data h i shift) (columnP bs data j)
        (Function.update t h (if bit then 1 else 0)) := by
  dsimp only
  let u := Function.update t h (if bit then 1 else 0)
  rw [← mixed bs data f hf _ _ (rowBound bs data h i shift) (colBound bs data j) u]
  apply Finset.sum_congr rfl
  intro s _
  let D := atomTests bs data f
  have ep : (∏ k, D.weight u s k) =
      (if bit then D.oneBit s h else D.zeroBit s h) * D.tail t s h := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h)]
    change D.weight u s h * D.tail u s h = _
    have ht : D.tail u s h = D.tail t s h := by
      apply Finset.prod_congr rfl
      intro k hk
      simp only [u,HingeTests.weight,Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [ht]
    cases bit <;> simp [u,HingeTests.weight]
  rw [ep]
  cases shift <;> simp [D,atomTests,mul_assoc]

@[simp] private theorem linearWeight_zero (b : BinaryBlock K) (d : b.RowData) :
    b.linearWeight d 0 = 1 := by simp [linearWeight]

@[simp] private theorem linearWeight_one (b : BinaryBlock K) (d : b.RowData) :
    b.linearWeight d 1 = b.centered d := by simp [linearWeight]

private theorem marked_target (h : Hinge bs) (q : Extra bs h) (P : K[X]) (R : I → K[X])
    (t : Hinge bs → K) (z : K) :
    target bs data (insertSide bs h q P) R (Function.update t h z) =
      (bs h.1).value (P * R h.1 * ((bs h.1).linearWeight (data h.1) z *
        ∏ j ∈ Finset.univ.erase h.2, (bs h.1).linearWeight (data h.1) (t ⟨h.1,j⟩))) *
      ∏ k : {k : I // k ≠ h.1}, (bs k).value (X^(q k).val * R k *
        ∏ j, (bs k).linearWeight (data k) (t ⟨k,j⟩)) := by
  rcases h with ⟨i,h⟩
  unfold target
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  congr 1
  · simp only [insertSide,dif_pos rfl]
    congr 2
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h)]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hn : (⟨i,j⟩ : Hinge bs) ≠ ⟨i,h⟩ := by simpa using Finset.ne_of_mem_erase hj
    rw [Function.update_of_ne hn]
  · apply Finset.prod_congr rfl
    intro k _
    simp only [insertSide,dif_neg k.property]
    congr 2
    apply Finset.prod_congr rfl
    intro j _
    have hn : (⟨k.val,j⟩ : Hinge bs) ≠ ⟨i,h⟩ := fun e => k.property (congrArg Sigma.fst e)
    rw [Function.update_of_ne hn]

private def productMatrix {J : Type*} [Fintype J] {V : J → Type*}
    (M : (i : J) → Matrix (V i) (V i) K) : Matrix (∀ i,V i) (∀ i,V i) K :=
  fun x y => ∏ i, M i (x i) (y i)

private theorem productMatrix_det {J : Type*} [Fintype J] [DecidableEq J]
    {V : J → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : (i : J) → Matrix (V i) (V i) K) (hm : ∀ i, (M i).det ≠ 0) :
    (productMatrix M).det ≠ 0 := by
  have inv : productMatrix M * productMatrix (fun i => (M i)⁻¹) = 1 := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [productMatrix, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i x => M i (a i) x * (M i)⁻¹ x (b i))]
    change (∏ i, (M i * (M i)⁻¹) (a i) (b i)) = _
    simp_rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hm _)), Matrix.one_apply]
    rw [Finset.prod_ite_zero]
    by_cases e : a = b
    · simp [e]
    · have hn : ¬ ∀ i, a i = b i := fun hi => e (funext hi)
      simp only [Finset.mem_univ,true_implies, if_neg hn,if_neg e]
  have hid := congrArg Matrix.det inv
  rw [Matrix.det_mul,Matrix.det_one] at hid
  exact left_ne_zero_of_mul_eq_one hid

private theorem gram_identities {r : ℕ} (f : Factors bs r)
    (hf : ∀ p, productTensor bs p = ∑ s, ∏ j, f s j (p j)) :
    (atomTests bs data f).Identities := by
  let D := atomTests bs data f
  constructor
  · intro h i j t
    have h₁ := inserted bs data f hf h i j t false true
    have h₀ := inserted bs data f hf h i j t true false
    simp only [Bool.false_eq_true,if_true,if_false,rowP,marked_target,
      linearWeight_zero,linearWeight_one,one_mul] at h₁ h₀
    rw [h₁,h₀]
    congr 2
    ring
  · intro h i j t
    have e := inserted bs data f hf h i j t true true
    simp only [if_true,rowP,marked_target,linearWeight_one] at e
    rw [e]
    apply mul_eq_zero_of_left
    let b := bs h.1
    let d := data h.1
    let Q := columnP bs data j h.1 *
      ∏ k ∈ Finset.univ.erase h.2, b.linearWeight d (t ⟨h.1,k⟩)
    have bound := b.mix_bound d (fun k => t ⟨h.1,k⟩) h.2 _ (colBound bs data j h.1)
    have zero := d.apolar (by have := h.2.isLt; omega) Q bound
    convert zero using 2
    dsimp [Q,b,d,centered]
    ring
  · have eq : D.basicMatrix 0 = productMatrix fun i => (bs i).hankel := by
      ext a b
      have e := mixed bs data f hf (fun i => X^(a i).val) (fun i => X^(b i).val)
        (fun _ => sideBound bs _) (fun _ => sideBound bs _) 0
      simpa [D,HingeTests.basicMatrix,atomTests,columnP,target,productMatrix,hankel,mul_assoc]
        using e
    change (D.basicMatrix 0).det ≠ 0
    rw [eq]
    exact productMatrix_det _ fun i => (data i).basic_det
  · intro h
    let d := data h.1
    let v := (bs h.1).value ((bs h.1).centered d * d.tail * X^d.pivot.val)
    let H := productMatrix fun k : {k : I // k ≠ h.1} => (bs k.val).hankel
    have eq : D.anchorMatrix h = v • H := by
      ext a b
      have e := inserted bs data f hf h a (.inr ⟨h,b⟩) 0 false true
      change D.moment (D.anchor h a) (D.right (.inr ⟨h,b⟩)) h 0 (fun s => D.oneBit s h) = _
      simp only [Bool.false_eq_true,if_true,if_false,rowP,marked_target,
        linearWeight_one,Pi.zero_apply,linearWeight_zero,Finset.prod_const_one,mul_one] at e
      rw [e]
      simp only [Matrix.smul_apply,smul_eq_mul,v,d,H,productMatrix,hankel,columnP,insertSide,
        dif_pos rfl]
      congr 1
      · congr 1
        simp [mul_comm, mul_left_comm, mul_assoc]
      · apply Finset.prod_congr rfl
        intro k _
        rw [dif_neg k.property]
    change (D.anchorMatrix h).det ≠ 0
    rw [eq, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (d.detected (by have := h.2.isLt; omega)))
      (productMatrix_det _ fun k => (data k.val).basic_det)

include data in
/-- The ordinary decomposition supplies every Gram identity. The number of
    extra columns per active hinge is the product of the other side sizes. -/
theorem binary_product_budget [Infinite K] :
    OrdinaryRankAtLeast (productTensor bs)
      ((∏ i, ((bs i).n+1)) + ∑ h : Hinge bs, ∏ i : {i : I // i ≠ h.1}, ((bs i).n+1)) := by
  intro r ⟨f,hf⟩
  have e := (atomTests bs data f).atom_budget (gram_identities bs data f hf)
  simpa only [Basic, Extra, Fintype.card_pi, Side, Fintype.card_fin] using e

#print axioms separated_moment
#print axioms binary_product_budget

end BinaryBlock
end
end WTensor
