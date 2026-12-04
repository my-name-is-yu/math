import Phi.Factors

namespace SwapBound
open Matrix Finset
set_option backward.isDefEq.respectTransparency false

def cut {q} (tr : Bool) (A : Tensor q) : Matrix (Pair q) (Pair q) ℚ :=
  if tr then col A else row A

/-- A factorization with integral entries; the shared state may depend on the word. -/
def IntegralFactors {I : Type} (M : Matrix I I ℚ) (D : ℕ) (S : Type) [Fintype S] (K : ℕ) : Prop :=
  ∃ f : Bool → I → S → ℤ,
    (∀ side i k, (f side i k).natAbs ≤ K) ∧
      ∀ i j, (D:ℚ)*M i j = ∑ k, (f false i k : ℚ) * (f true j k : ℚ)

theorem integral_seed_factors {b J} (A : Fin J → Tensor b) :
    ∃ D K : ℕ, 0 < D ∧ ∀ j tr, IntegralFactors (cut tr (A j)) D (Fin (cut tr (A j)).rank) K := by
  classical
  obtain ⟨D,f,hD,eqn⟩ := integer_seed A
  let Idx := (j : Fin J) × (tr : Bool) × Bool × Pair b × Fin (cut tr (A j)).rank
  let size : Idx → ℕ := fun ⟨j,tr,side,i,k⟩ => (f j tr side i k).natAbs
  refine ⟨D^2,univ.sup size, pow_pos hD _, fun j tr => ⟨f j tr, ?_,?_⟩⟩
  · intro side i k
    exact le_sup (f := size) (mem_univ (⟨j,tr,side,i,k⟩ : Idx))
  · intro i k
    simpa only [Nat.cast_pow,cut] using eqn j tr i k

theorem integer_prod {a b D E K L} {S U : Type} [Fintype S] [Fintype U]
    (tr : Bool) {A : Tensor a} {B : Tensor b}
    (ha : IntegralFactors (cut tr A) D S K) (hb : IntegralFactors (cut tr B) E U L) :
    IntegralFactors (cut tr (prodTensor A B)) (D*E) (S × U) (K*L) := by
  obtain ⟨f,hf,ef⟩ := ha
  obtain ⟨g,hg,eg⟩ := hb
  let e := pairShuffle a b
  refine ⟨fun side i k => f side (e i).1 k.1 * g side (e i).2 k.2, ?_, ?_⟩
  · intro side i k
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (hf ..) (hg ..)
  · intro i j
    have entry : cut tr (prodTensor A B) i j = cut tr A (e i).1 (e j).1 * cut tr B (e i).2 (e j).2 := by cases tr <;> rfl
    rw [entry,Nat.cast_mul, show (D:ℚ)*E*(_*_) =
      (D * cut tr A (e i).1 (e j).1) * (E * cut tr B (e i).2 (e j).2) by ring, ef, eg, sum_mul, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro k _
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    push_cast
    ring

def State {b J} (A : Fin J → Tensor b) (tr : Bool) :
    (n : ℕ) → Word n J → Type
  | 0, _ => Unit
  | n+1, w => State A tr n (fun i => w i.succ) × Fin (cut tr (A (w 0))).rank

noncomputable instance stateFintype {b J} (A : Fin J → Tensor b) (tr : Bool) :
    (n : ℕ) → (w : Word n J) → Fintype (State A tr n w)
  | 0, _ => inferInstanceAs (Fintype Unit)
  | n+1, w => @instFintypeProd _ _ (stateFintype A tr n (fun i => w i.succ)) _

theorem state_card {b J} (A : Fin J → Tensor b) (tr : Bool) (n) (w : Word n J) :
    Fintype.card (State A tr n w) = ∏ i, (cut tr (A (w i))).rank := by
  induction n with
  | zero => simp [State]
  | succ n ih => simp [State,Fintype.card_prod,ih,Fin.prod_univ_succ,Nat.mul_comm]

theorem word_integral {b J D K} {A : Fin J → Tensor b}
    (h : ∀ j tr, IntegralFactors (cut tr (A j)) D (Fin (cut tr (A j)).rank) K)
    (tr : Bool) (n) (w : Word n J) :
    IntegralFactors (cut tr (wordTensor A n w)) (D^n) (State A tr n w) (K^n) := by
  induction n with
  | zero =>
    refine ⟨fun _ _ _ => 1, by simp, ?_⟩
    intro i j
    let _ : Subsingleton (Fin (b^0)) := inferInstanceAs (Subsingleton (Fin 1))
    cases tr <;> simp [State,wordTensor,cut,row,col,flip,swap] <;> constructor <;> apply Subsingleton.elim
  | succ n ih =>
    exact integer_prod tr (ih (fun i => w i.succ)) (h (w 0) tr)

abbrev TypeState {b J n} (A : Fin J → Tensor b) (tr : Bool) (t : Profile n J) :=
  (w : {w : Word n J // counts w = t}) × State A tr n w.val

theorem type_state_card {b J n} (A : Fin J → Tensor b) (tr : Bool) (t : Profile n J) :
    Fintype.card (TypeState A tr t) = columns t (fun j => (cut tr (A j)).rank) := by
  classical
  rw [Fintype.card_sigma]
  have p (w : {w : Word n J // counts w = t}) : Fintype.card (State A tr n w.val) =
      ∏ j, (cut tr (A j)).rank ^ (t j).val := by
    obtain ⟨w,rfl⟩ := w
    rw [state_card]
    simpa [counts] using (prod_fiberwise' univ w (fun j => (cut tr (A j)).rank)).symm
  simp [p,columns,Fintype.card_subtype]

theorem typed_integral {b J D K n} {A : Fin J → Tensor b}
    (h : ∀ j tr, IntegralFactors (cut tr (A j)) D (Fin (cut tr (A j)).rank) K)
    (tr : Bool) (t : Profile n J) :
    IntegralFactors (cut tr (typed A t)) (D^n) (TypeState A tr t) (K^n) := by
  classical
  choose f hf eqn using word_integral h tr n
  refine ⟨fun side i k => f k.1.val side i k.2, fun side i k => hf .., ?_⟩
  intro i j
  have entry : cut tr (typed A t) i j =
      ∑ w : {w : Word n J // counts w = t}, cut tr (wordTensor A n w.val) i j := by
    cases tr <;> simp only [cut,typed,row,col,flip, Bool.false_eq_true, ↓reduceIte] <;> exact sum_subtype _ (by simp) _
  rw [entry,mul_sum,Fintype.sum_sigma]
  exact sum_congr rfl fun w _ => eqn w.val i j

end SwapBound
