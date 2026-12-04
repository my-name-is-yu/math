import EvenPair37

namespace PermanentMod.EvenPair37
open Finset
variable {α : Type*}

/-- A row can follow either the baseline permutation or the next
port on the control cycle, then the baseline. -/
def successor (g : Equiv.Perm α) (x : α → Bool) (a : α) :=
  if x a then g a else a

theorem successor_bijective (g : Equiv.Perm α) (x : α → Bool) :
    Function.Bijective (successor g x) ↔ ∀ a,x (g a)=x a := by
  constructor
  · rintro ⟨inj,sur⟩ a
    cases h : x a <;> cases k : x (g a) <;> simp only [Bool.false_eq_true,Bool.true_eq_false] at * <;> try rfl
    · obtain ⟨b,hb⟩ := sur (g a)
      by_cases t : x b=true
      · have eq : b=a := g.injective (by simpa [successor,t] using hb)
        subst b; simp_all
      · have eq : b=g a := by simpa [successor,t] using hb
        subst b; simp_all
    · have eq : a=g a := inj (by simp [successor,h,k])
      rw [←eq,h] at k; contradiction
  · intro h
    have hi (a : α) : x (g.symm a)=x a := by simpa using (h (g.symm a)).symm
    have hl : Function.LeftInverse (successor g.symm x) (successor g x) := by
      intro a; cases z : x a <;> simp [successor,z,h]
    have hr : Function.RightInverse (successor g.symm x) (successor g x) := by
      intro a; cases z : x a <;> simp [successor,z,hi]
    exact ⟨hl.injective,hr.surjective⟩

theorem choice_along_cycle (g : Equiv.Perm α) (x : α → Bool)
    (h : Function.Bijective (successor g x)) (a : α) (k : ℕ) :
    x ((g^k) a)=x a := by
  induction k with
  | zero => simp
  | succ k ih => simpa only [pow_succ',Equiv.Perm.mul_apply,(successor_bijective g x).mp h,ih]

/-- Data vertices P, one helper H per cycle of a variable's local instructions.
jump h is the successor of the last vertex of local cycle h. -/
def splice {P H : Type*} (localNext : P → P) (tail : P → Option H)
    (jump : H → P) (forward : Equiv.Perm H) : P ⊕ H → P ⊕ H
  | .inl p => match tail p with
    | none => .inl (localNext p)
    | some h => .inr h
  | .inr h => .inl (jump (forward h))

def route {P H : Type*} (wire : P → P) (forward : Equiv.Perm H) : P ⊕ H → P ⊕ H
  | .inl p => .inl (wire p)
  | .inr h => .inr (forward.symm h)

theorem splice_returns {P H : Type*} (localNext wire : P → P) (tail : P → Option H)
    (jump : H → P) (forward : Equiv.Perm H) (p : P)
    (link : ∀ h,tail p=some h → jump h=localNext p) :
    let f := route wire forward ∘ splice localNext tail jump forward
    match f (.inl p) with
    | .inl q => q=wire (localNext p)
    | .inr h => f (.inr h)=.inl (wire (localNext p)) := by
  cases h : tail p with
  | none => simp [Function.comp,splice,route,h]
  | some j => simp [Function.comp,splice,route,h,link j h]

/-- Four extensions of compulsory arcs. False/true indicates that the
two arcs lie on the same/distinct original cycles, respectively. -/
def toggledCount (outside : ℕ) (separate a b : Bool) : ℕ :=
  outside + if separate then a.toNat+b.toNat else (xor a b).toNat

theorem four_extensions (outside : ℕ) (separate : Bool) :
    (∑ a : Bool,∑ b : Bool,(toggledCount outside separate a b).choose 2)%2=separate.toNat := by
  cases separate <;> simp [Fintype.sum_bool,toggledCount]
  · omega
  · have h := distinct_toggle outside
    convert h using 1 <;> congr 1 <;> omega

/-- Sum the cycle-cover fibres over all Boolean assignments. Accept is true
exactly when the closing arcs are on different cycles. -/
theorem projected_parity {β : Type*} [Fintype β] (accept : β → Bool) (rest : β → ℕ) :
    (∑ x,∑ a : Bool,∑ b : Bool,(toggledCount (rest x) (accept x) a b).choose 2)%2 =
      (∑ x,(accept x).toNat)%2 := by
  classical
  have go (s : Finset β) :
      (∑ x∈s,∑ a : Bool,∑ b : Bool,(toggledCount (rest x) (accept x) a b).choose 2) ≡
        (∑ x∈s,(accept x).toNat) [MOD 2] := by
    induction s using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | insert i s hi ih =>
      have h : (∑ a : Bool,∑ b : Bool,(toggledCount (rest i) (accept i) a b).choose 2) ≡
          (accept i).toNat [MOD 2] := by
        change _%2=_%2
        rw [four_extensions]
        cases accept i <;> decide
      simpa only [sum_insert hi] using h.add ih
  exact go univ

/-- A unit-weight cover for each assignment, and no others.
The graph construction proving the hypotheses is separate. -/
theorem programmed_exact {n : ℕ} {β : Type*} [Fintype β]
    (A : Matrix (Fin n) (Fin n) ℤ) (accept : β → Bool) (encode : β → Perm n)
    (unique : Function.Injective encode)
    (exhaustive : ∀ p ∉ Set.range encode,raw A p=0)
    (unit : ∀ x,raw A (encode x)=1)
    (count : ∀ x,evens (encode x)=if accept x then 2 else 0) :
    E A 2=∑ x,((accept x).toNat : ℤ) := by
  symm
  apply Fintype.sum_of_injective encode unique
  · intro p hp; simp [exhaustive p hp]
  · intro x
    have h := count x
    cases u : accept x <;> simp [u] at h <;>
      simp [unit,h,sign_even (encode x) (by rw [h]),Nat.choose]

/-- The five compulsory closing arcs are either on five distinct cycles,
or on a single cycle. All other lengths are even within these cycles
before inserting the odd subdivisions. Auxiliary cycles are odd. -/
def closingParts (accepted : Bool) : Finset (Finset (Fin 5)) :=
  if accepted then univ.image (fun x => {x}) else {univ}

def closingEven (marks : Finset (Fin 5)) (accepted : Bool) : ℕ :=
  ((closingParts accepted).filter (fun t => (t ∩ marks).card%2=0)).card

theorem two_extra_subdivisions (accepted : Bool) :
    closingEven {0} accepted=(if accepted then 4 else 0) ∧
    closingEven {0,1,2} accepted=(if accepted then 2 else 0) := by
  cases accepted <;> decide

theorem paper_count {n : ℕ} {β : Type*} [Fintype β]
    (A : Matrix (Fin n) (Fin n) ℤ) (accept : β → Bool) (encode : β → Perm n)
    (unique : Function.Injective encode) (exhaustive : ∀ p ∉ Set.range encode,raw A p=0)
    (unit : ∀ x,raw A (encode x)=1)
    (closing : ∀ x,evens (encode x)=closingEven {0,1,2} (accept x)) :
    E A 2=∑ x,((accept x).toNat : ℤ) :=
  programmed_exact A accept encode unique exhaustive unit
    (fun x => (closing x).trans (two_extra_subdivisions (accept x)).2)

#print axioms two_extra_subdivisions
#print axioms paper_count
#print axioms programmed_exact
#print axioms successor_bijective
#print axioms choice_along_cycle
#print axioms splice_returns
#print axioms four_extensions
#print axioms projected_parity
end PermanentMod.EvenPair37
