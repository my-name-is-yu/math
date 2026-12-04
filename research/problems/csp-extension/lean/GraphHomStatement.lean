import Theorem
import Wrap.Defs
import Mathlib.Combinatorics.SimpleGraph.Maps

noncomputable section
namespace GraphHomCount
open WeightedCSP Groundwork Turing Finset
/-- A list (indexed by Fin m) of distinct strictly ordered endpoint pairs. -/
structure Pattern (v m : ℕ) where
  edge : Fin m → Fin v × Fin v
  increasing : ∀ j,(edge j).1 < (edge j).2
  uniqueEdge : Function.Injective edge

def graph {v m} (H : Pattern v m) : SimpleGraph (Fin v) where
  Adj a b := ∃ j,H.edge j=(a,b) ∨ H.edge j=(b,a)
  symm := ⟨by rintro a b ⟨j,h⟩; exact ⟨j,h.symm⟩⟩
  loopless := ⟨by intro a; rintro ⟨j,h|h⟩ <;> have e:=H.increasing j <;> simp [h] at e⟩

def degree {v m} (H : Pattern v m) (a : Fin v) :=
  (univ.filter fun j => (H.edge j).1=a ∨ (H.edge j).2=a).card

def count {v n m} (H : Pattern v m) (G : SimpleGraph (Fin n)) := Nat.card ((graph H).Hom G)

def matrix {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : Fin n) : ℤ :=
  if G.Adj a b then 1 else 0

def endpoints {v m} (H : Pattern v m) (w : ℕ) :=
  (List.ofFn H.edge).flatMap fun e => Serial.packet w (e.1.val:ℤ) ++ Serial.packet w (e.2.val:ℤ)

def host {n} (A : Fin n→Fin n→ℤ) (w : ℕ) := (List.ofFn (Encode.paired A)).flatMap (Serial.packet w)

/-- m,v,n,w are unary headers. One host matrix then m endpoint pairs, all
in packets of one sign bit and w low-to-high magnitude bits. -/
def input {v n m} (H : Pattern v m) (A : Fin n→Fin n→ℤ) (b : ℕ) :=
  let w := Raw.width v b
  Serial.header m (Serial.header v (Serial.header n (Serial.header w (host A w ++ endpoints H w))))

def Claim (d : ℕ) : Prop :=
  ∃ (machine : TM2ComputableAux Bool Bool) (C : ℕ), (∀ i,Finite (machine.tm.Γ i)) ∧
    ∀ {v n m} (H : Pattern v m) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    2≤n → (∀ a,degree H a≤d) → ∃ t, Wrap.Outputs machine (input H (matrix G) 0)
      (Compile.output (count H G:ℤ)) t ∧ (t:ℝ)≤(n:ℝ)^((C:ℝ)*(max 2 v:ℕ)/
        Real.sqrt (Real.logb 2 (2*((max 2 v:ℕ):ℝ))))

end GraphHomCount
