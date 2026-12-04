import Core.GridCycleFixed
import Core.GridCyclePaths

namespace CyclicGrid
open Equiv Finset AvoidanceClasses GridCycleWalls
noncomputable section
open Classical
universe u
variable {R : Type*} [CommRing R]

namespace Layout
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- Pin a private edge for every wall, before taking odd paths. -/
def guard {v : ℕ} (B : Matrix ι ι R) : Matrix (ι ⊕ Fin v) (ι ⊕ Fin v) R
  | .inl i,.inl j => B i j
  | .inr i,.inr j => if i=j then 1 else 0
  | _,_ => 0
def addGuards (v : ℕ) (p : Perm ι) : Perm (ι ⊕ Fin v) := p.sumCongr (.refl _)
theorem guard_weight (v : ℕ) (B : Matrix ι ι R) (p : Perm ι) :
    (∏ i,guard B i (addGuards v p i))=∏ i,B i (p i) := by
  rw [Fintype.prod_sum_type];simp [addGuards,guard]
theorem guard_sign (v : ℕ) (p : Perm ι) : (addGuards v p).sign=p.sign := by
  simp [addGuards,Perm.sign_sumCongr]
theorem guard_inj (v : ℕ) : Function.Injective (addGuards (ι:=ι) v) := by
  intro p q e;ext i
  exact Sum.inl.inj (congrArg (fun (f : Perm (ι ⊕ Fin v)) => f (.inl i)) e)

theorem guard_contract (v : ℕ) (B : Matrix ι ι R) (p : Perm (ι ⊕ Fin v))
    (nz : ∀ i,guard B i (p i)≠0) : ∃ q : Perm ι,addGuards v q=p := by
  have fix (j : Fin v) : p (.inr j)=.inr j := by
    have z := nz (.inr j)
    cases e : p (.inr j) with
    | inl i => simp [e,guard] at z
    | inr k => simp [e,guard] at z;exact congrArg Sum.inr z.1.symm
  have inside (i : ι) : ∃ j : ι,p (.inl i)=.inl j := by
    have z := nz (.inl i)
    cases e : p (.inl i) with
    | inl k => exact ⟨_,rfl⟩
    | inr k => simp [e,guard] at z
  choose f hf using inside
  have inj : Function.Injective f := by
    intro i j eq
    exact Sum.inl.inj (p.injective ((hf i).trans ((congrArg Sum.inl eq).trans (hf j).symm)))
  let q := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj)
  refine ⟨q,?_⟩;ext x;cases x with
  | inl i => exact (hf i).symm
  | inr i => exact (fix i).symm

abbrev Base (s v : ℕ) := Fin s ⊕ Fin v
abbrev Edges (s v : ℕ) := List (Base s v × Base s v)

structure Orders (s : ℕ) where
  guards : ℕ
  h : ℕ
  even : Even h
  edges : Edges s guards
  d : ℕ
  rows : Paths.Vert (Base s guards) h edges.length ≃ Fin d
  cols : Paths.Vert (Base s guards) h edges.length ≃ Fin d

namespace Orders
variable {s : ℕ} (O : Orders s)
abbrev V := Paths.Vert (Base s O.guards) O.h O.edges.length
def mid (p : PermN s) := Paths.lift O.h (addGuards O.guards p) O.edges
def send (p : PermN s) : PermN O.d := O.rows.symm.trans ((O.mid p).trans O.cols)
def moved (B : Matrix (Fin s) (Fin s) R) : Matrix (Fin O.d) (Fin O.d) R :=
  (Paths.board O.h (guard B) O.edges).submatrix O.rows.symm O.cols.symm
def phase : ℤˣ := Perm.sign (O.rows.symm.trans O.cols)
theorem size : O.d=s+O.guards+O.edges.length*O.h := by
  have v := Fintype.card_congr O.rows
  rw [Paths.card] at v; simp [Base] at v;omega

theorem send_inj : Function.Injective O.send := by
  intro p q e
  apply guard_inj O.guards
  apply Paths.injective O.h O.edges
  ext i
  exact O.cols.injective (by simpa [send,mid] using congrArg (fun (f : PermN O.d) => f (O.rows i)) e)

theorem term_weight (B : Matrix (Fin s) (Fin s) R) (p : PermN s) :
    weight (O.moved B) (O.send p)=weight B p := by
  unfold weight moved
  change (∏ i, Paths.board O.h (guard B) O.edges (O.rows.symm i) (O.cols.symm (O.send p i)))=_
  simp only [send,Equiv.trans_apply,Equiv.symm_apply_apply]
  rw [O.rows.symm.prod_comp (fun i => Paths.board O.h (guard B) O.edges i (O.mid p i))]
  exact (Paths.weight ..).trans (guard_weight ..)

theorem term_sign (p : PermN s) : (O.send p).sign=O.phase*p.sign := by
  have e : O.send p=(O.rows.symm.trans O.cols)*(O.rows.permCongr (O.mid p)) := by
    ext i;simp [send,Perm.mul_apply,Equiv.permCongr_apply]
  rw [e,Perm.sign_mul,Perm.sign_permCongr];unfold mid phase
  rw [Paths.sign O.h O.even,guard_sign]

theorem contract (B : Matrix (Fin s) (Fin s) R) (p : PermN O.d)
    (nz : weight (O.moved B) p≠0) : ∃ q : PermN s,O.send q=p := by
  let v := O.rows.trans (p.trans O.cols.symm)
  have supp (x : O.V) : Paths.board O.h (guard B) O.edges x (v x)≠0 := by
    have z : O.moved B (O.rows x) (p (O.rows x))≠0 := fun eq =>
      nz (prod_eq_zero (mem_univ _) eq)
    simpa only [moved,Matrix.submatrix_apply,Equiv.symm_apply_apply,v,Equiv.trans_apply] using z
  obtain ⟨w,hw,_⟩ := Paths.contraction _ _ _ v supp
  have ww : (∏ i,guard B i (w i))≠0 := by
    rw [←Paths.weight O.h _ O.edges w,hw]
    intro eq;apply nz
    change (∏ i,Paths.board O.h (guard B) O.edges (O.rows.symm i) (O.cols.symm (p i)))=0
    rw [←O.rows.prod_comp];simpa [v] using eq
  obtain ⟨q,eq⟩ := guard_contract _ B w (fun i e => ww (prod_eq_zero (mem_univ _) e))
  refine ⟨q,?_⟩
  ext i
  have e : O.mid q=v := by unfold mid;rw [eq,hw]
  simp [send,e,v]


/-- A failed port test supplies separated witnesses. This condition mentions
only positions, comparisons and the base support; it contains no weighted sums. -/
def Defects (q : ℕ) (p : PermN O.d) : Prop :=
  ∃ z : Fin q → Triple O.d,(∀ i,Mixed p (z i)) ∧
    (∀ i j,i≠j → Gap (tripleRows (z i)) (tripleRows (z j))) ∧
    (∀ i j,i≠j → Gap (p ∘ tripleRows (z i)) (p ∘ tripleRows (z j)))

variable {a b : ℕ} {M : Fin a → Fin b → Option Bool}
structure Geometry (M : Fin a → Fin b → Option Bool) (q : ℕ) (S : Finset (PermN s))
    (B : Matrix (Fin s) (Fin s) R) where
  x : Fin O.d → Fin a
  y : Fin O.d → Fin b
  accept : ∀ p,(∀ i,B i (p i)≠0) → p∈S → Fits M (O.send p) x y
  reject : ∀ p,(∀ i,B i (p i)≠0) → p∉S → O.Defects q (O.send p)

theorem membership {q : ℕ} {S : Finset (PermN s)} {B : Matrix (Fin s) (Fin s) R}
    (G : O.Geometry M q S B) {C : Finset (PermN O.d)}
    (lo : grid M O.d ⊆ C) (hi : C ⊆ upper q O.d) (p : PermN s)
    (nz : ∀ i,B i (p i)≠0) : O.send p∈C ↔ p∈S := by
  constructor
  · intro hp;by_contra bad
    obtain ⟨z,m,x,y⟩ := G.reject p nz bad
    exact outside_upper _ z m x y (hi hp)
  · intro hp;exact lo (mem_filter.mpr ⟨mem_univ _,G.x,G.y,G.accept p nz hp⟩)

/-- Restricted sums on physical boards contract to base sums, including
rings with zero divisors and signed weights differing on identical supports. -/
theorem sum_of_membership {S : Finset (PermN s)} {B : Matrix (Fin s) (Fin s) R}
    (C : Finset (PermN O.d))
    (member : ∀ p,(∀ i,B i (p i)≠0) → (O.send p∈C ↔ p∈S))
    (D : Matrix (Fin s) (Fin s) R) (nzD : ∀ i j,D i j≠0 → B i j≠0)
    (g : PermN O.d → R) :
    (∑ v∈C,g v*weight (O.moved D) v)=∑ p∈S,g (O.send p)*weight D p := by
  let emb : PermN s ↪ PermN O.d := ⟨O.send,O.send_inj⟩
  have eq (v) (nz : weight (O.moved D) v≠0) : v∈C ↔ v∈S.map emb := by
    obtain ⟨p,rfl⟩ := O.contract D v nz
    rw [O.term_weight] at nz
    have supp (i) : B i (p i)≠0 := nzD i _ (fun e => nz (prod_eq_zero (mem_univ i) e))
    rw [member p supp]
    exact ⟨fun h => mem_map.mpr ⟨p,h,rfl⟩,fun h => by
      obtain ⟨j,hj,e⟩ := mem_map.mp h
      exact O.send_inj e ▸ hj⟩
  have regroup (U : Finset (PermN O.d)) :
      (∑ v∈U,g v*weight (O.moved D) v)=∑ v : PermN O.d,
        if v∈U then g v*weight (O.moved D) v else 0 := by rw [←sum_filter];simp
  calc
    _ = ∑ v∈S.map emb,g v*weight (O.moved D) v := by
      rw [regroup,regroup];apply sum_congr rfl;intro v _
      by_cases z : weight (O.moved D) v=0
      · simp [z]
      · simp only [eq v z]
    _ = _ := by rw [sum_map];simp [emb,O.term_weight]

theorem weighted_sum {q : ℕ} {S : Finset (PermN s)} {B : Matrix (Fin s) (Fin s) R}
    (G : O.Geometry M q S B) (C : Finset (PermN O.d))
    (lo : grid M O.d ⊆ C) (hi : C ⊆ upper q O.d)
    (D : Matrix (Fin s) (Fin s) R) (nzD : ∀ i j,D i j≠0 → B i j≠0)
    (g : PermN O.d → R) :
    (∑ v∈C,g v*weight (O.moved D) v)=∑ p∈S,g (O.send p)*weight D p :=
  O.sum_of_membership C (O.membership G lo hi) D nzD g

theorem sandwich {q : ℕ} {S : Finset (PermN s)} {B : Matrix (Fin s) (Fin s) R}
    (G : O.Geometry M q S B) (C : Finset (PermN O.d))
    (lo : grid M O.d ⊆ C) (hi : C ⊆ upper q O.d)
    (D : Matrix (Fin s) (Fin s) R) (nzD : ∀ i j,D i j≠0 → B i j≠0) :
    perC C (O.moved B)=perC S B ∧ detC C (O.moved D)=((O.phase : ℤ) : R)*detC S D := by
  constructor
  · simpa [perC] using O.weighted_sum G C lo hi B (fun _ _ => id) (fun _ => 1)
  · unfold detC
    change (∑ p∈C,((p.sign : ℤ) : R)*weight (O.moved D) p)=_
    rw [O.weighted_sum G C lo hi D nzD (fun p => ((p.sign : ℤ) : R)),mul_sum]
    apply sum_congr rfl;intro p _
    rw [O.term_sign];simp [PosetDet.term,weight,mul_assoc]

end Orders
end Layout
end
end CyclicGrid
