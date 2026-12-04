import Core.GridHostImmersion
import Core.GridHostTrace
namespace CyclicGrid.HostGraph
open Function Relation Equiv Finset HostMarks
noncomputable section
open Classical
variable {V : Type*} [Fintype V]

def Adj (S : V → V → Option Bool) (u v : V) := (S u v).isSome=true
def Up (S : V → V → Option Bool) (x y : V × Bool) := S x.1 y.1=some (x.2 ^^ y.2)
def Connected (S : V → V → Option Bool) := ∀ x y,Reach (Adj S) x y

private theorem across {S : V → V → Option Bool} (sym : ∀ u v,S u v=S v u) :
    Symmetric (Up S) := by
  intro x y h;unfold Up at h ⊢;rwa [sym,Bool.xor_comm]

def flip (d : Bool) (x : V × Bool) : V × Bool := (x.1,x.2 ^^ d)
private theorem flip_eq (d : Bool) (x : V × Bool) : flip d (flip d x)=x := by
  rcases x with ⟨u,s⟩;cases s <;> cases d <;> rfl
private theorem flip_up (S : V → V → Option Bool) (d : Bool) : Preserves (Up S) (flip d) := by
  rintro ⟨u,s⟩ ⟨v,t⟩ h;cases s <;> cases t <;> cases d <;> exact h

theorem lift_walk {S : V → V → Option Bool} {u v : V} (s : Bool) (path : Reach (Adj S) u v) :
    ∃ t,Reach (Up S) (u,s) (v,t) := by
  induction path with
  | refl => exact ⟨s,.refl⟩
  | @tail y z _ h ih =>
    obtain ⟨w,p⟩:=ih
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp h
    refine ⟨w ^^ v,p.tail ?_⟩
    change S y z=some (w ^^ (w ^^ v));simpa using hv

theorem signed_onto_at {S : V → V → Option Bool} (sym : ∀ u v,S u v=S v u)
    (F : V × Bool → V × Bool) (edge : Preserves (Up S) F)
    (inj : Local (Up S) F) (x y : V × Bool) (move : Reach (Adj S) x.1 (F x).1) (e : Up S (F x) y) :
    ∃ z,Up S x z ∧ F z=y := by
  obtain ⟨t,path⟩ := lift_walk x.2 move
  let d := (F x).2 ^^ t
  let G := flip d ∘ F
  have mv : Reach (Up S) x (G x) := by
    simpa [G,flip,d] using path
  have ge : Preserves (Up S) G := fun h => flip_up _ _ (edge h)
  have gi : Local (Up S) G := by
    intro i j z a b eq;apply inj a b
    simpa only [G,comp_apply,flip_eq] using congrArg (flip d) eq
  obtain ⟨z,w,h⟩:=local_onto _ (across sym) ge gi x mv (flip d y) (flip_up _ _ e)
  exact ⟨z,w,by simpa only [G,comp_apply,flip_eq] using congrArg (flip d) h⟩

def count (F : V × Bool → V × Bool) (r : V) := Fintype.card {x // (F x).1=r}

theorem count_on_component {S : V → V → Option Bool} (sym : ∀ u v,S u v=S v u)
    (F : V × Bool → V × Bool) (edge : Preserves (Up S) F) (inj : Local (Up S) F)
    (moves : ∀ x,Reach (Adj S) x.1 (F x).1) {u v : V} (walk : Reach (Adj S) u v) : count F u=count F v := by
  have le {r c} (h : Adj S r c) : count F r≤count F c := by
    obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp h
    let dest (x : {z // (F z).1=r}) := (c,(F x.val).2 ^^ d)
    have hit (x : {z // (F z).1=r}) : ∃ z,Up S x.val z ∧ F z=dest x := by
      apply signed_onto_at sym F edge inj _ _ (moves _)
      change S (F x.val).1 c=some ( (F x.val).2 ^^ ((F x.val).2 ^^ d));simpa [x.property] using hd
    choose next good maps using hit
    let g (x : {z // (F z).1=r}) : {z // (F z).1=c} := ⟨next x,by rw [maps]⟩
    apply Fintype.card_le_of_injective g
    intro x y eq
    have n : next x=next y := congrArg Subtype.val eq
    have m := (maps x).symm.trans ((congrArg F n).trans (maps y))
    have bits := congrArg Prod.snd m
    change ((F x.val).2 ^^ d)=((F y.val).2 ^^ d) at bits
    have same : F x.val=F y.val := Prod.ext (x.property.trans y.property.symm) (by simpa using bits)
    exact Subtype.ext (inj (across sym (good x)) (n ▸ across sym (good y)) same)
  induction walk with
  | refl => rfl
  | tail _ h ih =>
    exact ih.trans (le_antisymm (le h) (le (by unfold Adj at h ⊢;rwa [sym])))

theorem equal_count {S : V → V → Option Bool} (sym : ∀ u v,S u v=S v u)
    (conn : Connected S) (F : V × Bool → V × Bool) (edge : Preserves (Up S) F)
    (inj : Local (Up S) F) (u v : V) : count F u=count F v :=
  count_on_component sym F edge inj (fun x=>conn _ _) (conn u v)

/-- Each base component has twice as many lifted points as base vertices.
Summing the constant fiber count on this component fixes its value. -/
theorem count_two_of_moves {S : V → V → Option Bool} (sym : ∀ u v,S u v=S v u)
    (F : V × Bool → V × Bool) (edge : Preserves (Up S) F) (inj : Local (Up S) F)
    (moves : ∀ x,Reach (Adj S) x.1 (F x).1) (u : V) : count F u=2 := by
  let C := {v : V // Reach (Adj S) u v}
  have eq (v : C) : count F u=count F v.val := count_on_component sym F edge inj moves v.property
  have rev {x y : V} (p : Reach (Adj S) x y) : Reach (Adj S) y x := by
    induction p with
    | refl => exact .refl
    | tail _ h ih =>
      exact (Relation.ReflTransGen.single (by unfold Adj at h ⊢;rwa [sym])).trans ih
  let e : (Σ v : C,{x : V × Bool // (F x).1=v.val}) ≃ C × Bool := {
    toFun := fun ⟨v,x⟩ => (⟨x.val.1,(show Reach (Adj S) u (F x.val).1 from x.property.symm ▸ v.property).trans (rev (moves x.val))⟩,x.val.2)
    invFun := fun ⟨v,s⟩ => ⟨⟨(F (v.val,s)).1,v.property.trans (moves (v.val,s))⟩,⟨(v.val,s),rfl⟩⟩
    left_inv := by rintro ⟨⟨v,hv⟩,⟨⟨z,s⟩,hx⟩⟩;change (F (z,s)).1=v at hx;subst v;rfl
    right_inv := by rintro ⟨⟨v,hv⟩,s⟩;rfl }
  have cc:=Fintype.card_congr e
  simp only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_bool] at cc
  change (∑ v : C,count F v.val)=_ at cc
  simp_rw [←eq] at cc
  simp only [sum_const,card_univ,nsmul_eq_mul] at cc
  letI : Nonempty C := ⟨⟨u,.refl⟩⟩
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos cc

end
end CyclicGrid.HostGraph
