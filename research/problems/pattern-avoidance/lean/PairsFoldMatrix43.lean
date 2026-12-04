import PairsFold43
namespace PermanentMod.Pairs43.Fold
open Equiv Finset Event40 Event40.Schedule Frame41 Cycle42
noncomputable section
open scoped Classical
variable {v m : ℕ} (s : Schedule v m)

def localKey (r : Bool) (p : Fin 12) :=
  let z := localCoordinate T r p
  key r (z/16) (z%16)

private theorem transport (x : Fin v→Bool) (r : Bool) (p q : Geo.Slot s) (z w j : ℕ) (a : Fin v)
    (ep : Geo.raw s T r (Geo.atSide s x r p)=(8*j+z/16)*(16*(v+1))+16*a.val+z%16)
    (eq : Geo.raw s T r (Geo.atSide s x r q)=(8*j+w/16)*(16*(v+1))+16*a.val+w%16)
    (lt : key r (z/16) (z%16)<key r (w/16) (w%16)) : pos s x r p<pos s x r q := by
  let code (b : ℕ) := (8*j+b/16)*(16*(v+1))+16*a.val+b%16
  have divi (b : ℕ) : code b/(16*(v+1))=8*j+b/16 := by
    have sm : 16*a.val+b%16 < 16*(v+1) := by have := a.isLt; omega
    unfold code; rw [Nat.add_assoc,Nat.mul_comm (8*j+b/16),Nat.mul_add_div (by omega),Nat.div_eq_of_lt sm,Nat.add_zero]
  change _=code z at ep; change _=code w at eq
  have ap : ax s r (Geo.atSide s x r p)=8*j+z/16 := by unfold ax; rw [ep,divi]
  have aq : ax s r (Geo.atSide s x r q)=8*j+w/16 := by unfold ax; rw [eq,divi]
  change (enumKey _ _).val _<(enumKey _ _).val _; rw [(enumKey _ _).property]; unfold K
  rw [key_lt,ap,aq]; rw [key_lt] at lt; unfold Ord at *
  have turn : turns (8*j+z/16)=turns (z/16) := by simp [turns,Nat.add_mod,Nat.mul_mod]
  rcases lt with away|⟨tie,within⟩
  · left; cases r <;> simp_all
  · right; refine ⟨by omega,?_⟩; rw [turn]
    cases h : turns (z/16) <;> simp [h] at within ⊢
    · apply Geo.rank_before; rw [ep,eq]; unfold code; rw [tie]; omega
    · apply Geo.rank_before; rw [ep,eq]; unfold code; rw [tie]; omega

theorem forced (τ : Perm (Fin 4)) (w : Fin 4→Fin 12)
    (up : StrictMono (localKey true ∘ w)) (rel : ∀ i j, τ i<τ j ↔ localKey false (w i)<localKey false (w j))
    (x : Fin v→Bool) {j a b} (ev : s.edge j=some (a,b)) (ha : x a=true) (hb : x b=true) :
    Occ τ (perm s x) := by
  obtain ⟨f,keys⟩ := Geo.realizes s T x ev ha hb
  have comp (r p q) (lt : localKey r p<localKey r q) : pos s x r (f p)<pos s x r (f q) :=
    transport s x r _ _ _ _ _ a (keys r p) (keys r q) lt
  refine ⟨fun i=>pos s x true (f (w i)), fun i j h=>comp _ _ _ (up h), fun i j=>?_⟩
  rw [reads,reads]; constructor
  · intro lt; exact comp _ _ _ ((rel i j).mp lt)
  · intro lt; rcases lt_trichotomy (τ i) (τ j) with h|h|h
    · exact h
    · exact (lt.ne (congrArg _ (congrArg (f ∘ w) (τ.injective h)))).elim
    · exact ((not_lt_of_gt lt) (comp _ _ _ ((rel j i).mp h))).elim

theorem matching_iff (p : Perm (Fin (Fintype.card (Geo.Slot s)))) :
    Pad.union (perm s zeroBit) (perm s (fun _=>true)) p ↔ ∃ x,perm s x=p := by
  let R := rank s true
  let C := rank s false
  let D := (C.trans p.symm).trans R.symm
  have atp (x i) : perm s x i=C ((Geo.rot s x).symm (R.symm i)) := rfl
  have all (i : Geo.Slot s) : Geo.rot s (fun _=>true) i=i := by rcases i with ⟨w,h⟩|g <;> rfl
  constructor
  · intro hp
    have h (i : Geo.Slot s) : D i=i ∨ D i=Geo.rot s zeroBit i := by
      let j := p.symm (C i)
      have back : p j=C i := p.apply_symm_apply _
      change R.symm j=i ∨ R.symm j=_
      rcases hp j with e|e <;> rw [atp,back] at e
      · right; exact (Geo.rot s zeroBit).symm_apply_eq.mp (C.injective e).symm
      · left; have ee := C.injective e
        exact ((Geo.rot s (fun _=>true)).symm_apply_eq.mp ee.symm).trans (all i)
    obtain ⟨x,eq⟩ := Geo.decode s D h
    refine ⟨x,Equiv.ext fun j => ?_⟩
    have hh := Equiv.congr_fun eq (C.symm (p j))
    change Geo.rot s x (C.symm (p j))=R.symm (p.symm (C (C.symm (p j)))) at hh
    simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply] at hh
    rw [atp,←hh,Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  · rintro ⟨x,rfl⟩ j
    let i := (Geo.rot s x).symm (R.symm j)
    have eq : R.symm j=Geo.rot s x i := ((Geo.rot s x).apply_symm_apply _).symm
    have step : Geo.rot s x i=Geo.rot s zeroBit i ∨ Geo.rot s x i=i := by
      rcases i with ⟨w,h⟩|pin
      · cases b : x w <;> simp [Geo.rot,b,zeroBit]
      · exact Or.inr rfl
    change C i=C ((Geo.rot s zeroBit).symm (R.symm j)) ∨ C i=C ((Geo.rot s (fun _=>true)).symm (R.symm j))
    rw [eq]; rcases step with b|b
    · left; rw [b,Equiv.symm_apply_apply]
    · right; apply congrArg C; apply ((Geo.rot s (fun _=>true)).eq_symm_apply).mpr; rw [b,all]

theorem sandwich (τ : Perm (Fin 4)) (active : τ=p1243 ∨ τ=p1324) (targetSign : ℤˣ) :
    let n := N s+2
    ∃ A : Matrix (Fin n) (Fin n) ℤ, SparseBinary A ∧
      ∀ C : Perm (Fin n) → Prop, (∀ p, (∀ η, forbidden η → Avoid η p) → C p) →
        (∀ p, C p → Avoid τ p) → perAvoid C A=(s.count:ℤ) ∧ detAvoid C A=(targetSign:ℤ)*s.count := by
  let p : (Fin v→Bool) → Perm (Fin (N s)) := perm s
  have inj : Function.Injective p := by
    intro x y eq; apply Geo.rot_inj s
    apply Equiv.ext; intro i
    have h := Equiv.congr_fun eq (rank s true ((Geo.rot s x) i))
    change rank s false ((Geo.rot s x).symm ((rank s true).symm _)) =
      rank s false ((Geo.rot s y).symm ((rank s true).symm _)) at h
    simp only [Equiv.symm_apply_apply] at h
    exact ((Geo.rot s y).eq_symm_apply.mp ((rank s false).injective h)).symm
  have sign (x) : (p x).sign=(p zeroBit).sign := by
    let R := rank s true
    let C := rank s false
    have eq (x) : p x=(R.permCongr (Geo.rot s x).symm).trans (R.symm.trans C) := by
      ext i; simp [p,perm,placed,R,C,Equiv.permCongr_apply]
    rw [eq,eq,Perm.sign_trans,Perm.sign_permCongr,Perm.sign_trans,Perm.sign_permCongr]
    simp [Geo.rot_sign]

  let sg := (p zeroBit).sign
  obtain ⟨tail,hsg⟩ := guard_choose (n:=N s) false (targetSign*sg)
  let F := guardFrame false tail
  let B := binaryUnion (p zeroBit) (p (fun _=>true))
  refine ⟨F.board B,F.sparse B (union_sparse ..),?_⟩
  intro C lower upper
  have accept (x) : C (F.fill (p x)) ↔ s.independent x := by
    constructor
    · intro ok j a b ev both
      apply upper _ ok; apply inside F
      rcases active with rfl|rfl
      · exact forced s p1243 (![9,3,4,6]) (by unfold StrictMono; decide) (by decide) x ev both.1 both.2
      · exact forced s p1324 (![3,4,6,8]) (by unfold StrictMono; decide) (by decide) x ev both.1 both.2
    · intro ok; apply lower; intro η h hit
      apply free s x ok η h
      apply (guard_safe η (by decide) (p x) tail false ?_).mp hit
      rcases h with h|h|h <;> subst η <;> decide
  have cnt := Lanes.count_signed s (fun q=> C (F.fill q)) p inj (matching_iff s) accept sign
  obtain ⟨a,b⟩ := F.transfer B (fun q=>C (F.fill q)) C (fun _=>Iff.rfl)
  refine ⟨a.trans cnt.1,?_⟩
  change (F.fill (1:Perm (Fin (N s)))).sign=targetSign*sg at hsg
  rw [b,hsg,cnt.2]
  change ((targetSign*sg : ℤˣ):ℤ)*((sg:ℤ)*s.count)=_
  rcases Int.units_eq_one_or sg with e|e <;> simp [e]
end
#print axioms forced
#print axioms sandwich
end PermanentMod.Pairs43.Fold
