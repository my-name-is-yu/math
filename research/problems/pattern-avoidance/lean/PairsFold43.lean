import PairsCatalog43
namespace PermanentMod.Pairs43.Fold
open Equiv Finset Event40 Event40.Schedule Frame41 Cycle42
noncomputable section
open scoped Classical
variable {v m : ℕ} (s : Schedule v m)

def turns (a : ℕ) : Bool := decide (a%4=1 ∨ a%4=2)
def key (r : Bool) (a i : ℕ) : Lex (ℤ × ℤ) :=
  toLex (if r then (a:ℤ) else -(a:ℤ),if turns a then -(i:ℤ) else (i:ℤ))
def Ord (r : Bool) (a b : ℕ) (up dn : Prop) : Prop :=
  (if r then a<b else b<a) ∨ (a=b ∧ (if turns a then dn else up))
theorem key_lt (r : Bool) (a b i j : ℕ) :
    key r a i<key r b j ↔ Ord r a b (i < j) (j < i) := by
  unfold key Ord; rw [Prod.Lex.toLex_lt_toLex]; dsimp only
  by_cases eq : a=b
  · subst b; cases r <;> cases h : turns a <;> simp [h]
  · cases r <;> simp [eq]
def T : Template := (⟨4,0,1070933841291908355,1068419331515684100,0⟩ : Record).template
theorem inject : ∀ r, Function.Injective (T.key r) := by unfold Function.Injective; decide
theorem mono : monotonePorts T := by decide

abbrev N := Fintype.card (Geo.Slot s)
def ax (r : Bool) (p : Geo.Slot s) := Geo.raw s T r p / (16*(v+1))
def K (r : Bool) (p : Geo.Slot s) := key r (ax s r p) (Geo.rank s T r p).val
theorem K_inj (r : Bool) : Function.Injective (K s r) := by
  intro p q h
  have a := congrArg (fun z : Lex (ℤ × ℤ) => (ofLex z).1) h
  have b := congrArg (fun z : Lex (ℤ × ℤ) => (ofLex z).2) h
  dsimp [K,key] at a b
  have e : ax s r p=ax s r q := by cases r <;> simp_all
  rw [e] at b
  apply (Geo.rank s T r).injective; apply Fin.ext
  cases ht : turns (ax s r q) <;> simpa [ht] using b
def enumKey {α β : Type*} [Fintype α] [LinearOrder β] (f : α→β) (inj : Function.Injective f) :
    {e : α ≃ Fin (Fintype.card α) // ∀ i j, e i<e j ↔ f i<f j} := by
  classical
  let t := univ.image f
  let e : α → t := fun a => ⟨f a,mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩
  have bij : Function.Bijective e := by
    constructor
    · intro a b h; exact inj (congrArg Subtype.val h)
    · intro x; obtain ⟨i,_,eq⟩ := mem_image.mp x.property; exact ⟨i,Subtype.ext eq⟩
  let ord := t.orderIsoOfFin (by simpa [t] using (card_image_of_injective univ inj) : t.card=Fintype.card α)
  exact ⟨(Equiv.ofBijective e bij).trans ord.symm.toEquiv,fun i j => ord.symm.lt_iff_lt⟩
def rank (r : Bool) := (enumKey (K s r) (K_inj s r)).val
def pos (x : Fin v→Bool) (r : Bool) (p : Geo.Slot s) := rank s r (Geo.atSide s x r p)
def placed (x : Fin v→Bool) (r : Bool) := (if r then Geo.rot s x else (1:Perm (Geo.Slot s))).trans (rank s r)
def perm (x : Fin v→Bool) := (placed s x true).symm.trans (placed s x false)
theorem at_pos (x r p) : placed s x r p=pos s x r p := by cases r <;> rfl
theorem reads (x p) : perm s x (pos s x true p)=pos s x false p := by
  change placed s x false ((placed s x true).symm (placed s x true p))=_
  rw [Equiv.symm_apply_apply]; rfl
theorem axis_pos (x r p) : ax s r (Geo.atSide s x r p)=axis r (Geo.arc s x p) := by
  unfold ax; rw [Geo.raw_side,Nat.mul_comm (axis _ _),Nat.mul_add_div (by omega : 0<16*(v+1)),Nat.div_eq_of_lt (Geo.inner_bd ..),Nat.add_zero]
theorem pos_lt (x r p q) : pos s x r p<pos s x r q ↔
    Ord r (axis r (Geo.arc s x p)) (axis r (Geo.arc s x q))
      (Geo.pos s T x r p<Geo.pos s T x r q) (Geo.pos s T x r q<Geo.pos s T x r p) := by
  change (enumKey _ _).val _<(enumKey _ _).val _ ↔ _
  rw [(enumKey _ _).property]; unfold K; rw [key_lt,axis_pos,axis_pos]; rfl
def Can (a b : ℕ) (rise : Bool) : Prop :=
  rowAxis a≤rowAxis b ∧ (if rise then colAxis b≤colAxis a else colAxis a≤colAxis b) ∧
    (a=b → (rise=true ↔ a%2=1))
instance (a b u) : Decidable (Can a b u) := by unfold Can; infer_instance

private theorem sameTurn (a : ℕ) : turns (rowAxis a)=turns (colAxis a) ↔ a%2=1 := by
  have form : a=4*(a/4)+a%4 := by omega
  generalize a/4=t at form
  have bd := Nat.mod_lt a (by decide : 0<4)
  generalize a%4=z at form bd
  rcases (show z=0 ∨ z=1 ∨ z=2 ∨ z=3 by omega) with rfl|rfl|rfl|rfl <;> subst a <;> simp [turns,rowAxis,colAxis,Nat.add_mod,Nat.mul_mod]

theorem can (x : Fin v→Bool) (ok : s.independent x) (p q : Geo.Slot s)
    (lt : pos s x true p<pos s x true q) :
    Can (Geo.arc s x p) (Geo.arc s x q) (decide (pos s x false p<pos s x false q)) := by
  have ne : p≠q := fun eq => lt.ne (congrArg _ eq)
  have cne : pos s x false p≠pos s x false q := (placed s x false).injective.ne ne
  have row := (pos_lt s ..).mp lt
  simp only [Ord,axis,Bool.true_eq, ↓reduceIte] at row
  refine ⟨by rcases row with h|⟨h,_⟩ <;> omega,?_,?_⟩
  · by_cases h : pos s x false p<pos s x false q
    · have c := (pos_lt s ..).mp h; simp [h,Ord,axis] at *; omega
    · have c := (pos_lt s ..).mp (lt_of_le_of_ne (le_of_not_gt h) cne.symm)
      simp [h,Ord,axis] at *; omega
  · intro eq
    have ord := Geo.same_order s T inject mono x ok ne eq
    have c := pos_lt s x false p q
    rw [eq] at row c
    simp [Ord,axis] at row c
    simp only [decide_eq_true_eq]
    rw [eq,←sameTurn (Geo.arc s x q),c]
    rcases ord with f|f
    · have r := f true; have z := f false
      by_cases h : turns (rowAxis (Geo.arc s x q))=true <;> by_cases hh : turns (colAxis (Geo.arc s x q))=true <;>
        simp [h,hh,not_lt_of_gt r,not_lt_of_gt z,r,z] at row ⊢
    · have r := f true; have z := f false
      by_cases h : turns (rowAxis (Geo.arc s x q))=true <;> by_cases hh : turns (colAxis (Geo.arc s x q))=true <;>
        simp [h,hh,not_lt_of_gt r,not_lt_of_gt z,r,z] at row ⊢

-- Three compatible four-point traces cannot start with the minimum in these orders.
def p1243 : Perm (Fin 4) := Cert.mkPerm (![0,1,3,2]) (![0,1,3,2]) (by decide) (by decide)
def p1324 : Perm (Fin 4) := Cert.mkPerm (![0,2,1,3]) (![0,2,1,3]) (by decide) (by decide)
def forbidden (τ : Perm (Fin 4)) := τ=p1243 ∨ τ=p1324 ∨ τ=Catalog.p1432
private def check (a b c d : Fin 4) (x y z : Bool) :=
  Can a b true ∧ Can a c true ∧ Can a d true ∧ Can b c x ∧ Can b d y ∧ Can c d z
private theorem no_local : ∀ a b c d : Fin 4,
    ¬check a b c d true true false ∧ ¬check a b c d false true true ∧ ¬check a b c d false false false := by
  unfold check; decide

private theorem near {a b} (h : Can a b true) : a≤b+1 ∧ b≤a+1 := by
  simp [Can,rowAxis,colAxis] at h; omega

private theorem shift {a b g} {u : Bool} (ea : 2*g≤a) (eb : 2*g≤b) (h : Can a b u) :
    Can (a-2*g) (b-2*g) u := by
  cases u <;> simp [Can,rowAxis,colAxis] at * <;> omega

theorem free (x : Fin v→Bool) (ok : s.independent x) (τ : Perm (Fin 4))
    (f : forbidden τ) : Avoid τ (perm s x) := by
  rintro ⟨u,mu,ord⟩
  let z (i : Fin 4) := (placed s x true).symm (u i)
  let a (i : Fin 4) := Geo.arc s x (z i)
  have rwpos (i) : pos s x true (z i)=u i := (placed s x true).apply_symm_apply _
  have clpos (i) : perm s x (u i)=pos s x false (z i) := by rw [←rwpos i,reads]
  have pairs (i j : Fin 4) (h : i<j) : Can (a i) (a j) (decide (τ i<τ j)) := by
    have c := can s x ok (z i) (z j) (by rw [rwpos,rwpos];exact mu h)
    have eq := ord i j; rw [clpos,clpos] at eq
    simpa only [eq] using c
  have one (i : Fin 4) (hi : 0 < i) : τ 0<τ i := by
    rcases f with h|h|h <;> subst τ <;> fin_cases i <;> first | exact False.elim ((lt_irrefl _) hi) | decide
  let g := (a 0-1)/2
  have bound (i) : 2*g≤a i ∧ a i-2*g<4 := by
    by_cases e : i=0
    · subst i; dsimp [g]; omega
    · have h : 0 < i := Fin.pos_iff_ne_zero.mpr e
      have c := pairs 0 i h
      simp only [decide_eq_true (one i h)] at c
      have b := near c; dsimp [g]; omega
  let b (i) : Fin 4 := ⟨a i-2*g,(bound i).2⟩
  have small (i j) (h : i<j) : Can (b i) (b j) (decide (τ i<τ j)) :=
    shift (bound i).1 (bound j).1 (pairs i j h)
  have six := And.intro (small 0 1 (by decide)) (And.intro (small 0 2 (by decide))
    (And.intro (small 0 3 (by decide)) (And.intro (small 1 2 (by decide))
      (And.intro (small 1 3 (by decide)) (small 2 3 (by decide))))))
  have no := no_local (b 0) (b 1) (b 2) (b 3)
  rcases f with h|h|h <;> subst τ
  · exact no.1 six
  · exact no.2.1 six
  · exact no.2.2 six
end
#print axioms free
end PermanentMod.Pairs43.Fold
