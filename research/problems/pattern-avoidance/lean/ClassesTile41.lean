import ClassesSpWindow41
namespace PermanentMod.Frame41.Tile
open Equiv Event40 Event40.Schedule Frame41.Lanes
noncomputable section
open scoped Classical
variable {v m k : ℕ} (s : Schedule v m)

abbrev L := Fin 3
def adjust : Perm L := Equiv.swap 0 1
def state (r : Bool) : Cell s 1 ≃ Fin (s.size*3) :=
  (Equiv.prodCongr (s.numbering r) (if r then (1:Perm L) else adjust)).trans finProdFinEquiv

def perm (x : Fin v→Bool) : Perm (Fin (s.size*3)) := ((state s true).symm.trans (turn s x)).trans (state s false)
def fiber (x : Fin v→Bool) (z : s.Slot) : Perm L := (rotor (k:=1) s x z).trans adjust
private theorem fib_cases (x z) : fiber s x z=adjust ∨ fiber s x z=(finRotate 3).trans adjust := by
  rcases z with ⟨w,i⟩|g <;> simp only [fiber,rotor] <;> (try split) <;> simp

def block {n : ℕ} (i : Fin (n*3)) := (finProdFinEquiv.symm i : Fin n × L).1
def lane {n : ℕ} (i : Fin (n*3)) := (finProdFinEquiv.symm i : Fin n × L).2
def pack {n : ℕ} (i : Fin n) (b : L) : Fin (n*3) := finProdFinEquiv (i,b)
private theorem lo {n} (i : Fin (n*3)) : i.val=(lane i).val+3*(block i).val := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv : Fin n × L ≃ _).surjective i
  simp only [lane,block,Equiv.symm_apply_apply]; rfl

theorem evaluate (x) (z : s.Slot) (l : L) : perm s x (pack (s.numbering true z) l)=
    pack (s.numbering false (s.flip x z)) (fiber s x z l) := by
  have eq : pack (s.numbering true z) l=state s true (z,l) := rfl
  simp only [eq,perm,Equiv.trans_apply,Equiv.symm_apply_apply,turn_at]; rfl

private theorem base (x) (i : Fin (s.size*3)) :
    block (perm s x i)=s.body x (block i) ∧
    lane (perm s x i)=fiber s x ((s.numbering true).symm (block i)) (lane i) := by
  obtain ⟨⟨a,l⟩,rfl⟩ := (state s true).surjective i
  change block (perm s x (pack (s.numbering true a) l))=_ ∧ lane (perm s x (pack (s.numbering true a) l))=_
  rw [evaluate]
  simp [block,lane,pack,state,body,baseline]

private theorem unit_gap (x z) (i j : L) (ij : i<j) (inv : fiber s x z j<fiber s x z i) :
    j.val=i.val+1 ∧ (fiber s x z i).val=(fiber s x z j).val+1 := by
  rcases fib_cases s x z with h|h <;> rw [h] at inv ⊢ <;> revert ij inv <;> fin_cases i <;> fin_cases j <;> decide

private theorem adjacent {n h} {p : Perm (Fin n)} {τ : Perm (Fin h)} {u : Fin h→Fin n}
    (mu : StrictMono u) (ord : ∀ i j,τ i<τ j ↔ p (u i)<p (u j))
    (i j : Fin h) (ij : i<j) (rev : τ j<τ i)
    (r : (u j).val=(u i).val+1) (c : (p (u i)).val=(p (u j)).val+1) :
    j.val=i.val+1 ∧ (τ i).val=(τ j).val+1 := by
  have close {a b} {f : Fin h→Fin n} (mf : StrictMono f) (ab : a<b) (z : (f b).val=(f a).val+1) : b.val=a.val+1 := by
    by_contra! ne
    have al : a.val<b.val := ab
    let mid : Fin h := ⟨a.val+1,by have := b.isLt; omega⟩
    have hi := mf (show a<mid from Nat.lt_succ_self _)
    have hj := mf (show mid<b from (by change a.val+1<b.val; omega))
    change (f a).val < (f mid).val at hi; change (f mid).val < (f b).val at hj; omega
  let f (a : Fin h) := p (u (τ.symm a))
  have mf : StrictMono f := fun a b ab => (ord _ _).mp (by simpa using ab)
  refine ⟨close mu ij r,close mf rev ?_⟩
  simpa [f] using c

/-- Both inversions of this decreasing triple survive contraction of adjacent transpositions. -/
def Stable (τ : Perm (Fin k)) := ∃ a b c : Fin k,a<b ∧ b<c ∧ τ c<τ b ∧ τ b<τ a ∧
  (b.val≠a.val+1 ∨ (τ a).val≠(τ b).val+1) ∧ (c.val≠b.val+1 ∨ (τ b).val≠(τ c).val+1)

theorem stable_good {τ : Perm (Fin k)} (stable : Stable τ) (x) (ok : s.independent x) :
    Avoid τ (perm s x) := by
  rintro ⟨u,mu,ord⟩
  obtain ⟨a,b,c,ab,bc,cb,ba,hard1,hard2⟩ := stable
  have step {i j} (ij : i<j) (rev : τ j<τ i) (no : j.val≠i.val+1 ∨ (τ i).val≠(τ j).val+1) :
      block (u i)<block (u j) ∧ s.body x (block (u j))<s.body x (block (u i)) := by
    let p := perm s x
    have r : (u i).val<(u j).val := mu ij
    have c : (p (u j)).val<(p (u i)).val := (ord _ _).mp rev
    have z := lo (u i); have w := lo (u j); have f := lo (p (u i)); have g := lo (p (u j))
    have hi := (lane (u i)).isLt; have hj := (lane (u j)).isLt
    have fi := (lane (p (u i))).isLt; have fj := (lane (p (u j))).isLt
    have rb : (block (u i)).val≤(block (u j)).val := by omega
    have cc : (block (p (u j))).val≤(block (p (u i))).val := by omega
    have ei := base s x (u i); have ej := base s x (u j)
    change block (p _)=_ ∧ lane (p _)=_ at ei ej
    by_cases same : block (u i)=block (u j)
    · rw [same] at ei z
      have samec := ei.1.trans ej.1.symm
      rw [samec] at f
      have lj : lane (u i)<lane (u j) := by change (lane _).val<(lane _).val; omega
      have lk : lane (p (u j))<lane (p (u i)) := by change (lane _).val<(lane _).val; omega
      rw [ei.2,ej.2] at lk
      have gap := unit_gap s x _ _ _ lj lk
      rw [←ei.2,←ej.2] at gap
      have g1 := gap.1; have g2 := gap.2
      have zz := adjacent mu ord i j ij rev (by omega) (by change (p (u i)).val=(p (u j)).val+1; omega)
      exact False.elim (no.elim (fun n => n zz.1) (fun n => n zz.2))
    · have cs : block (p (u j))≠block (p (u i)) := by rw [ei.1,ej.1]; exact (s.body x).injective.ne (Ne.symm same)
      exact ⟨lt_of_le_of_ne (show block (u i) ≤ block (u j) from rb) same,(by rw [←ej.1,←ei.1]; exact lt_of_le_of_ne (show block (p (u j))≤block (p (u i)) from cc) cs)⟩
  obtain ⟨h1,h2⟩ := step ab ba hard1
  obtain ⟨h3,h4⟩ := step bc cb hard2
  have clear := (s.free_iff x).mpr ok
  apply clear; refine ⟨Pad.left (block (u a)),Pad.left (block (u b)),Pad.left (block (u c)),h1,h3,?_,?_⟩
  all_goals change (padPerm _ _ (Pad.left _))<(padPerm _ _ (Pad.left _))
  all_goals simp only [padPerm,Pad.left,Equiv.permCongr_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl]
  all_goals first | exact h2 | exact h4

def expandKey (r : Bool) (sw : Window.Pt→Bool) (p : Window.Pt × Fin 2) :=
  2*Window.key r p.1+(if r || !sw p.1 then p.2 else p.2.rev).val
def Fits (τ : Perm (Fin k)) := ∃ sw : Window.Pt→Bool, ∃ u : Fin k→Window.Pt × Fin 2,
  StrictMono (expandKey true sw ∘ u) ∧ ∀ i j,τ i<τ j ↔ expandKey false sw (u i)<expandKey false sw (u j)


private theorem pair_exists (x z) (sw : Bool) : ∃ p : Fin 2 → L, StrictMono p ∧
    ∀ i j,(if !sw then i else i.rev)<(if !sw then j else j.rev) ↔ fiber s x z (p i)<fiber s x z (p j) := by
  rcases fib_cases s x z with a|a <;> rw [a] <;> cases sw
  · refine ⟨![0,2],?_,?_⟩ <;> decide
  · refine ⟨![0,1],?_,?_⟩ <;> decide
  · refine ⟨![0,1],?_,?_⟩ <;> decide
  · refine ⟨![1,2],?_,?_⟩ <;> decide

private theorem key_inj (r : Bool) : Function.Injective (Window.key r) := by
  have all : ∀ (r : Bool) (p q : Window.Pt), Window.key r p=Window.key r q → p=q := by decide
  exact all r

private theorem lex {n} (a b : Fin n) (u w : L) : pack a u<pack b w ↔ a<b ∨ (a=b ∧ u<w) := by
  have hu := u.isLt; have hw := w.isLt
  change u.val+3*a.val<w.val+3*b.val ↔ a.val<b.val ∨ (a=b ∧ u.val<w.val)
  rw [Fin.ext_iff]; omega

theorem bad {τ : Perm (Fin k)} (fit : Fits τ) (bf : Buffered s) {x j a b}
    (ev : s.edge j=some (a,b)) (ha : x a=true) (hb : x b=true) : Occ τ (perm s x) := by
  obtain ⟨sw,u,mu,ord⟩ := fit
  let pt := Window.point s j a b ev
  let raw (r : Bool) (p : Window.Pt) := s.shift r x (pt p)
  let bpos (r : Bool) (p : Window.Pt) := s.numbering r (raw r p)
  have cmp (r p q) : bpos r p<bpos r q ↔ Window.key r p<Window.key r q := by
    change s.numbering r _<s.numbering r _ ↔ _
    rw [s.numbering_lt,s.coord_shift,s.coord_shift]; exact Window.compare_key s j a b ev bf x ha hb r p q
  choose get increasing cmpf using fun p => pair_exists s x (raw true p) (sw p)
  let sample (r : Bool) (a : Window.Pt × Fin 2) : Fin (s.size*3) :=
    pack (bpos r a.1) (if r then get a.1 a.2 else fiber s x (raw true a.1) (get a.1 a.2))
  have read (a : Window.Pt × Fin 2) : perm s x (sample true a)=sample false a := by
    change perm s x (pack (s.numbering true (raw true a.1)) (get a.1 a.2))=_
    rw [evaluate]; congr 2
    change s.flip x (s.shift true x (pt a.1))=s.shift false x (pt a.1)
    simp only [Schedule.flip,Equiv.trans_apply]; exact congrArg _ (s.move_twice true x _)
  have compatible (r : Bool) (a b : Window.Pt × Fin 2) :
      sample r a<sample r b ↔ expandKey r sw a<expandKey r sw b := by
    have key := cmp r a.1 b.1
    have rev := cmp r b.1 a.1
    let digit (p : Window.Pt × Fin 2) := if r || !sw p.1 then p.2 else p.2.rev
    have smalla := (digit a).isLt; have smallb := (digit b).isLt
    change _ ↔ 2*Window.key r a.1+(digit a).val<2*Window.key r b.1+(digit b).val
    unfold sample; rw [lex]
    rcases lt_trichotomy (Window.key r a.1) (Window.key r b.1) with lt|eq|gt
    · exact iff_of_true (Or.inl (key.mpr lt)) (by omega)
    · have same := key_inj r eq
      rcases a with ⟨a,i⟩; rcases b with ⟨b,l⟩; change a=b at same; subst b
      simp only [lt_self_iff_false,or_false,false_or,true_and]
      rw [Nat.add_lt_add_iff_left]; cases r
      · exact (cmpf a i l).symm
      · exact (increasing a).lt_iff_lt
    · have z := rev.mpr gt
      exact iff_of_false (fun h => h.elim (not_lt_of_gt z) (fun h => z.ne h.1.symm)) (by omega)
  refine ⟨fun i => sample true (u i),fun i l il => (compatible ..).mpr (mu il),?_⟩
  intro i l; rw [read,read]; exact (ord i l).trans (compatible ..).symm

theorem reduction {τ : Perm (Fin k)} (st : Stable τ) (fit : Fits τ) (bf : Buffered s) :
    ∃ (A : Matrix (Fin (s.size*3)) (Fin (s.size*3)) ℤ) (sg : ℤˣ), SparseBinary A ∧
      perAvoid (Avoid τ) A=(s.count:ℤ) ∧ detAvoid (Avoid τ) A=(sg:ℤ)*s.count := by
  let d := state s true
  let c := state s false
  have ev (x) : perm s x=(d.permCongr (Lanes.turn s x)).trans (d.symm.trans c) := by ext i; simp [perm,d,c,Equiv.permCongr_apply]
  have common (x) : (perm s x).sign=(perm s zeroBit).sign := by rw [ev,ev,Perm.sign_trans,Perm.sign_trans,Perm.sign_permCongr,Perm.sign_permCongr,sign_turn,sign_turn]
  have inj : Function.Injective (perm s) := by
    intro x y e; apply injective s (k:=1); apply Equiv.ext; intro i
    have z := Equiv.congr_fun e (d i)
    exact c.injective (by simpa [perm,d,c] using z)
  have dec (r : Perm (Fin (s.size*3))) : Pad.union (perm s zeroBit) (perm s (fun _ => true)) r ↔ ∃ x, perm s x=r := by
    constructor
    · intro ok
      let z := (d.trans r).trans c.symm
      have h (i) : z i = i ∨ z i = turn s (fun _ => true) i := by
        rcases ok (d i) with a|a
        · left; simp [z,a,perm,d,c]; rcases i with ⟨(⟨w,i⟩|g),l⟩ <;> simp [turn_at,Schedule.flip,shift,move,rotor,zeroBit]
        · right; simp [z,a,perm,d,c]
      obtain ⟨x,he⟩ := decode s z h
      refine ⟨x,?_⟩; apply Equiv.ext; intro i; have hh := Equiv.congr_fun he (d.symm i)
      simpa [perm,z,d,c] using congrArg c hh
    · rintro ⟨x,rfl⟩ i
      obtain ⟨z,rfl⟩ := d.surjective i
      have zero : turn s zeroBit z=z := by rcases z with ⟨(⟨w,j⟩|g),l⟩ <;> simp [turn_at,Schedule.flip,shift,move,rotor,zeroBit]
      change c (turn s x (d.symm (d z)))=c (turn s zeroBit (d.symm (d z))) ∨ _
      simpa [d,c,perm,zero] using (show c (turn s x z)=c z ∨ c (turn s x z)=c (turn s (fun _=>true) z) from
        (supports s x z).imp (congrArg c) (congrArg c))
  have accept (x) : Avoid τ (perm s x) ↔ s.independent x := by
    refine ⟨?_,stable_good s st x⟩
    intro ok j a b ev both; exact ok (bad s fit bf ev both.1 both.2)
  exact ⟨_,_,union_sparse ..,count_signed s _ _ inj dec accept common⟩
#print axioms reduction
end
end PermanentMod.Frame41.Tile
