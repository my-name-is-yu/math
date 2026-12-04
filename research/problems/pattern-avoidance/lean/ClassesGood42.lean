import ClassesEven42
import ClassesMatching42
namespace PermanentMod.Cycle42.Geo
open Equiv Event40 Event40.Schedule
noncomputable section
open scoped Classical
variable {v m : ℕ} (s : Schedule v m)

private abbrev tr (x : Fin v→Bool) (w : Fin v) (i : Fin (6*half s w+1)) :=
  Walk.trace (start s w) (half s w) i (x w)

private theorem plain (x : Fin v→Bool) {w z : Fin v}
    (i : Fin (6*half s w+1)) (j : Fin (6*half s z+1)) {t : ℕ}
    (ti : (tr s x w i).t=t) (tj : (tr s x z j).t=t)
    (ord : w<z ∨ (w=z ∧ (tr s x w i).lane<(tr s x z j).lane)) (r : Bool) :
    16*w.val+Walk.port (start s w) (half s w) (axis r t) (tr s x w i).lane (tr s x w i).rail <
    16*z.val+Walk.port (start s z) (half s z) (axis r t) (tr s x z j).lane (tr s x z j).rail := by
  have ai := wire_info s x w i; have aj := wire_info s x z j
  have b1 := port_bd (A:=start s w) (H:=half s w) (ax:=axis r t) (tr s x w i).rail ai.2.2.1
  rw [pack_lt b1 (port_bd _ aj.2.2.1)]
  rcases ord with wz|⟨rfl,hl⟩
  · exact Or.inl wz
  right; refine ⟨rfl,?_⟩
  have rail : (tr s x w i).rail=(tr s x w j).rail := by
    rw [ai.2.2.2.1,aj.2.2.2.1,ti,tj]
  have nocap : axis r t ≠ start s w+2*half s w+1 := by
    intro eq; rw [stop] at eq
    have bound := ai.2.1; change (tr s x w i).t≤_ at bound; rw [ti] at bound
    have eqt : t=8*(s.last w+1) := by cases r <;> dsimp [axis,rowAxis,colAxis] at eq <;> omega
    have e1 := ai.2.2.2.2 (ti.trans eqt); have e2 := aj.2.2.2.2 (tj.trans eqt)
    exact hl.ne (congrArg (fun h => (tr s x w h).lane) (Fin.ext (e1.trans e2.symm)))
  have increase (A H ax l j : ℕ) (bit : Bool) (lt : l<j) (nc : ax≠A+2*H+1) :
      Walk.port A H ax l bit<Walk.port A H ax j bit := by
    unfold Walk.port; split_ifs <;> omega
  rw [rail]; exact increase _ _ _ _ _ _ hl nocap

private theorem wires (T : Template) (hm : monotonePorts T) (x : Fin v→Bool) (ok : s.independent x)
    {w z : Fin v} (i : Fin (6*half s w+1)) (j : Fin (6*half s z+1)) {t : ℕ}
    (ti : (tr s x w i).t=t) (tj : (tr s x z j).t=t) (off : ¬eventCell t)
    (ord : w<z ∨ (w=z ∧ (tr s x w i).lane<(tr s x z j).lane)) (r : Bool) :
    inner s T x r (.inl ⟨w,i⟩) < inner s T x r (.inl ⟨z,j⟩) := by
  change groupKey s T (axis r (tr s x w i).t) _ _ < groupKey s T (axis r (tr s x z j).t) _ _
  rw [ti,tj]
  have normal := plain s x i j ti tj ord r
  by_cases on : testAxis (axis r t)
  · rw [on_group s T on,on_group s T on]
    obtain ⟨div,low,high⟩ := touching r on
    rw [div]
    cases e : s.edge (t/8) with
    | none => exact normal
    | some owners =>
      obtain ⟨a,b⟩ := owners; dsimp only
      have odd : t%2=1 := by unfold eventCell at off; omega
      let bit (n : ℕ) := if h : n<v then !(x ⟨n,h⟩) else false
      have ownbit (w : Fin v) : bit w.val= !(x w) := by simp [bit]
      have rail (w : Fin v) (i : Fin (6*half s w+1)) (hit : (tr s x w i).t=t) :
          (tr s x w i).rail=bit w.val := by rw [(wire_info s x w i).2.2.2.1,hit,ownbit,odd]; simp
      rw [uncap s w on,uncap s z on,rail w i ti,rail z j tj]
      have vis (w : Fin v) (i : Fin (6*half s w+1)) (hit : (tr s x w i).t=t) : ¬(a.val<w.val ∧ w.val<b.val) := by
        rintro ⟨aw,wb⟩
        have ai := wire_info s x w i
        apply s.visible _ _ _ _ e aw wb
        have lo := ai.1; have hi := ai.2.1
        change 8*s.first w≤(tr s x w i).t at lo; change (tr s x w i).t≤_ at hi
        rw [hit] at lo hi; omega
      have legal : (bit a.val || bit b.val)=true := by
        rw [ownbit,ownbit]; have h := ok _ _ _ e
        cases ha : x a <;> cases hb : x b <;> simp_all
      apply wire_order T hm _ (show a.val<b.val from (s.valid _ _ _ e).1)
        (wire_info s x w i).2.2.1 (wire_info s x z j).2.2.1 (vis w i ti) (vis z j tj) bit legal
      exact ord.imp id (fun ⟨wz,lt⟩ => ⟨congrArg Fin.val wz,lt⟩)
  · unfold testAxis at on; simpa only [groupKey,if_neg on] using normal

theorem same_order (T : Template) (inj : ∀ r, Function.Injective (T.key r)) (hm : monotonePorts T)
    (x : Fin v→Bool) (ok : s.independent x) {p q : Slot s} (ne : p≠q) (tm : arc s x p=arc s x q) :
    (∀ r,pos s T x r p<pos s T x r q) ∨ (∀ r,pos s T x r q<pos s T x r p) := by
  have lift (p q : Slot s) (eq : arc s x p=arc s x q) (lt : ∀ r,inner s T x r p < inner s T x r q) :
      ∀ r,pos s T x r p<pos s T x r q := fun r => side_same s T x r (congrArg _ eq) (lt r)
  apply Or.imp (lift p q tm) (lift q p tm.symm)
  by_cases ev : eventCell (arc s x q)
  · exact same_even s T inj x ne ev tm rfl
  rcases p with ⟨w,h⟩|⟨j,b,l⟩ <;> rcases q with ⟨z,i⟩|⟨j',b',l'⟩
  · rcases lt_trichotomy w z with wz|wz|zw
    · left; exact wires s T hm x ok h i tm rfl ev (.inl wz)
    · subst z
      have diff : (tr s x w h).lane ≠ (tr s x w i).lane := fun eq =>
        ne (by rw [wire_unique s x w tm eq])
      rcases lt_or_gt_of_ne diff with a|a
      · left; exact wires s T hm x ok h i tm rfl ev (.inr ⟨rfl,a⟩)
      · right; exact wires s T hm x ok i h rfl tm ev (.inr ⟨rfl,a⟩)
    · right; exact wires s T hm x ok i h rfl tm ev (.inl zw)
  · exact (ev (pin_data s x _ _ _ rfl).1).elim
  · exact (ev (pin_data s x _ _ _ tm).1).elim
  · exact (ev (pin_data s x _ _ _ rfl).1).elim

theorem free (T : Template) (inj : ∀ r, Function.Injective (T.key r)) (hm : monotonePorts T)
    (x : Fin v→Bool) (ok : s.independent x) : Frame41.Avoid Frame41.dec3 (perm s T x) := by
  apply (Frame41.seed321 _).mpr
  rintro ⟨a,b,c,ab,bc,cb,ba⟩
  obtain ⟨p,rfl⟩ := (placed s T x true).surjective a
  obtain ⟨q,rfl⟩ := (placed s T x true).surjective b
  obtain ⟨z,rfl⟩ := (placed s T x true).surjective c
  simp only [placed_apply,reads] at *
  have close (p q : Slot s) (rlt : pos s T x true p<pos s T x true q)
      (clt : pos s T x false q<pos s T x false p) :
      arc s x p≤arc s x q+1 ∧ arc s x q≤arc s x p+1 ∧ arc s x p≠arc s x q := by
    have far (u w : Slot s) (f : arc s x u+1<arc s x w) (r : Bool) :
        pos s T x r u<pos s T x r w := by
      apply side_before; cases r <;> dsimp [axis,rowAxis,colAxis] <;> omega
    refine ⟨le_of_not_gt (fun gt => (not_lt_of_gt rlt) (far q p gt true)),le_of_not_gt (fun gt => (not_lt_of_gt clt) (far p q gt false)),?_⟩
    intro eq
    rcases same_order s T inj hm x ok (p:=p) (q:=q) (fun zz => rlt.ne (congrArg _ zz)) eq with f|f
    · exact (not_lt_of_gt clt) (f false)
    · exact (not_lt_of_gt rlt) (f true)
  have h1 := close p q ab ba; have h2 := close q z bc cb; have h3 := close p z (ab.trans bc) (cb.trans ba)
  omega
end
end PermanentMod.Cycle42.Geo
