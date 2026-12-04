import ClassesTemplate42
namespace PermanentMod.Cycle42
open Equiv
/-- Two adjacent bars merge their six rail ports into one ordered set, along
with three singleton pins. All other bars retain their own rank block. -/
def grp (a b w : ℕ) := if w=b then a else w
def digit (T : Template) (side : Bool) (a b w d : ℕ) :=
  if w=a ∨ w=b then (T.key side (Fin.ofNat' 15 ((if w=a then 0 else 6)+d))).val else d
def wireKey (T : Template) (side : Bool) (a b w d : ℕ) :=
  16*grp a b w+digit T side a b w d

theorem pack_lt {g h i j : ℕ} (hi : i<16) (hj : j<16) :
    16*g+i < 16*h+j ↔ g<h ∨ (g=h ∧ i<j) := by omega

private theorem digit_bd (T : Template) (side a b w d) (hd : d<6) :
    digit T side a b w d<16 := by
  unfold digit; split
  · have := (T.key side (Fin.ofNat' 15 ((if w=a then 0 else 6)+d))).isLt; omega
  · omega

theorem wire_inj (T : Template) (inj : ∀ r, Function.Injective (T.key r))
    (side : Bool) {a b w z p q : ℕ} (ab : a<b) (hp : p<6) (hq : q<6)
    (eq : wireKey T side a b w p=wireKey T side a b z q) : w=z ∧ p=q := by
  have pbd := digit_bd T side a b w p hp; have qbd := digit_bd T side a b z q hq
  unfold wireKey at eq
  have gr : grp a b w=grp a b z := by omega
  have di : digit T side a b w p=digit T side a b z q := by omega
  unfold grp at gr; unfold digit at di
  split_ifs at gr di <;> try omega
  all_goals
    have h := congrArg Fin.val (inj side (Fin.ext di))
    simp only [Fin.val_ofNat'] at h <;> omega

theorem pin_ne (T : Template) (inj : ∀ r, Function.Injective (T.key r))
    (side : Bool) {a b w p : ℕ} (ab : a<b) (hp : p<6) (l : Fin 3) :
    wireKey T side a b w p ≠ 16*a+(T.key side ⟨12+l.val,by have := l.isLt; omega⟩).val := by
  intro eq
  have bound := digit_bd T side a b w p hp
  let u : Fin 15 := ⟨12+l.val,by have := l.isLt; omega⟩
  have small := (T.key side u).isLt
  change wireKey T side a b w p=16*a+(T.key side u).val at eq
  unfold wireKey at eq
  have gr : grp a b w=a := by omega
  have di : digit T side a b w p=(T.key side u).val := by omega
  unfold grp at gr; unfold digit at di
  split_ifs at gr di <;> try omega
  all_goals
    have h := congrArg Fin.val (inj side (Fin.ext di)); have := l.isLt
    simp only [Fin.val_ofNat',u] at h <;> omega

/-- Adjacent active owners retain lane order under each of the three allowed
rail choices. This applies on either axis, including the edge of a test. -/
theorem wire_order (T : Template) (hm : monotonePorts T) (side : Bool)
    {a b w z l j : ℕ} (ab : a<b) (lw : l<3) (lj : j<3)
    (visibleW : ¬(a<w ∧ w<b)) (visibleZ : ¬(a<z ∧ z<b))
    (bits : ℕ→Bool) (legal : (bits a || bits b)=true)
    (order : w<z ∨ (w=z ∧ l<j)) :
    wireKey T side a b w (2*l+(bits w).toNat)<wireKey T side a b z (2*j+(bits z).toNat) := by
  have bt (u) : (bits u).toNat≤1 := by cases h : bits u <;> simp
  have g : grp a b w≤grp a b z := by unfold grp; split_ifs <;> omega
  unfold wireKey
  rw [pack_lt (digit_bd T side a b w _ (by have := bt w; omega))
    (digit_bd T side a b z _ (by have := bt z; omega))]
  rcases lt_or_eq_of_le g with g|g
  · exact Or.inl g
  right; refine ⟨g,?_⟩
  by_cases wh : w=a ∨ w=b
  · have zh : z=a ∨ z=b := by unfold grp at g; split_ifs at g <;> omega
    let i : Fin 6 := ⟨(if w=a then 0 else 3)+l,by split <;> omega⟩
    let k : Fin 6 := ⟨(if z=a then 0 else 3)+j,by split <;> omega⟩
    have ik : i<k := by change (if w=a then 0 else 3)+l<(if z=a then 0 else 3)+j; split_ifs <;> omega
    have rel := hm (bits a) (bits b) legal i k ik side
    have slot (n t : ℕ) (t3 : t<3) (own : n=a ∨ n=b) :
        let f := (if n=a then 0 else 3)+t
        moving (f/3) (f%3) (if f<3 then bits a else bits b)=
          (if n=a then 0 else 6)+(2*t+(bits n).toNat) := by
      dsimp only; unfold moving; rcases own with rfl|rfl <;> split_ifs <;> omega
    unfold digit; rw [if_pos wh,if_pos zh]
    have rw1 := slot w l lw wh; have rw2 := slot z j lj zh
    dsimp only [i,k] at rel
    have convertPort (n t : ℕ) (t3 : t<3) (own : n=a ∨ n=b) :
        let f := (if n=a then 0 else 3)+t
        let u := moving (f/3) (f%3) (if f<3 then bits a else bits b)
        ∀ (bd : u<15), (⟨u,bd⟩ : Fin 15)=Fin.ofNat' 15 ((if n=a then 0 else 6)+(2*t+(bits n).toNat)) := by
      dsimp only; intro bd; apply Fin.ext; simp only [Fin.val_ofNat']; have h := slot n t t3 own
      dsimp only at h; omega
    rw [convertPort w l lw wh _, convertPort z j lj zh _] at rel
    exact rel
  · have wz : w=z := by unfold grp at g; split_ifs at g <;> omega
    subst z; simp [digit,wh]; have := bt w; omega
end PermanentMod.Cycle42
