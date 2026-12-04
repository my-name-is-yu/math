import HafnianNumeric
namespace HafnianMod.Numeric
open Groundwork Groundwork.Prog WeightedCSP WeightedCSP.Input
open PermanentMod.Host PermanentMod.Program
variable {α : Type} [Enc α]
@[fun_prop] theorem rev_poly {n i : α→ℕ} (hn : PolyT n) (hi : PolyT i) : PolyT fun a => rev (n a) (i a) := by
  unfold rev; fun_prop
@[fun_prop] theorem sym_poly {n m t i j : α→ℕ} {l : α→List ℕ}
    (hn : PolyT n) (hm : PolyT m) (ht : PolyT t) (hi : PolyT i) (hj : PolyT j) (hl : PolyT l) :
    PolyT fun a => sym (n a) (m a) (l a) (t a) (i a) (j a) := by unfold sym; fun_prop
@[fun_prop] theorem std_poly {n m t : α→ℕ} {l : α→List ℕ}
    (hn : Unary n) (hm : PolyT m) (ht : PolyT t) (hl : PolyT l) :
    PolyT fun a => standardList (n a) (m a) (l a) (t a) := by
  apply matrix_poly hn
  have k : PolyT (Prod.fst (α:=α) (β:=ℕ×ℕ)) := by fun_prop
  have n' := hn.poly.comp k
  have m' := hm.comp k
  have t' := ht.comp k
  have l' := hl.comp k
  have u := (PolyT.id' (α:=α×ℕ×ℕ)).snd.fst
  have v := (PolyT.id' (α:=α×ℕ×ℕ)).snd.snd
  have rv := rev_poly n' u
  have e := sym_poly n' m' t' rv v l'
  exact PolyT.ite' (PolyT.decide_lt u rv) (sub_poly m' (PolyT.const 0) e) e
@[fun_prop] theorem inv_poly {n m z h t : α→ℕ} {l : α→List ℕ}
    (hn : Unary n) (hm : PolyT m) (hz : PolyT z) (hh : Unary h) (ht : PolyT t) (hl : PolyT l) :
    PolyT fun a => inverseList (n a) (m a) (z a) (h a) (l a) (t a) :=
  PermanentMod.Host.inverse_poly hn hm hz hn.poly hh (std_poly hn hm ht hl)
@[fun_prop] theorem u_poly {n m z h t i j : α→ℕ} {l : α→List ℕ}
    (hn : Unary n) (hm : PolyT m) (hz : PolyT z) (hh : Unary h) (ht : PolyT t)
    (hl : PolyT l) (hi : PolyT i) (hj : PolyT j) :
    PolyT fun a => uEntry (n a) (m a) (z a) (h a) (l a) (t a) (i a) (j a) := by
  have nn := hn.poly
  unfold uEntry
  fun_prop
@[fun_prop] theorem b_poly {n m z i j : α→ℕ} {l : α→List ℕ}
    (hn : PolyT n) (hm : PolyT m) (hz : PolyT z) (hl : PolyT l) (hi : PolyT i) (hj : PolyT j) :
    PolyT fun a => bEntry (n a) (m a) (z a) (l a) (i a) (j a) := by
  unfold bEntry; fun_prop
@[fun_prop] theorem pivot_poly {n m z h t : α→ℕ} {l : α→List ℕ}
    (hn : Unary n) (hm : PolyT m) (hz : PolyT z) (hh : Unary h) (ht : PolyT t) (hl : PolyT l) :
    PolyT fun a => pivotEntry (n a) (m a) (z a) (h a) (l a) (t a) := by
  have nn := hn.poly
  unfold pivotEntry
  fun_prop
@[fun_prop] theorem scalar_poly {n m z h : α→ℕ} {l : α→List ℕ}
    (hn : Unary n) (hm : PolyT m) (hz : PolyT z) (hh : Unary h) (hl : PolyT l) :
    PolyT fun a => scalar (n a) (m a) (z a) (h a) (l a) := by
  apply cap_poly hm
  apply prod_poly (hn.mul hn)
  have f : PolyT (Prod.fst (α:=α) (β:=ℕ)) := by fun_prop
  exact pivot_poly (hn.comp f) (hm.comp f) (hz.comp f) (hh.comp f) (by fun_prop) (hl.comp f)
@[fun_prop] theorem half_un {n : α→ℕ} (hn : Unary n) : Unary fun a => n a / 2 :=
  Unary.of_le hn (hn.poly.div (PolyT.const 2)) (fun _ => Nat.div_le_self ..)
@[fun_prop] theorem step_poly {b k : α→ℕ} (hb : Unary b) (hk : Unary k) :
    PolyT fun a => PermanentMod.Scalar.scale (b a) (k a) :=
  ((PolyT.const 2).mul (factorial_poly hb)).mul (factorial_poly ((Unary.const 2).mul hk))
@[fun_prop] theorem den_poly {n k : α→ℕ} (hn : Unary n) (hk : Unary k) :
    PolyT fun a => denom (n a) (k a) :=
  (factorial_poly (half_un hn)).mul (PolyT.pow_unary (step_poly (half_un hn) hk) (half_un hn))
@[fun_prop] theorem mod_poly {n k : α→ℕ} (hn : Unary n) (hk : Unary k) :
    PolyT fun a => modSize (n a) (k a) := (den_poly hn hk).mul (PolyT.pow_unary (PolyT.const 2) hk)
end HafnianMod.Numeric
