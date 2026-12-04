import PermanentProgram

set_option maxHeartbeats 1400000
namespace PermanentMod.Program
open WeightedCSP WeightedCSP.Input WeightedCSP.Raw Groundwork Groundwork.Prog Layout Scalar Host
open PaddedDescent.F
variable {α : Type} [Enc α]
@[fun_prop] theorem info_poly {x : α→W} (hx : PolyT x) : PolyT fun t => infoPart (x t) := by unfold infoPart; fun_prop
@[fun_prop] theorem raw_poly {x : α→W} (hx : PolyT x) : PolyT fun t => raw (x t) := by unfold raw; fun_prop
@[fun_prop] theorem k_un {x : α→W} (hx : PolyT x) : Unary fun t => prec (x t) := field_unary (info_poly hx)
@[fun_prop] theorem n_un {x : α→W} (hx : PolyT x) : Unary fun t => n (x t) := field_unary (raw_poly hx)
@[fun_prop] theorem count_un {x : α→W} (hx : PolyT x) : Unary fun t => count (x t) := by unfold count; fun_prop
@[fun_prop] theorem width_un {x : α→W} (hx : PolyT x) : Unary fun t => Layout.width (x t) := by unfold Layout.width; fun_prop
@[fun_prop] theorem k_poly {x : α→W} (hx : PolyT x) : PolyT fun t => prec (x t) := (k_un hx).poly
@[fun_prop] theorem n_poly {x : α→W} (hx : PolyT x) : PolyT fun t => n (x t) := (n_un hx).poly
@[fun_prop] theorem count_poly {x : α→W} (hx : PolyT x) : PolyT fun t => count (x t) := (count_un hx).poly
@[fun_prop] theorem width_poly {x : α→W} (hx : PolyT x) : PolyT fun t => Layout.width (x t) := (width_un hx).poly
@[fun_prop] theorem natAt_poly {x : α→W} {b i : α→ℕ} (hx : PolyT x) (hb : PolyT b) (hi : PolyT i) :
    PolyT fun t => natAt (x t) (b t) (i t) := by unfold natAt; fun_prop
@[fun_prop] theorem j_poly {x : α→W} {y : α→ℕ} (hx : PolyT x) (hy : PolyT y) : PolyT fun t => jVal (x t) (y t) := by unfold jVal; fun_prop
@[fun_prop] theorem i_poly {x : α→W} {y : α→ℕ} (hx : PolyT x) (hy : PolyT y) : PolyT fun t => iVal (x t) (y t) := PolyT.min' (hy.div (count_poly hx)) (n_poly hx)
@[fun_prop] theorem i_un {x : α→W} {y : α→ℕ} (hx : PolyT x) (hy : PolyT y) : Unary fun t => iVal (x t) (y t) :=
  Unary.of_le (n_un hx) (i_poly hx hy) (fun _ => min_le_right ..)
@[fun_prop] theorem fg_poly {x : α→W} {y j : α→ℕ} (hx : PolyT x) (hy : PolyT y) (hj : PolyT j) :
    PolyT fun t => fget (x t) (y t) (j t) := by unfold fget Layout.get tableData Layout.block; fun_prop
@[fun_prop] theorem fg_un {x : α→W} {y j : α→ℕ} (hx : PolyT x) (hy : PolyT y) (hj : PolyT j) :
    Unary fun t => fget (x t) (y t) (j t) := Unary.of_le (width_un hx) (fg_poly hx hy hj) (fun _ => min_le_right ..)

theorem factorial_poly {n : α→ℕ} (hn : Unary n) : PolyT fun t => (n t).factorial :=
  (fact_poly hn).congr fun _ => fact_ok _
@[fun_prop] theorem scale_poly {x : α→W} (hx : PolyT x) : PolyT fun t => scale (n (x t)) (prec (x t)) := by
  have a := factorial_poly (n_un hx)
  have b := factorial_poly ((Unary.const 2).mul (k_un hx))
  exact ((PolyT.const 2).mul a).mul b
@[fun_prop] theorem divisor_poly {x : α→W} (hx : PolyT x) : PolyT fun t => divisor (n (x t)) (prec (x t)) := by
  have a := factorial_poly (n_un hx)
  have b := factorial_poly ((Unary.const 2).mul (k_un hx))
  have pow := PolyT.pow_unary (scale_poly hx) (n_un hx)
  exact (b.mul a).mul pow
@[fun_prop] theorem m_poly {x : α→W} (hx : PolyT x) : PolyT fun t => m (x t) := by
  unfold m modulus
  exact (divisor_poly hx).mul (PolyT.pow_unary (PolyT.const 2) (k_un hx))
@[fun_prop] theorem z_poly {x : α→W} {y : α→ℕ} (hx : PolyT x) (hy : PolyT y) : PolyT fun t => z (x t) (y t) := by
  unfold z; fun_prop
@[fun_prop] theorem h_un {x : α→W} (hx : PolyT x) : Unary fun t => h (x t) :=
  ((n_un hx).add (Unary.const 1)).add (k_un hx)
@[fun_prop] theorem array_poly {x : α→W} (hx : PolyT x) : PolyT fun t => array (x t) := by
  apply matrix_poly (n_un hx); fun_prop
@[fun_prop] theorem inv_poly {x : α→W} {y : α→ℕ} (hx : PolyT x) (hy : PolyT y) :
    PolyT fun t => Program.inverse (x t) (y t) :=
  Host.inverse_poly (n_un hx) (m_poly hx) (z_poly hx hy) (n_poly hx) (h_un hx) (array_poly hx)
@[fun_prop] theorem bc_poly {x : α→W} {y u v : α→ℕ} (hx : PolyT x) (hy : PolyT y) (hu : PolyT u) (hv : PolyT v) :
    PolyT fun t => Bcell (x t) (y t) (u t) (v t) := cap_poly (m_poly hx) ((PolyT.ite' (PolyT.decide_eq hu hv) (PolyT.const 1) (PolyT.const 0)).add ((z_poly hx hy).mul (at_poly (n_poly hx) hu hv (array_poly hx))))
@[fun_prop] theorem uc_poly {x : α→W} {y u v : α→ℕ} (hx : PolyT x) (hy : PolyT y) (hu : PolyT u) (hv : PolyT v) :
    PolyT fun t => Ucell (x t) (y t) (u t) (v t) := by unfold Ucell; fun_prop
@[fun_prop] theorem bits_un {x : α→W} (hx : PolyT x) : Unary fun t => wBits (x t) := by
  unfold wBits; apply Unary.of_length; fun_prop
@[fun_prop] theorem cw_poly {k b u l r : α→ℕ} (hk : PolyT k) (hb : PolyT b) (hu : PolyT u) (hl : PolyT l) (hr : PolyT r) :
    PolyT fun t => chooseWeight (k t) (b t) (u t) (l t) (r t) := by unfold chooseWeight; fun_prop

@[fun_prop] theorem rows_poly {x : α→W} {y r : α→ℕ} (hx : PolyT x) (hy : PolyT y) (hr : PolyT r) :
    PolyT fun t => rowData (x t) (y t) (r t) := by
  have rg := PolyT.range ((n_un hx).mul (n_un hx))
  have pos (j : ℕ) := fg_poly hx hy ((PolyT.const j).add ((PolyT.const 3).mul hr))
  have a := pos 5
  have b := pos 6
  have p := PolyT.id' (α:=α×ℕ)
  have test := (PolyT.decide_le a b).comp p.fst
  have div := p.snd.div ((n_poly hx).comp p.fst)
  have mod := p.snd.mod ((n_poly hx).comp p.fst)
  have l := PolyT.ite' test div mod
  have t := PolyT.ite' test mod div
  have X := hx.comp p.fst
  have Y := hy.comp p.fst
  have cell := cw_poly ((pos 7).comp p.fst) (bc_poly X Y l t) (uc_poly X Y l t) l t
  exact PolyT.cons' (PolyT.natCast (PolyT.min' a b)) (PolyT.cons' (PolyT.natCast (PolyT.max' a b)) (PolyT.map cell rg))

theorem build_poly : PolyT build := by
  let fst := Prod.fst (α:=W) (β:=ℕ)
  let snd := Prod.snd (α:=W) (β:=ℕ)
  have fx : PolyT fst := by unfold fst; fun_prop
  have fy : PolyT snd := by unfold snd; fun_prop
  have v := fg_un fx fy (PolyT.const 0)
  have m := fg_un fx fy (PolyT.const 1)
  have w := (v.add (bits_un fx)).add (Unary.const 1)
  have zeroes : PolyT fun p : Batch.Arg => List.replicate (fget p.1 p.2 0*fget p.1 p.2 0) false := by
    exact (PolyT.map (f:=fun (_ : Batch.Arg) (_ : Unit) => false) (PolyT.const false) (v.mul v)).congr (fun _ => by simp [fst,snd])
  apply Raw.header_poly m (Raw.header_poly v (Raw.header_poly (n_un fx) (Raw.header_poly w ?_)))
  apply PolyT.append zeroes
  apply PolyT.flatMap
  · exact Raw.packet_poly (w.comp (PolyT.id' (α:=Batch.Arg×ℤ)).fst) PolyT.id'.snd
  exact PolyT.flatMap (rows_poly (fx.comp PolyT.id'.fst) (fy.comp PolyT.id'.fst) PolyT.id'.snd) (PolyT.range m)

theorem weight_poly : PolyT weight := by
  have x : PolyT (Prod.fst (α:=W) (β:=ℕ)) := by fun_prop
  have y : PolyT (Prod.snd (α:=W) (β:=ℕ)) := by fun_prop
  have nu := n_un x
  have iu := i_un x y
  have iu' : Unary fun p : Batch.Arg => n p.1-iVal p.1 p.2 := Unary.of_le nu (nu.poly.sub iu.poly) fun _ => Nat.sub_le _ _
  have ch := (fact_poly nu).div ((fact_poly iu).mul (fact_poly iu'))
  have dt := Host.det_poly nu (m_poly x) (z_poly x y) (h_un x) (array_poly x)
  have sign := PolyT.decide_eq (((nu.poly.sub iu.poly).add (fg_poly x y (PolyT.const 3))).mod (PolyT.const 2)) (PolyT.const 0)
  have v := ((PolyT.natCast ch).mulZ (PolyT.natCast (fg_poly x y (PolyT.const 2)))).mulZ (PolyT.natCast dt)
  exact PolyT.ite' sign v v.negZ

theorem num_poly : PolyT num := by unfold num; fun_prop
@[fun_prop] theorem unsigned_poly {s : α→ℤ} {d : α→ℕ} (hs : PolyT s) (hd : PolyT d) :
    PolyT fun t => unsignedMod (s t) (d t) := by unfold unsignedMod; fun_prop

theorem finish_poly : PolyT finish := by
  have fx : PolyT (Prod.fst (α:=W) (β:=ℤ)) := by fun_prop
  have k := k_un fx
  have pow := PolyT.pow_unary (PolyT.const 2) k
  have nn := n_poly fx
  have z0 := PolyT.toWord' k ((PolyT.const 1).mod pow)
  have z1 := PolyT.toWord' k (natAt_poly (tail_poly (raw_poly fx)) k.poly (PolyT.const 0))
  have r := PolyT.toWord' k ((unsigned_poly PolyT.id'.snd (m_poly fx)).div (divisor_poly fx))
  exact PolyT.ite' (PolyT.decide_eq nn (PolyT.const 0)) z0 (PolyT.ite' (PolyT.decide_eq nn (PolyT.const 1)) z1 r)

end PermanentMod.Program
