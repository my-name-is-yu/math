import HafnianProgram
set_option maxHeartbeats 1800000
namespace HafnianMod.Wire
open WeightedCSP WeightedCSP.Input Groundwork Groundwork.Prog

variable {α : Type} [Enc α]
@[fun_prop] theorem dim_un {x : α→W} (hx : PolyT x) : Unary fun a => dim (x a) :=
  PermanentMod.Program.n_un (PermanentMod.Program.raw_poly hx)
@[fun_prop] theorem kn_un {x : α→W} (hx : PolyT x) : Unary fun a => precn (x a) :=
  PermanentMod.Program.k_un (PermanentMod.Program.raw_poly hx)
@[fun_prop] theorem gr_poly {x : α→W} (hx : PolyT x) : PolyT fun a => grid (x a) :=
  PermanentMod.Program.array_poly (PermanentMod.Program.raw_poly hx)
@[fun_prop] theorem md_poly {x : α→W} (hx : PolyT x) : PolyT fun a => modn (x a) :=
  Numeric.mod_poly (dim_un hx) (kn_un hx)
@[fun_prop] theorem rd_un {x : α→W} {y : α→ℕ} (hx : PolyT x) (hy : PolyT y) :
    Unary fun a => roundAt (x a) (y a) :=
  Unary.of_le (Numeric.half_un (dim_un hx))
    (PolyT.min' (hy.div (PermanentMod.Program.count_poly hx)) (Numeric.half_un (dim_un hx)).poly) fun _ => min_le_right ..
@[fun_prop] theorem ev_poly {x : α→W} {y : α→ℕ} (hx : PolyT x) (hy : PolyT y) :
    PolyT fun a => evalAt (x a) (y a) :=
  (Numeric.step_poly (Numeric.half_un (dim_un hx)) (kn_un hx)).mul (rd_un hx hy).poly
@[fun_prop] theorem it_un {x : α→W} (hx : PolyT x) : Unary fun a => steps (x a) :=
  ((Numeric.half_un (dim_un hx)).add (Unary.const 1)).add (kn_un hx)
@[fun_prop] theorem bits_un {x : α→W} (hx : PolyT x) : Unary fun a => capBits (x a) := by
  unfold capBits; apply Unary.of_length; fun_prop
@[fun_prop] theorem bc_poly {x : α→W} {y a b : α→ℕ} (hx : PolyT x) (hy : PolyT y) (ha : PolyT a) (hb : PolyT b) :
    PolyT fun t => bc (x t) (y t) (a t) (b t) :=
  Numeric.b_poly (dim_un hx).poly (md_poly hx) (ev_poly hx hy) (gr_poly hx) ha hb
@[fun_prop] theorem uc_poly {x : α→W} {y a b : α→ℕ} (hx : PolyT x) (hy : PolyT y) (ha : PolyT a) (hb : PolyT b) :
    PolyT fun t => uc (x t) (y t) (a t) (b t) :=
  Numeric.u_poly (dim_un hx) (md_poly hx) (ev_poly hx hy) (it_un hx) ((dim_un hx).poly.mul (dim_un hx).poly) (gr_poly hx) ha hb
@[fun_prop] theorem sc_poly {x : α→W} {y : α→ℕ} (hx : PolyT x) (hy : PolyT y) : PolyT fun t => sc (x t) (y t) :=
  Numeric.scalar_poly (dim_un hx) (md_poly hx) (ev_poly hx hy) (it_un hx) (gr_poly hx)
@[fun_prop] theorem row_poly {x : α→W} {y r : α→ℕ} (hx : PolyT x) (hy : PolyT y) (hr : PolyT r) :
    PolyT fun t => rowData (x t) (y t) (r t) := by
  have rg:=PolyT.range ((dim_un hx).mul (dim_un hx))
  have pos (j : ℕ) := PermanentMod.Program.fg_poly hx hy ((PolyT.const j).add ((PolyT.const 3).mul hr))
  have p:=PolyT.id' (α:=α×ℕ)
  have d:=p.snd.div ((dim_un hx).poly.comp p.fst)
  have m:=p.snd.mod ((dim_un hx).poly.comp p.fst)
  have a:=hx.comp p.fst
  have b:=hy.comp p.fst
  have cell:=PermanentMod.Program.cw_poly ((pos 7).comp p.fst) (bc_poly a b d m) (uc_poly a b d m) d m
  exact PolyT.cons' (PolyT.natCast (pos 5)) (PolyT.cons' (PolyT.natCast (pos 6)) (PolyT.map cell rg))
theorem build_poly : PolyT build := by
  let fx := (PolyT.id' (α:=Arg)).fst
  let fy := (PolyT.id' (α:=Arg)).snd
  have v := PermanentMod.Program.fg_un fx fy (PolyT.const 0)
  have m := PermanentMod.Program.fg_un fx fy (PolyT.const 1)
  have w := (v.add (bits_un fx)).add (Unary.const 1)
  have zeros : PolyT fun p : Arg => List.replicate (fieldOf p.1 p.2 0 * fieldOf p.1 p.2 0) false :=
    (PolyT.map (f:=fun (_ : Arg) (_ : Unit) => false) (PolyT.const false) (v.mul v)).congr (by simp)
  apply Raw.header_poly m (Raw.header_poly v (Raw.header_poly (dim_un fx) (Raw.header_poly w ?_)))
  apply PolyT.append zeros
  apply PolyT.flatMap
  · exact Raw.packet_poly (w.comp (PolyT.id' (α:=Arg×ℤ)).fst) PolyT.id'.snd
  exact PolyT.flatMap (row_poly (fx.comp PolyT.id'.fst) (fy.comp PolyT.id'.fst) PolyT.id'.snd) (PolyT.range m)
theorem weight_poly : PolyT weight := by
  let x:=(PolyT.id' (α:=Arg)).fst
  let y:=(PolyT.id' (α:=Arg)).snd
  have nu := Numeric.half_un (dim_un x)
  have iu := rd_un x y
  have iu' : Unary fun p : Arg => dim p.1/2-roundAt p.1 p.2 := Unary.of_le nu (nu.poly.sub iu.poly) fun _ => Nat.sub_le _ _
  have ch := (PermanentMod.Host.fact_poly nu).div ((PermanentMod.Host.fact_poly iu).mul (PermanentMod.Host.fact_poly iu'))
  have s := PolyT.decide_eq (((nu.poly.sub iu.poly).add (PermanentMod.Program.fg_poly x y (PolyT.const 3))).mod (PolyT.const 2)) (PolyT.const 0)
  have v := ((PolyT.natCast ch).mulZ (PolyT.natCast (PermanentMod.Program.fg_poly x y (PolyT.const 2)))).mulZ (PolyT.natCast (sc_poly x y))
  exact PolyT.ite' s v v.negZ
theorem num_poly : PolyT num := by
  have d := (dim_un (PolyT.id' (α:=W))).poly
  have z := PolyT.const (α:=W) 0
  have result := ((d.div (PolyT.const 2)).add (PolyT.const 1)).mul (PermanentMod.Program.count_poly (PolyT.id' (α:=W)))
  have run := PolyT.ite' (PolyT.decide_lt d (PolyT.const 2)) z
    (PolyT.ite' (PolyT.decide_eq (d.mod (PolyT.const 2)) z) result z)
  apply run.congr
  intro x
  by_cases h : dim x<2 <;> by_cases e : dim x%2=0 <;> simp [num,h,e]
theorem finish_poly : PolyT finish := by
  let x := (PolyT.id' (α:=W×ℤ)).fst
  have k := kn_un x
  have pow := PolyT.pow_unary (PolyT.const 2) k
  have n := dim_un x
  have z0 := PolyT.toWord' k ((PolyT.const 1).mod pow)
  have v := (PermanentMod.Program.unsigned_poly (PolyT.id' (α:=W×ℤ)).snd (md_poly x)).div (Numeric.den_poly n k)
  exact PolyT.ite' (PolyT.decide_eq n.poly (PolyT.const 0)) z0 (PolyT.toWord' k v)
end HafnianMod.Wire
