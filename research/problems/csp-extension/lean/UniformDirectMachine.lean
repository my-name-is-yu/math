import UniformDirect
import PermanentBatch

namespace PermanentMod.Uniform.Direct
open Groundwork Groundwork.Prog Groundwork.Stepped Turing WeightedCSP WeightedCSP.Input Host Layout Finset

variable {α : Type} [Enc α]
@[fun_prop] theorem dim_un {x : α→W} (hx : PolyT x) : Unary fun i => dim (x i) := field_unary (tail_poly hx)
@[fun_prop] theorem prec_un {x : α→W} (hx : PolyT x) : Unary fun i => prec (x i) := field_unary hx
@[fun_prop] theorem dim_poly {x : α→W} (hx : PolyT x) : PolyT fun i => dim (x i) := (dim_un hx).poly
@[fun_prop] theorem prec_poly {x : α→W} (hx : PolyT x) : PolyT fun i => prec (x i) := (prec_un hx).poly
@[fun_prop] theorem count_poly : PolyT count := PolyT.pow_unary (dim_poly PolyT.id') (dim_un PolyT.id')
@[fun_prop] theorem digit_poly {x : α→W} {j i : α→ℕ} (hx : PolyT x) (hj : PolyT j) (hi : PolyT i) :
    PolyT fun t => digit (x t) (j t) (i t) :=
  (hj.div (PolyT.pow_unary (dim_poly hx)
    (Unary.of_le (dim_un hx) (hi.min' (dim_poly hx)) (fun _ => min_le_right ..)))).mod (dim_poly hx)
@[fun_prop] theorem cell_poly {x : α→W} {i j : α→ℕ} (hx : PolyT x) (hi : PolyT i) (hj : PolyT j) :
    PolyT fun t => cell (x t) (i t) (j t) := by unfold cell; fun_prop
@[fun_prop] theorem coll_poly {x : α→W} {j : α→ℕ} (hx : PolyT x) (hj : PolyT j) :
    PolyT fun t => collisions (x t) (j t) := by
  unfold collisions
  apply sum_poly (dim_un hx)
  apply sum_poly (dim_un (hx.comp (by fun_prop)))
  fun_prop

theorem term_poly : PolyT term := by
  have A : PolyT (Prod.fst (α:=W) (β:=ℕ)) := by fun_prop
  have B : PolyT (Prod.snd (α:=W) (β:=ℕ)) := by fun_prop
  have p := prod_poly (dim_un A) (f:=fun t i => cell t.1 (digit t.1 t.2 i) i) (by fun_prop)
  exact PolyT.ite' (PolyT.decide_eq (coll_poly A B) (PolyT.const 0)) p.natCast (PolyT.const 0)

theorem finish_poly : PolyT finish := by
  have fx : PolyT (Prod.fst (α:=W) (β:=ℤ)) := by fun_prop
  have sx : PolyT (Prod.snd (α:=W) (β:=ℤ)) := by fun_prop
  have h := prec_un fx
  have pow := PolyT.pow_unary (PolyT.const 2) h
  exact (PolyT.toWord' h ((Program.unsigned_poly sx pow))).congr fun x => by
    unfold finish
    congr 1
    apply Int.ofNat_inj.mp
    rw [Program.umod_eq _ (by positivity)]
    simp [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity : (2:ℤ)^(prec x.1)≠0))]

end PermanentMod.Uniform.Direct
