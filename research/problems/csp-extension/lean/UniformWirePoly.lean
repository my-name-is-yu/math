import UniformWire
import PermanentCounter

namespace PermanentMod.Uniform.Wire
open Groundwork Groundwork.Prog WeightedCSP WeightedCSP.Input PermanentMod.Host Turing
set_option maxHeartbeats 1500000
variable {α : Type} [Enc α]
@[fun_prop] private theorem succ_poly {n : α→ℕ} (h : PolyT n) :
    PolyT fun x => (n x).succ := h.add (PolyT.const 1)
@[fun_prop] private theorem bool_test {f : α→Bool} (h : PolyT f) : PolyT fun x => decide (f x=true) := by simpa using h
variable {k j i e s : α→ℕ}
@[fun_prop] theorem radix_un (hk : Unary k) : Unary fun x => radix (k x) := ((Unary.const 2).mul hk).add (Unary.const 2)
@[fun_prop] theorem width_un (hk : Unary k) : Unary fun x => width (k x) := ((Unary.const 4).mul hk).add (Unary.const 2)
@[fun_prop] theorem count_poly (hk : Unary k) : PolyT fun x => codeCount (k x) :=
  PolyT.pow_unary (radix_un hk).poly (width_un hk)
@[fun_prop] theorem field_poly (hk : Unary k) (hj : PolyT j) (hi : PolyT i) :
    PolyT fun x => fieldAt (k x) (j x) (i x) :=
  (hj.div (PolyT.pow_unary (radix_un hk).poly (Unary.of_le (width_un hk) (hi.min' (width_un hk).poly)
    (fun _ => min_le_right ..)))).mod (radix_un hk).poly
@[fun_prop] theorem field_un (hk : Unary k) (hj : PolyT j) (hi : PolyT i) :
    Unary fun x => fieldAt (k x) (j x) (i x) :=
  Unary.of_le (radix_un hk) (field_poly hk hj hi) (fun _ => (Nat.mod_lt _ (by unfold radix; omega)).le)
@[fun_prop] theorem level_un (hk : Unary k) (hj : PolyT j) : Unary fun x => level (k x) (j x) := field_un hk hj (PolyT.const 0)
@[fun_prop] theorem arity_un (hk : Unary k) (hj : PolyT j) : Unary fun x => arity (k x) (j x) := field_un hk hj (PolyT.const 1)
@[fun_prop] theorem level_poly (hk : Unary k) (hj : PolyT j) : PolyT fun x => level (k x) (j x) := (level_un hk hj).poly
@[fun_prop] theorem arity_poly (hk : Unary k) (hj : PolyT j) : PolyT fun x => arity (k x) (j x) := (arity_un hk hj).poly
@[fun_prop] theorem endpoint_poly (hk : Unary k) (hj : PolyT j) (he : PolyT e) (hs : PolyT s) :
    PolyT fun x => endpoint (k x) (j x) (e x) (s x) := by unfold endpoint; fun_prop
@[fun_prop] theorem perm_poly (hk : Unary k) (hj : PolyT j) (hi : PolyT i) :
    PolyT fun x => perm (k x) (j x) (i x) := by have := hk.poly; unfold perm; fun_prop
@[fun_prop] theorem edge_poly (hk : Unary k) (hj : PolyT j) (he : PolyT e) :
    PolyT fun x => edgeId (k x) (j x) (e x) := by have := (radix_un hk).poly; unfold edgeId; fun_prop

@[fun_prop] theorem all_poly {n : α→ℕ} {p : α→ℕ→Bool} (hn : Unary n)
    (hp : PolyT fun q : α×ℕ => p q.1 q.2) : PolyT fun x => allUp (n x) (p x) :=
  PolyT.decide_eq (sum_poly hn (PolyT.ite' (bool_test hp) (PolyT.const 0) (PolyT.const 1))) (PolyT.const 0)
@[fun_prop] theorem first_poly {n : α→ℕ} {p : α→ℕ→Bool} (hn : Unary n)
    (hp : PolyT fun q : α×ℕ => p q.1 q.2) : PolyT fun x => first (n x) (p x) := by
  unfold first; have := hn.poly; fun_prop
@[fun_prop] theorem valid_poly (hk : Unary k) (hj : PolyT j) : PolyT fun x => valid (k x) (j x) := by
  have := hk.poly
  unfold valid; dsimp only; fun_prop
@[fun_prop] theorem inv_poly (hk : Unary k) (hj : PolyT j) : PolyT fun x => inversionCount (k x) (j x) := by
  unfold inversionCount
  apply sum_poly (arity_un hk hj)
  apply sum_poly (arity_un (hk.comp (by fun_prop)) (hj.comp (by fun_prop)))
  fun_prop
@[fun_prop] theorem mag_poly (hk : Unary k) (hj : PolyT j) : PolyT fun x => magnitude (k x) (j x) :=
  (PolyT.pow_unary (PolyT.const 2) (level_un hk hj)).mul
    ((fact_poly ((Unary.const 2).mul hk)).div (fact_poly (arity_un hk hj)))
@[fun_prop] theorem neg_poly (hk : Unary k) (hj : PolyT j) : PolyT fun x => negative (k x) (j x) := by unfold negative; fun_prop
@[fun_prop] theorem owner_poly (hk : Unary k) (hj : PolyT j) (hi : PolyT i) :
    PolyT fun x => owner (k x) (j x) (i x) := by unfold owner; fun_prop
@[fun_prop] theorem target_poly (hk : Unary k) (hj : PolyT j) (hi : PolyT i) :
    PolyT fun x => target (k x) (j x) (i x) := by unfold target; fun_prop
@[fun_prop] theorem row_poly (hk : Unary k) (hj : PolyT j) (hi : PolyT i) :
    PolyT fun x => row (k x) (j x) (i x) := by unfold row; dsimp only; fun_prop
@[fun_prop] theorem data_poly {p : α→Bool} (hk : Unary k) (hj : PolyT j) (hp : PolyT p) :
    PolyT fun x => data (k x) (j x) (p x) := by
  have hu : Unary fun x => if p x then level (k x) (j x) else 0 :=
    Unary.of_le (level_un hk hj) (PolyT.ite' (bool_test hp) (level_poly hk hj) (PolyT.const 0))
      (fun x => by split <;> omega)
  have := hu.poly
  have r := PolyT.range ((Unary.const 6).mul hu)
  unfold data; dsimp only; apply PolyT.append <;> fun_prop
@[fun_prop] theorem core_poly {x : α→W} (hx : PolyT x) (hj : PolyT j) : PolyT fun i => core (x i) (j i) := by
  have hk := Direct.prec_un hx
  have hb := ((Unary.const 8).mul hk).add (Unary.const 10)
  have hs := data_poly hk hj (valid_poly hk hj)
  have pieces : PolyT fun q : α×ℕ => toWord (8*Direct.prec (x q.1)+10) q.2 := PolyT.toWord' (hb.comp (by fun_prop)) (by fun_prop)
  have body := PolyT.flatMap (f:=fun t m => toWord (8*Direct.prec (x t)+10) m) pieces hs
  have header := Raw.header_poly hk (Raw.header_poly (Unary.const 1) (Raw.header_poly hb body))
  exact Raw.header_poly (Unary.of_length header) (header.append (tail_poly hx))
@[fun_prop] theorem job_poly {x : α→W} (hx : PolyT x) (hi : PolyT i) :
    PolyT fun t => job (x t) (i t) := hi.mod (count_poly (Direct.prec_un hx))
@[fun_prop] theorem point_poly {x : α→W} (hx : PolyT x) (hi : PolyT i) :
    PolyT fun t => point (x t) (i t) := hi.div (count_poly (Direct.prec_un hx))
theorem num_poly : PolyT num := by unfold num; fun_prop
theorem build_poly : PolyT build := Program.build_poly.comp (by fun_prop)
theorem weight_poly : PolyT weight := by
  have z : PolyT fun p : W×ℕ => Program.weight (core p.1 (job p.1 p.2),point p.1 p.2) := Program.weight_poly.comp (by fun_prop)
  unfold weight; dsimp only; fun_prop
theorem finish_poly : PolyT finish := Program.finish_poly.comp (by fun_prop)

end PermanentMod.Uniform.Wire
