import Access
import PrintedStatement
import ToTuring.Poly.Words

set_option maxHeartbeats 1500000

namespace WeightedCSP.Reader
open Finset Groundwork Groundwork.Prog PaddedDescent.F Input Wires Access Printed

def widths (n r : ℕ) (m : ℕ → Bool) := (List.range r).map fun i => digWidth n (m i)
def chunk (ws : List ℕ) (w : Word) (k : ℕ) :=
  (w.drop (ws.take k).sum).take (ws.getD k 0)
def valid (n : ℕ) (ws : List ℕ) (w : Word) :=
  w.length == ws.sum && (List.range ws.length).all fun k => ofWord (chunk ws w k) < n
def readDigit (n : ℕ) (ws : List ℕ) (w : Word) (k : ℕ) :=
  ofWord (chunk ws w k) % n
def node (x : Word) (g G : ℕ) := widths (domain x) (vertices x) (nodeMask g G)
def link (x : Word) (g G H : ℕ) :=
  widths (domain x) (vertices x * vertices x) (linkMask x g G H)
def stateAt (x : Word) (g G : ℕ) (w : Word) (a : ℕ) :=
  readDigit (domain x) (node x g G) w a

def vertexProduct (x : Word) (g G : ℕ) (z : Word) := prodL (vertices x) fun a =>
  if nodeMask g G a then unaryWeight x a (stateAt x g G z a) else 1

/-- Products always range over a polynomial number of explicit input entries. -/
def pairsProduct (x : Word) (f : ℕ → ℕ → ℤ) : ℤ :=
  prodL (vertices x) fun a => prodL (vertices x) fun b => f a b

def withinProduct (x : Word) (g G : ℕ) (z : Word) := pairsProduct x fun a b =>
  if a < b ∧ nodeMask g G a ∧ nodeMask g G b ∧ edge x a b then
    pairWeight x a b (stateAt x g G z a) (stateAt x g G z b) else 1

def across (x : Word) (a b u v : ℕ) : ℤ :=
  if edge x a b then (if a < b then pairWeight x a b u v else pairWeight x b a v u) else 1

def psi (x : Word) (g G H : ℕ) (z z' : Word) := pairsProduct x fun a b =>
  if nodeMask g G a && nodeMask g H b then across x a b (stateAt x g G z a) (stateAt x g H z' b)
  else 1

def half (x : Word) (a b u t : ℕ) : ℤ :=
  if edge x a b then (if a < b then (if t = u then 1 else 0) else pairWeight x b a t u) else 1

def labelAt (x : Word) (g G H : ℕ) (t : Word) (a b : ℕ) :=
  let k := if G < H then b + vertices x * a else a + vertices x * b
  readDigit (domain x) (link x g (min G H) (max G H)) t k

def side (x : Word) (g G H : ℕ) (z t : Word) :=
  if valid (domain x) (link x g (min G H) (max G H)) t then
    pairsProduct x fun a b => if nodeMask g G a && nodeMask g H b then
      half x a b (stateAt x g G z a) (labelAt x g G H t a b) else 1
  else 0

/-- Total extension of the network oracle. Outside its promise any answer is allowed. -/
def answer (x : Word) (g : ℕ) (q : NetQuery) : ℤ :=
  q.elim (fun p => if valid (domain x) (node x g p.1) p.2 then 1 else 0) fun q' =>
  q'.elim (fun p => vertexProduct x g p.1 p.2 * withinProduct x g p.1 p.2) fun q'' =>
  q''.elim (fun p => psi x g p.1.1 p.1.2 p.2.1 p.2.2)
           (fun p => side x g p.1.1 p.1.2 p.2.1 p.2.2)

theorem sum_widths (n r : ℕ) (m : ℕ → Bool) : (widths n r m).sum = total n r m := by
  induction r with
  | zero => simp [widths,total]
  | succ r ih => simp only [widths,List.range_succ,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,total,sum_range_succ] at ih ⊢
                 rw [ih]

theorem chunk_eq {k r : ℕ} (hk : k < r) (n : ℕ) (m : ℕ → Bool) (w : Word) :
    chunk (widths n r m) w k = chunkAt (fun i => digWidth n (m i)) k w := by
  have get : (widths n r m).getD k 0 = digWidth n (m k) := by
    simp [widths, List.getD_eq_getElem?_getD, hk]
  rw [chunk,get]
  simp only [widths, ← List.map_take,List.take_range,min_eq_left hk.le,chunkAt]
  rw [show ((List.range k).map fun i => digWidth n (m i)).sum = _ from sum_widths n k m]
  rfl

theorem valid_iff {ι : Type} [Fintype ι] [DecidableEq ι] {n r : ℕ} [NeZero n]
    (key : ι ≃ Fin r) (m : ℕ → Bool) (w : Word) :
    valid n (widths n r m) w = true ↔ w ∈ (chunksCode key m n).D := by
  rw [chunks_mem]
  simp only [valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, sum_widths]
  have len : (widths n r m).length = r := by simp [widths]
  simp only [len]
  exact and_congr_right fun _ => forall_congr' fun k => forall_congr' fun hk => by rw [chunk_eq hk]

variable {A : Type} [Enc A]
attribute [local fun_prop] ClauseBound.ParityChecks.CertLib.clog_polyT
@[fun_prop] theorem dig_poly {n : A → ℕ} {m : A → Bool} (hn : PolyT n) (hm : PolyT m) :
    PolyT fun i => digWidth (n i) (m i) := by unfold digWidth; fun_prop
@[fun_prop] theorem maskN_poly {g G k : A → ℕ} (hg : PolyT g) (hG : PolyT G) (hk : PolyT k) :
    PolyT fun i => nodeMask (g i) (G i) (k i) := by unfold nodeMask; fun_prop
@[fun_prop] theorem maskL_poly {x : A → Word} {g G H k : A → ℕ} (hx : PolyT x)
    (hg : PolyT g) (hG : PolyT G) (hH : PolyT H) (hk : PolyT k) :
    PolyT fun i => linkMask (x i) (g i) (G i) (H i) (k i) := by
  unfold linkMask
  exact PolyT.and' (PolyT.and' (maskN_poly hg hG (PolyT.div hk (vertices_poly hx)))
    (maskN_poly hg hH (PolyT.mod hk (vertices_poly hx))))
    (edge_poly hx (PolyT.div hk (vertices_poly hx)) (PolyT.mod hk (vertices_poly hx)))
@[fun_prop] theorem widths_poly {n r : A → ℕ} {m : A → ℕ → Bool} (hn : PolyT n) (hr : Unary r)
    (hm : PolyT fun p : A × ℕ => m p.1 p.2) :
    PolyT fun i => widths (n i) (r i) (m i) := by unfold widths; fun_prop
@[fun_prop] theorem chunk_poly {ws : A → List ℕ} {w : A → Word} {k : A → ℕ}
    (hs : PolyT ws) (hw : PolyT w) (hk : PolyT k) : PolyT fun i => chunk (ws i) (w i) (k i) := by
  unfold chunk; fun_prop
@[fun_prop] theorem valid_poly {n : A → ℕ} {ws : A → List ℕ} {w : A → Word}
    (hn : PolyT n) (hs : PolyT ws) (hw : PolyT w) : PolyT fun i => valid (n i) (ws i) (w i) := by
  unfold valid; fun_prop
@[fun_prop] theorem read_poly {n k : A → ℕ} {ws : A → List ℕ} {w : A → Word}
    (hn : PolyT n) (hs : PolyT ws) (hw : PolyT w) (hk : PolyT k) :
    PolyT fun i => readDigit (n i) (ws i) (w i) (k i) := by unfold readDigit; fun_prop
@[fun_prop] theorem node_poly {x : A → Word} {g G : A → ℕ} (hx : PolyT x) (hg : PolyT g) (hG : PolyT G) :
    PolyT fun i => node (x i) (g i) (G i) := by unfold node; fun_prop
@[fun_prop] theorem link_poly {x : A → Word} {g G H : A → ℕ} (hx : PolyT x) (hg : PolyT g) (hG : PolyT G) (hH : PolyT H) :
    PolyT fun i => link (x i) (g i) (G i) (H i) := by unfold link; fun_prop
@[fun_prop] theorem at_poly {x z : A → Word} {g G a : A → ℕ} (hx : PolyT x) (hg : PolyT g) (hG : PolyT G)
    (hz : PolyT z) (ha : PolyT a) : PolyT fun i => stateAt (x i) (g i) (G i) (z i) (a i) := by
  unfold stateAt; fun_prop
@[fun_prop] theorem pp_poly {x : A → Word} {f : A → ℕ → ℕ → ℤ} (hx : PolyT x)
    (hf : PolyT fun p : (A × ℕ) × ℕ => f p.1.1 p.1.2 p.2) :
    PolyT fun i => pairsProduct (x i) (f i) := by
  unfold pairsProduct
  apply prodL_polyT (vertices_unary hx)
  exact prodL_polyT (vertices_unary (PolyT.comp (g:=fun p : A × ℕ => p.1) hx (by fun_prop))) hf

@[fun_prop] theorem vertex_poly {x z : A → Word} {g G : A → ℕ} (hx : PolyT x) (hz : PolyT z)
    (hg : PolyT g) (hG : PolyT G) : PolyT fun i => vertexProduct (x i) (g i) (G i) (z i) := by
  unfold vertexProduct
  apply prodL_polyT (vertices_unary hx)
  fun_prop

@[fun_prop] theorem within_poly {x z : A → Word} {g G : A → ℕ} (hx : PolyT x) (hz : PolyT z)
    (hg : PolyT g) (hG : PolyT G) : PolyT fun i => withinProduct (x i) (g i) (G i) (z i) := by
  unfold withinProduct
  apply pp_poly hx
  fun_prop

@[fun_prop] theorem across_poly {x : A → Word} {a b u v : A → ℕ} (hx : PolyT x) (ha : PolyT a)
    (hb : PolyT b) (hu : PolyT u) (hv : PolyT v) :
    PolyT fun i => across (x i) (a i) (b i) (u i) (v i) := by unfold across; fun_prop
@[fun_prop] theorem half_poly {x : A → Word} {a b u v : A → ℕ} (hx : PolyT x) (ha : PolyT a)
    (hb : PolyT b) (hu : PolyT u) (hv : PolyT v) :
    PolyT fun i => half (x i) (a i) (b i) (u i) (v i) := by unfold half; fun_prop
@[fun_prop] theorem psi_poly {x z t : A → Word} {g G H : A → ℕ} (hx : PolyT x) (hz : PolyT z)
    (ht : PolyT t) (hg : PolyT g) (hG : PolyT G) (hH : PolyT H) :
    PolyT fun i => psi (x i) (g i) (G i) (H i) (z i) (t i) := by
  unfold psi; apply pp_poly hx; fun_prop
@[fun_prop] theorem label_poly {x t : A → Word} {g G H a b : A → ℕ} (hx : PolyT x)
    (ht : PolyT t) (hg : PolyT g) (hG : PolyT G) (hH : PolyT H) (ha : PolyT a) (hb : PolyT b) :
    PolyT fun i => labelAt (x i) (g i) (G i) (H i) (t i) (a i) (b i) := by
  unfold labelAt; apply read_poly <;> fun_prop
@[fun_prop] theorem side_poly {x z t : A → Word} {g G H : A → ℕ} (hx : PolyT x) (hz : PolyT z)
    (ht : PolyT t) (hg : PolyT g) (hG : PolyT G) (hH : PolyT H) :
    PolyT fun i => side (x i) (g i) (G i) (H i) (z i) (t i) := by
  unfold side; apply PolyT.ite' <;> first | (apply pp_poly hx; fun_prop) | fun_prop

theorem answer_poly : PolyT fun p : (Word × ℕ) × NetQuery => answer p.1.1 p.1.2 p.2 := by
  unfold answer
  apply PolyT.sumElim
  · fun_prop
  · fun_prop
  · apply PolyT.sumElim
    · fun_prop
    · fun_prop
    · apply PolyT.sumElim <;> fun_prop

end WeightedCSP.Reader
