import Raw
import Prepare

set_option maxHeartbeats 1000000

namespace WeightedCSP.Raw

open Groundwork Groundwork.Prog PaddedDescent.F Serial Input Factors Encode

def mask (x : Word) (a b : ℕ) := (List.range (field x)).any fun j =>
  left x j == min a b && right x j == max a b

def mergedWeight (x : Word) (a b u t : ℕ) := prodL (field x) fun j =>
  if left x j = a ∧ right x j = b then weight x j u t else 1

def build (v n w : ℕ) (graph : ℕ → ℕ → Bool) (table : ℕ→ℕ→ℕ→ℕ→ℤ) : Word :=
  let edges := (List.range (v^2)).map fun i => graph (i/v) (i%v)
  let locals := (List.range (v*n)).map fun i => table (i/n) (i/n) (i%n) (i%n)
  let pairs := (List.range (v*v*n*n)).map fun i => table (i/n/n/v) (i/n/n%v) (i/n%n) (i%n)
  header v (header n (header (w+1) (edges ++ (locals++pairs).flatMap (packet (w+1)))))

def preprocess (x : Word) :=
  let y := tail x
  build (vertices y) (domain y) (precision y * field x) (mask x) (mergedWeight x)

variable {v n m : ℕ} (F : Tables v n m)

theorem mask_read (w : ℕ) (a b : Fin v) : mask (encode F w) a b = occupied F a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [mask,List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq,occupied,decide_eq_true_eq,
    show field (encode F w)=m by simp [encode]]
  constructor
  · rintro ⟨j,hj,hlo,hhi⟩
    let i : Fin m := ⟨j,hj⟩
    exact ⟨i,Prod.ext (Fin.ext ((left_read F w i).symm.trans hlo)) (Fin.ext ((right_read F w i).symm.trans hhi))⟩
  · rintro ⟨i,eq⟩
    exact ⟨i.val,i.isLt,(left_read F w i).trans (congrArg (fun p : Fin v × Fin v => p.1.val) eq),
      (right_read F w i).trans (congrArg (fun p : Fin v × Fin v => p.2.val) eq)⟩

theorem weight_merged {w : ℕ} (hw : Factors.BitsLE F w) (a b : Fin v) (u t : Fin n) :
    mergedWeight (encode F w) a b u t = cell F a b u t := by
  simp only [mergedWeight,prodL_eq,show field (encode F w) = m by simp [encode]]
  rw [←Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro j _
  rw [left_read F w j,right_read F w j,weight_read F hw j u t]
  simp only [Prod.mk.injEq,Fin.ext_iff]

/-- Pointwise correctness of row-major output is independent of the particular
algorithm for assembling a local table. -/
theorem build_eq (I : Instance v n) (w : ℕ) (f : ℕ→ℕ→Bool) (b : ℕ→ℕ→ℕ→ℕ→ℤ)
    (hf : ∀ a t : Fin v, f a t=I.adjacent a t)
    (hu : ∀ (a : Fin v) (u : Fin n), b a a u u=I.unary a u)
    (hb : ∀ (a a' : Fin v) (u t : Fin n), b a a' u t=I.table a a' u t) :
    build v n w f b = word I w := by
  unfold build word wrap records
  simp only [Prepare.map_range]
  have geq : (fun i : Fin (v^2) => f (i.val/v) (i.val%v)) = graph I := by
    funext i
    let j : Fin (v*v) := Fin.cast (by ring) i
    exact hf (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  have ueq : (fun i : Fin (v*n) => b (i.val/n) (i.val/n) (i.val%n) (i.val%n)) = unaryRow I := by
    funext i
    exact hu (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  have beq : (fun i : Fin (v*v*n*n) => b (i.val/n/n/v) (i.val/n/n%v) (i.val/n%n) (i.val%n))=binaryRow I := by
    funext i
    let it := finProdFinEquiv.symm i
    let iu := finProdFinEquiv.symm it.1
    let ab := finProdFinEquiv.symm iu.1
    exact hb ab.1 ab.2 iu.2 it.2
  rw [geq,ueq,beq]

theorem preprocess_encode {w : ℕ} (hw : Factors.BitsLE F w) :
    preprocess (encode F w) = word (normalize F) (width v w*m) := by
  unfold preprocess
  simp only [show tail (encode F w)=wrap v n (width v w) (fun _ => false) (rows F) by simp [encode],
    v_wrap,n_wrap,w_wrap,show field (encode F w)=m by simp [encode]]
  exact build_eq _ _ _ _ (mask_read F w) (fun a u => weight_merged F hw a a u u) (weight_merged F hw)

variable {A : Type} [Enc A]
@[fun_prop] theorem entry_poly {x : A→Word} {j k : A→ℕ} (hx : PolyT x) (hj : PolyT j) (hk : PolyT k) :
    PolyT fun i => entry (x i) (j i) (k i) := by unfold entry; fun_prop
@[fun_prop] theorem left_poly {x : A→Word} {j : A→ℕ} (hx : PolyT x) (hj : PolyT j) :
    PolyT fun i => left (x i) (j i) := by unfold left; fun_prop
@[fun_prop] theorem right_poly {x : A→Word} {j : A→ℕ} (hx : PolyT x) (hj : PolyT j) :
    PolyT fun i => right (x i) (j i) := by unfold right; fun_prop
@[fun_prop] theorem weight_poly {x : A→Word} {j u t : A→ℕ} (hx : PolyT x) (hj : PolyT j)
    (hu : PolyT u) (ht : PolyT t) : PolyT fun i => weight (x i) (j i) (u i) (t i) :=
  entry_poly hx hj (((PolyT.const 2).add (hu.mul (domain_poly (tail_poly hx)))).add ht)
@[fun_prop] theorem mask_poly {x : A→Word} {a b : A→ℕ} (hx : PolyT x) (ha : PolyT a) (hb : PolyT b) :
    PolyT fun i => mask (x i) (a i) (b i) := by unfold mask; fun_prop
@[fun_prop] theorem merged_poly {x : A→Word} {a b u t : A→ℕ} (hx : PolyT x) (ha : PolyT a)
    (hb : PolyT b) (hu : PolyT u) (ht : PolyT t) :
    PolyT fun i => mergedWeight (x i) (a i) (b i) (u i) (t i) := by
  unfold mergedWeight
  apply prodL_polyT (field_unary hx)
  have hx' := PolyT.comp (g:=fun p : A × ℕ => p.1) hx PolyT.id'.fst
  have hl := left_poly hx' PolyT.id'.snd
  have hr := right_poly hx' PolyT.id'.snd
  apply PolyT.ite' (by fun_prop) (weight_poly hx' PolyT.id'.snd (hu.comp PolyT.id'.fst) (ht.comp PolyT.id'.fst)) (PolyT.const 1)

@[fun_prop] theorem header_poly {n : A→ℕ} {r : A→Word} (hn : Unary n) (hr : PolyT r) :
    PolyT fun i => header (n i) (r i) := by
  have heq (i : A) : List.replicate (n i) true = (List.replicate (n i) ()).map (fun _ => true) := by simp
  simp only [header,heq]; exact PolyT.append (PolyT.map (PolyT.const true) hn) (by fun_prop)
@[fun_prop] theorem packet_poly {w : A→ℕ} {z : A→ℤ} (hw : Unary w) (hz : PolyT z) :
    PolyT fun i => packet (w i) (z i) := by unfold packet; fun_prop

theorem preprocess_poly : PolyT preprocess := by
  unfold preprocess build
  have hx := (PolyT.id' (α:=Word))
  have vr := vertices_unary (tail_poly hx)
  have nr := domain_unary (tail_poly hx)
  have prec := ((prec_unary (tail_poly hx)).mul (field_unary hx)).add (Unary.const 1)
  apply header_poly vr
  apply header_poly nr
  apply header_poly prec
  apply PolyT.append
  · apply PolyT.map _ (PolyT.range (unary_pow_const vr 2))
    exact mask_poly PolyT.id'.fst (PolyT.div PolyT.id'.snd (vr.poly.comp PolyT.id'.fst)) (PolyT.mod PolyT.id'.snd (vr.poly.comp PolyT.id'.fst))
  · apply PolyT.flatMap
    · apply packet_poly (prec.comp PolyT.id'.fst) PolyT.id'.snd
    · apply PolyT.append
      · apply PolyT.map _ (PolyT.range (vr.mul nr))
        have nn := nr.poly.comp (PolyT.id' (α:=Word × ℕ)).fst
        exact merged_poly PolyT.id'.fst (PolyT.div PolyT.id'.snd nn) (PolyT.div PolyT.id'.snd nn) (PolyT.mod PolyT.id'.snd nn) (PolyT.mod PolyT.id'.snd nn)
      · apply PolyT.map _ (PolyT.range (((vr.mul vr).mul nr).mul nr))
        have nn := nr.poly.comp (PolyT.id' (α:=Word × ℕ)).fst
        have vv := vr.poly.comp (PolyT.id' (α:=Word × ℕ)).fst
        have i1 := PolyT.div (PolyT.id' (α:=Word × ℕ)).snd nn
        have i2 := PolyT.div i1 nn
        exact merged_poly PolyT.id'.fst (PolyT.div i2 vv) (PolyT.mod i2 vv) (PolyT.mod i1 nn) (PolyT.mod PolyT.id'.snd nn)

end WeightedCSP.Raw
