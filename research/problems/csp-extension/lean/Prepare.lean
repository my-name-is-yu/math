import Upstream
import Reader
import Envelope
import ToTuring.Poly.Basic

set_option maxHeartbeats 1200000

namespace WeightedCSP.Prepare

open Groundwork Groundwork.Prog PaddedDescent.F Eight.SecNetworks QueryMachines ExplicitCost Printed
open Wires Input Reader Access
open GeneralPieces.PartA GeneralPieces.PartAUse Levels.Gen

/-- A finite lower threshold handles the initialization of the recursion.
It pads only numerical bounds; the set of assignments still has v variables. -/
def volume (threshold : ℕ) (x : Word) := max threshold (vertices x)

def metadata (d threshold : ℕ) (x : Word) (K : ℕ) : GroupingInput :=
  let g := 3*K^8
  let V := volume threshold x
  let P := stateWidth V (domain x) d g
  let B := valueWidth V (precision x) g
  (((1:ℕ),2*K), (unary K,unary g), (unary P,unary B),
    (List.range g).map (fun a => unary ((node x g a).sum)),
    (List.range g).map (fun a => (List.range g).map fun b =>
      if a = b then [] else unary ((link x g (min a b) (max a b)).sum)))

theorem map_range (k : ℕ) {T : Type} (f : ℕ → T) :
    (List.range k).map f = List.ofFn fun i : Fin k => f i := by
  apply List.ext_getElem
  · simp
  · intro i h h'; simp

theorem metadata_eq (d threshold : ℕ) (x : Word) [NeZero (domain x)] (K : ℕ) (hg : 0<3*K^8) :
    metadata d threshold x K =
      groupingInput 1 (2*K) K (net x hg) (stateWidth (volume threshold x) (domain x) d (3*K^8))
        (valueWidth (volume threshold x) (precision x) (3*K^8)) := by
  simp only [metadata,groupingInput,dataInput,netInput,node,link,sum_widths,map_range]
  congr 1
  -- Fin's order agrees with the order on the printed vertex numbers.
  simp [net,emit,naming,nodeLen,linkLen, Fin.ext_iff]

variable {A : Type} [Enc A]

@[fun_prop] theorem volume_unary (threshold : ℕ) {x : A → Word} (hx : PolyT x) :
    Unary fun i => volume threshold (x i) :=
  ((Unary.const threshold).add (vertices_unary hx)).of_le (by unfold volume; fun_prop)
    (fun _ => by unfold volume; omega)

@[fun_prop] theorem slots_unary {v g : A → ℕ} (hv : Unary v) (hg : PolyT g) :
    Unary fun i => slots (v i) (g i) :=
  (hv.add (Unary.const 1)).of_le (by have := hv.poly; unfold slots; fun_prop)
    (fun i => Nat.add_le_add_right (Nat.div_le_self _ _) _)

@[fun_prop] theorem state_unary {v n g : A → ℕ} (d : ℕ) (hv : Unary v) (hn : PolyT n) (hg : PolyT g) :
    Unary fun i => stateWidth (v i) (n i) d (g i) :=
  ((Unary.const (d+1)).mul (ClauseBound.ParityChecks.CertLib.clog_unary hn)).mul (slots_unary hv hg)

@[fun_prop] theorem value_unary {v w g : A → ℕ} (hv : Unary v) (hw : Unary w) (hg : PolyT g) :
    Unary fun i => valueWidth (v i) (w i) (g i) :=
  let t := slots_unary hv hg
  (hw.mul (t.add (t.mul t))).add (Unary.const 1)

theorem widths_sum_bound (n r : ℕ) (m : ℕ → Bool) :
    (widths n r m).sum ≤ r*Nat.clog 2 n := by
  rw [sum_widths]
  unfold total
  simpa using (Finset.sum_le_sum (s:=Finset.range r)
    (fun j _ => (show digWidth n (m j) ≤ Nat.clog 2 n by unfold digWidth; split <;> omega)))

@[fun_prop] theorem node_sum_unary {x : A → Word} {g a : A → ℕ} (hx : PolyT x) (hg : PolyT g) (ha : PolyT a) :
    Unary fun i => (node (x i) (g i) (a i)).sum :=
  ((vertices_unary hx).mul (ClauseBound.ParityChecks.CertLib.clog_unary (domain_poly hx))).of_le
    (by fun_prop) (fun _ => widths_sum_bound _ _ _)

@[fun_prop] theorem link_sum_unary {x : A → Word} {g a b : A → ℕ} (hx : PolyT x) (hg : PolyT g)
    (ha : PolyT a) (hb : PolyT b) : Unary fun i => (link (x i) (g i) (a i) (b i)).sum :=
  (((vertices_unary hx).mul (vertices_unary hx)).mul (ClauseBound.ParityChecks.CertLib.clog_unary (domain_poly hx))).of_le
    (by fun_prop) (fun _ => widths_sum_bound _ _ _)

theorem metadata_poly (d threshold : ℕ) {x : A → Word} {K : A → ℕ} (hx : PolyT x) (hK : Unary K) :
    PolyT fun i => metadata d threshold (x i) (K i) := by
  have hk := hK.poly
  have hg := (Unary.const 3).mul (unary_pow_const hK 8)
  have hgp := hg.poly
  let g (i : A) := 3*K i^8
  have hV := volume_unary threshold hx
  have hP : PolyT fun i => unary (stateWidth (volume threshold (x i)) (domain (x i)) d (g i)) :=
    state_unary d hV (domain_poly hx) hgp
  have hB : PolyT fun i => unary (valueWidth (volume threshold (x i)) (precision (x i)) (g i)) :=
    value_unary hV (prec_unary hx) hgp
  have hlen : PolyT fun i => (List.range (g i)).map fun a => unary ((node (x i) (g i) a).sum) :=
    PolyT.map (node_sum_unary (PolyT.comp hx PolyT.id'.fst) (PolyT.comp hgp PolyT.id'.fst) PolyT.id'.snd)
      (PolyT.range hg)
  have hcap : PolyT fun i => (List.range (g i)).map (fun a => (List.range (g i)).map fun b =>
      if a=b then [] else unary ((link (x i) (g i) (min a b) (max a b)).sum)) := by
    apply PolyT.map _ (PolyT.range hg)
    apply PolyT.map _ (PolyT.range (hg.comp PolyT.id'.fst))
    apply PolyT.ite' (by fun_prop) (PolyT.const [])
    exact link_sum_unary (PolyT.comp hx (by fun_prop)) (PolyT.comp hgp (by fun_prop)) (by fun_prop) (by fun_prop)
  change PolyT fun i => (((1:ℕ),2*K i), (unary (K i),unary (g i)), (_, _), _, _)
  exact ((PolyT.const 1).prodMk ((PolyT.const 2).mul hk)).prodMk
    ((hK.prodMk hg).prodMk ((hP.prodMk hB).prodMk (hlen.prodMk hcap)))

noncomputable abbrev halfRate := (1 / Real.sqrt 2)
theorem half_ge : (1/2:ℝ) ≤ halfRate := by
  unfold halfRate
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have h : 0 < Real.sqrt 2 := by positivity
  rw [div_le_div_iff₀ (by norm_num) h]; nlinarith
theorem half_lt : halfRate < 1 := by
  unfold halfRate; rw [div_lt_one (by positivity)]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]

/-- One fixed machine, one polynomial-time selector, and bounds at its selected
level for every input, including v below the starting level of R3. -/
theorem schedule (d : ℕ) :
    ∃ (M : Counted.Counter) (choose : Word → List Unit) (threshold C₀ C₁ A₀ : ℕ),
      M.PolyTimeSteps ∧ PolyT choose ∧ d+1 ≤ threshold ∧
      ∀ x : Word, let V := volume threshold x; let k := (choose x).length
        let g := 3*k^8
        ∃ e : ℝ, 2≤k ∧ k^17≤V ∧ V≤k^171 ∧ 1≤e*(k:ℝ) ∧
          e ≤ A₀ / Real.sqrt (Real.logb 2 ((V:ℝ)+4)) ∧
          ∀ (N : Net g) (P B τ : ℕ), N.Is P B → 1≤τ → Counted.RunsAt M k e C₀ C₁ N P B τ N.value := by
  obtain ⟨c,x₀,C₀,D,Alg,_,_,_,hx,_,machine,sol,levels,hk,_,_⟩ := CountedInstance.theRecursionMeetsTheHypothesis
  obtain ⟨read,hr,hr'⟩ := Counted.index_reader levels hk
  obtain ⟨C₁,hm,run⟩ := Counted.compose machine sol levels.K_two hr hr'
  let base := max (d+1) ((K x₀ 0)^17)
  let sel := Bridge.pickOf (CliqueLevels.levelsUnder x₀) (K x₀ 0)
  let ch (x : Word) := (sel (ClauseBound.TopN.root17 (volume base x))).2.2
  obtain ⟨hp,sp⟩ := Bridge.pickOfFacts _ _ _ _ levels hk
  have hch : PolyT ch := by
    have := ClauseBound.TopN.Cert.root17_polyT (volume_unary base (PolyT.id' (α:=Word)))
    exact (PolyT.comp hp this).snd.snd
  refine ⟨_,ch,base,C₀,C₁,171*(3*x₀+6),hm,hch,le_max_left _ _,?_⟩
  intro x V k g
  let r := ClauseBound.TopN.root17 V
  let l := (sel r).1.length
  obtain ⟨index,good,large⟩ := sp r
  obtain ⟨hrlo,hrhi⟩ := WeightedCSP.root17_spec V
  have hbase : K x₀ 0 ^17 ≤ V := (le_max_right _ _).trans (le_max_left base _)
  have hr₀ : K x₀ 0 ≤ r.length := by
    by_contra! h
    exact (not_le.mpr hrhi) ((Nat.pow_le_pow_left h 17).trans hbase)
  have key : k = K x₀ l := by
    change (sel r).2.2.length = K x₀ l
    change (sel r).2 = _ at index
    rw [index]; exact List.length_replicate
  have lo := (Nat.pow_le_pow_left (good hr₀) 17).trans hrlo
  have hi : V < K x₀ (l+1)^17 := hrhi.trans_le (Nat.pow_le_pow_left large 17)
  have hA := thmRunningTime_a halfRate x₀ half_ge half_lt hx
  have top := add_four_le_pow hA hi
  have hv0 : (0:ℝ) ≤ V := Nat.cast_nonneg _
  have hv4 : (0:ℝ) < (V:ℝ)+4 := by linarith only [hv0]
  have hy : (1:ℝ) ≤ Real.logb 2 ((V:ℝ)+4) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hv4,Real.rpow_one]; linarith only [hv0]
  have vol : (V:ℝ)+4 ≤ (K x₀ l:ℝ)^171 := by exact_mod_cast top
  have eb := e_le_div_rpow hA half_ge half_lt (by norm_num : 1 ≤ 171) hy
    (log_le_of_le_pow hv4 vol)
  rw [show Real.logb 2 (1/halfRate)=1/2 from GeneralPieces.Asymptotic.alpha_half, ← Real.sqrt_eq_rpow] at eb
  have use (k' : ℕ) (eq : k' = K x₀ l) : ∀ (N : Net (3*k'^8)) (P B τ : ℕ),
      N.Is P B → 1≤τ → Counted.RunsAt (groupingData (cliqueMachine (c+2) x₀ Alg) (Counted.indexArg read)) k' (e halfRate x₀ l) C₀ C₁ N P B τ N.value := by
    subst k'; exact fun N P B τ => run l _ N P B τ rfl
  refine ⟨e halfRate x₀ l,?_,?_,?_,?_,eb,use k key⟩
  · rw [key]; exact levels.K_two l
  · rw [key]; exact lo
  · rw [key]; exact (Nat.le_add_right V 4).trans top
  · rw [key]; exact one_le_e_mul_K hA half_ge hx l

end WeightedCSP.Prepare
