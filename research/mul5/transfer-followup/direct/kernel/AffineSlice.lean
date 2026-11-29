import Mathlib.LinearAlgebra.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-! Graph restriction eliminating two Boolean affine products and every output
whose four values on the chosen plane have even parity. -/
namespace AffineSlice

abbrev F := ZMod 2
abbrev Plane := F × F

variable {X Y Z : Type*} [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

/-- An affine function, with its linear part and its value at the origin. -/
structure Wire (X Y : Type*) [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] where
  lin : X →ₗ[F] Y
  off : Y

namespace Wire

def eval (a : Wire X Y) (x : X) := a.lin x + a.off

def comp (b : Wire Y Z) (a : Wire X Y) : Wire X Z :=
  ⟨b.lin.comp a.lin, b.lin a.off + b.off⟩

@[simp] theorem eval_comp (b : Wire Y Z) (a : Wire X Y) (x : X) :
    (b.comp a).eval x = b.eval (a.eval x) := by simp [eval, comp, add_assoc]

def graph (b : Wire X Y) : Wire X (X × Y) := ⟨LinearMap.id.prod b.lin, (0, b.off)⟩

@[simp] theorem eval_graph (b : Wire X Y) (x : X) : (graph b).eval x = (x, b.eval x) := by
  ext <;> simp [graph, eval]

end Wire

inductive Select | left | right | sum

def select (i : Select) (a b : Wire X F) : Wire X F :=
  match i with
  | .left => a
  | .right => b
  | .sum => ⟨a.lin + b.lin, a.off + b.off⟩

/-- If the selected input or the XOR of both inputs vanishes, their AND is affine. -/
theorem product_after_zero (i : Select) (a b : Wire X F) (s : Wire Y X)
    (h : ∀ y, (select i a b).eval (s.eval y) = 0) :
    ∃ w : Wire Y F, ∀ y, w.eval y = a.eval (s.eval y) * b.eval (s.eval y) := by
  cases i with
  | left =>
    refine ⟨⟨0,0⟩, fun y => ?_⟩
    simpa [select, Wire.eval] using (congrArg (fun z => z * b.eval (s.eval y)) (h y)).symm
  | right =>
    refine ⟨⟨0,0⟩, fun y => ?_⟩
    simpa [select, Wire.eval] using (congrArg (fun z => a.eval (s.eval y) * z) (h y)).symm
  | sum =>
    refine ⟨a.comp s, fun y => ?_⟩
    have z : a.eval (s.eval y) + b.eval (s.eval y) = 0 := by
      simpa [select, Wire.eval, add_assoc, add_comm, add_left_comm] using h y
    have eq : ∀ u v : F, u+v=0 → u=u*v := by decide
    simpa using eq _ _ z

/-- A function on four points is affine when its four values sum to zero. -/
theorem affine_on_plane (f : Plane → F)
    (h : f (0,0) + f (1,0) + f (0,1) + f (1,1) = 0) :
    ∃ w : Wire Plane F, ∀ z, w.eval z = f z := by
  let a := f (1,0) + f (0,0)
  let b := f (0,1) + f (0,0)
  let L := a • LinearMap.fst F F F + b • LinearMap.snd F F F
  refine ⟨⟨L, f (0,0)⟩, ?_⟩
  rintro ⟨u,v⟩
  have twice : ∀ s k : F, s+k+k=s := by decide
  have corner : ∀ t p q r : F, t+p+q+r=0 → (p+t)+(q+t)+t=r := by decide
  fin_cases u <;> fin_cases v
  all_goals change a*_+b*_+_ = _
  all_goals simp [a, b, twice]
  exact corner _ _ _ _ h

/-- The map from plane coordinates to the chosen linear parts of the two equations. -/
def onPlane (a b : Wire (X × Y) F) (chart : Plane →ₗ[F] Y) : Plane →ₗ[F] Plane :=
  (a.lin.prod b.lin).comp ((LinearMap.inr F X Y).comp chart)

/-- The determinant test is exactly the independence test on the two by two table. -/
theorem bijective_of_det (L : Plane →ₗ[F] Plane)
    (h : (L (1,0)).1 * (L (0,1)).2 + (L (1,0)).2 * (L (0,1)).1 = 1) :
    Function.Bijective L := by
  let p := L (1,0)
  let q := L (0,1)
  have coord (z : Plane) : L z = (z.1*p.1+z.2*q.1, z.1*p.2+z.2*q.2) := by
    have split : z = z.1 • (1,0) + z.2 • ((0,1) : Plane) := by ext <;> simp
    calc L z = L (z.1 • (1,0) + z.2 • (0,1)) := congrArg L split
         _ = _ := by rw [map_add, map_smul, map_smul]; rfl
  have table : ∀ p q : Plane, p.1*q.2 + p.2*q.1 = 1 →
      Function.Bijective (fun z : Plane => (z.1*p.1+z.2*q.1, z.1*p.2+z.2*q.2)) := by decide
  exact (funext coord) ▸ table p q h

/-- Solve the two chosen affine equations on the plane, uniformly over all outer inputs. -/
theorem solve_plane (a b : Wire (X × Y) F) (chart : Plane →ₗ[F] Y)
    (hinv : Function.Bijective (onPlane a b chart)) :
    ∃ c : Wire X Plane, ∀ x,
      a.eval (x, chart (c.eval x)) = 0 ∧ b.eval (x, chart (c.eval x)) = 0 := by
  let M := a.lin.prod b.lin
  let U := M.comp (LinearMap.inl F X Y)
  let E := LinearEquiv.ofBijective (onPlane a b chart) hinv
  let t : Plane := (a.off,b.off)
  let c : Wire X Plane := ⟨-E.symm.toLinearMap.comp U, -E.symm t⟩
  refine ⟨c, fun x => ?_⟩
  have hv : E (c.eval x) = -(U x + t) := by
    change E (-(E.symm (U x)) + -(E.symm t)) = _
    simp [add_comm]
  have addparts : (x, chart (c.eval x)) = (x,0) + (0,chart (c.eval x)) := by simp
  have whole : M (x,chart (c.eval x)) + t = 0 := by
    rw [addparts, map_add]
    change U x + E (c.eval x) + t = 0
    rw [hv]
    simp [add_comm, add_left_comm, add_assoc]
  exact ⟨congrArg Prod.fst whole, congrArg Prod.snd whole⟩

/-- The plane parity predicates and determinant supply an affine graph that kills
both product shadows and all output shadows simultaneously. -/
theorem graph_eliminates {I : Type*} (H : I → Y → F)
    (a₁ b₁ a₂ b₂ : Wire (X × Y) F) (i j : Select) (chart : Plane →ₗ[F] Y)
    (hiso : ∀ k, H k (chart (0,0)) + H k (chart (1,0))
      + H k (chart (0,1)) + H k (chart (1,1)) = 0)
    (hdet : let L := onPlane (select i a₁ b₁) (select j a₂ b₂) chart
            (L (1,0)).1 * (L (0,1)).2 + (L (1,0)).2 * (L (0,1)).1 = 1) :
    ∃ B : Wire X Y,
      (∀ k, ∃ w : Wire X F, ∀ x, w.eval x = H k (B.eval x)) ∧
      (∃ w : Wire X F, ∀ x, w.eval x = a₁.eval (x,B.eval x) * b₁.eval (x,B.eval x)) ∧
      (∃ w : Wire X F, ∀ x, w.eval x = a₂.eval (x,B.eval x) * b₂.eval (x,B.eval x)) := by
  obtain ⟨c, hc⟩ := solve_plane (select i a₁ b₁) (select j a₂ b₂) chart (bijective_of_det _ hdet)
  let B : Wire X Y := (Wire.mk chart 0).comp c
  have hB (x : X) : B.eval x = chart (c.eval x) := by
    change ((Wire.mk chart 0).comp c).eval x = _
    rw [Wire.eval_comp]
    exact add_zero _
  refine ⟨B, ?_, ?_, ?_⟩
  · intro k
    obtain ⟨w,hw⟩ := affine_on_plane (H k ∘ chart) (hiso k)
    exact ⟨w.comp c, fun x => by rw [Wire.eval_comp, hB, hw]; rfl⟩
  · simpa using product_after_zero i a₁ b₁ (Wire.graph B)
        (fun x => by simpa [hB] using (hc x).1)
  · simpa using product_after_zero j a₂ b₂ (Wire.graph B)
        (fun x => by simpa [hB] using (hc x).2)

/-- The linear chart (s,t) ↦ s•x+t•y. -/
def chart (x y : Y) : Plane →ₗ[F] Y :=
  (LinearMap.toSpanSingleton F Y x).coprod (LinearMap.toSpanSingleton F Y y)

@[simp] theorem chart_apply (x y : Y) (s t : F) :
    chart x y (s,t) = s • x + t • y := rfl

/-- Restriction of a full wire's linear part to the last block. -/
def onY (w : Wire (X × Y) F) : Y →ₗ[F] F := w.lin.comp (LinearMap.inr F X Y)

private theorem choose_wire (a b : Wire (X × Y) F) (u : Y →ₗ[F] F)
    (h : u=onY a ∨ u=onY b ∨ u=onY a+onY b) :
    ∃ i : Select, onY (select i a b) = u := by
  rcases h with rfl | rfl | rfl
  · exact ⟨.left, rfl⟩
  · exact ⟨.right, rfl⟩
  · exact ⟨.sum, rfl⟩

/-- Version accepting exactly the two plane vectors and two dual selectors
certified by the six-variable finite geometry. -/
theorem graph_eliminates_pair {I : Type*} (H : I → Y → F)
    (a₁ b₁ a₂ b₂ : Wire (X × Y) F) (x y : Y) (u v : Y →ₗ[F] F)
    (hu : u=onY a₁ ∨ u=onY b₁ ∨ u=onY a₁+onY b₁)
    (hv : v=onY a₂ ∨ v=onY b₂ ∨ v=onY a₂+onY b₂)
    (hzero : ∀ k, H k 0 = 0) (hiso : ∀ k, H k (x+y) = H k x + H k y)
    (hdet : u x * v y + u y * v x = 1) :
    ∃ B : Wire X Y,
      (∀ k, ∃ w : Wire X F, ∀ t, w.eval t = H k (B.eval t)) ∧
      (∃ w : Wire X F, ∀ t, w.eval t = a₁.eval (t,B.eval t) * b₁.eval (t,B.eval t)) ∧
      (∃ w : Wire X F, ∀ t, w.eval t = a₂.eval (t,B.eval t) * b₂.eval (t,B.eval t)) := by
  obtain ⟨i,hi⟩ := choose_wire a₁ b₁ u hu
  obtain ⟨j,hj⟩ := choose_wire a₂ b₂ v hv
  apply graph_eliminates H a₁ b₁ a₂ b₂ i j (chart x y)
  · intro k
    have twice : ∀ p : F, p+p=0 := by decide
    rw [chart_apply, chart_apply, chart_apply, chart_apply]
    simp [hzero, hiso, twice]
  · change (onY (select i a₁ b₁)) (chart x y (1,0)) *
             (onY (select j a₂ b₂)) (chart x y (0,1)) +
             (onY (select j a₂ b₂)) (chart x y (1,0)) *
             (onY (select i a₁ b₁)) (chart x y (0,1)) = 1
    simpa [hi, hj, mul_comm] using hdet

end AffineSlice
