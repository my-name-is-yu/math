import FiveBlockGeometry
import FiveBlockCoordinates

/-! Semantic interface to the transverse finite calculation. -/
namespace FiveBlockChart
open BooleanShadows FiveBlock FiveBlockCoordinates
open FiveBlockGeometry (independent inPlane isotropic determinant dot)

private theorem fb_add : ∀ a b : Bool, fieldBit (a ^^ b) = fieldBit a + fieldBit b := by decide
private theorem fb_mul : ∀ a b : Bool, fieldBit (a && b) = fieldBit a * fieldBit b := by decide
private theorem dot_table (u x : V) : (∑ i, point u i * point x i) = fieldBit (dot u x) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, point, dot, fb_add, fb_mul,
     BitVec.getLsbD_and]
  ring_nf
  rfl

private theorem chart_point_xor (x y : V) : point (x ^^^ y) = point x + point y := by
  funext i
  simp only [point, Pi.add_apply, BitVec.getLsbD_xor, fb_add]

private theorem h_target : ∀ n : Fin 64, ∀ i : Fin 5, H i (point (.ofFin n)) =
    fieldBit ((FiveBlockGeometry.target (.ofFin n)).getLsbD i.val) := by decide

private theorem polar_table (x y : V) (h : isotropic x y = true) (i : Fin 5) :
    H i (point x + point y) = H i (point x) + H i (point y) := by
  have eq := (Bool.and_eq_true_iff.mp h).2
  simp only [beq_iff_eq] at eq
  have eq' := congrArg (fun t : BitVec 5 => t.getLsbD i.val) eq
  have base : FiveBlockGeometry.target 0 = 0 := by decide
  simp only [BitVec.getLsbD_xor,base,BitVec.getLsbD_zero,Bool.xor_false] at eq'
  have hh (b : V) : H i (point b) = fieldBit ((FiveBlockGeometry.target b).getLsbD i.val) :=
    h_target b.toFin i
  rw [←chart_point_xor, hh,hh,hh]
  have comb : ∀ a b c : Bool, (a ^^ b ^^ c) = false →
      fieldBit c = fieldBit a + fieldBit b := by decide
  exact comb _ _ _ (by simpa using eq')

private theorem det_table : ∀ a b c d : Bool, ((a && b) ^^ (c && d)) = true →
    fieldBit a * fieldBit b + fieldBit c * fieldBit d = 1 := by decide

private theorem code_independent (s t : B →ₗ[F] F) (hs : s ≠ 0) (ht : t ≠ 0) (hn : s ≠ t) :
    independent (code s) (code t) = true := by
  have sz : code s ≠ 0 := fun e => hs ((dual_code s).symm.trans ((congrArg dual e).trans dual_zero))
  have tz : code t ≠ 0 := fun e => ht ((dual_code t).symm.trans ((congrArg dual e).trans dual_zero))
  have ne : code s ≠ code t := fun e => hn (by simpa [dual_code] using congrArg dual e)
  simpa only [independent, Bool.and_eq_true, bne_iff_ne] using And.intro (And.intro sz tz) ne

private theorem member {u : V} {s t : B →ₗ[F] F} (h : inPlane u (code s) (code t) = true) :
    dual u = s ∨ dual u = t ∨ dual u = s + t := by
  simp [inPlane,or_assoc] at h
  rcases h with h | h | h <;> rw [h] <;> simp [dual_xor,dual_code]

/-- For any two distinct two-dimensional factor planes, choose an actual
linear form in each. Their evaluations on two explicit input vectors have
determinant one and the five outputs have zero polar on those input vectors. -/
theorem transverse (s t r z : B →ₗ[F] F)
    (hs : s ≠ 0) (ht : t ≠ 0) (hst : s ≠ t)
    (hr : r ≠ 0) (hz : z ≠ 0) (hrz : r ≠ z)
    (hd : ¬((r = s ∨ r = t ∨ r = s+t) ∧ (z = s ∨ z = t ∨ z = s+t))) :
    ∃ (x y : B) (u v : B →ₗ[F] F),
      (u = s ∨ u = t ∨ u = s+t) ∧ (v = r ∨ v = z ∨ v = r+z) ∧
      (∀ i, H i (x+y) = H i x + H i y) ∧ u x * v y + u y * v x = 1 := by
  have he : (inPlane (code r) (code s) (code t) &&
      inPlane (code z) (code s) (code t)) = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
    exact hd (by simpa [dual_code] using And.intro (member a) (member b))
  obtain ⟨u,v,x,y,hu,hv,hi,hh⟩ := FiveBlockGeometry.transverse _ _ _ _
    (code_independent s t hs ht hst) (code_independent r z hr hz hrz) he
  refine ⟨point x, point y, dual u, dual v, member hu, member hv, polar_table x y hi, ?_⟩
  simp only [dual_eval, dot_table]
  exact det_table _ _ _ _ hh

#print axioms transverse
end FiveBlockChart
