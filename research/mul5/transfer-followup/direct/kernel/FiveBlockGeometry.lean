import Std

/-! Common isotropic planes for the five-output transfer-gap map.
    A six-bit word encodes either a vector or a covector in the fixed coordinates. -/
namespace FiveBlockGeometry

abbrev V := BitVec 6

def target (x : V) : BitVec 5 :=
  let a := x.getLsbD 0
  let b := x.getLsbD 1
  let c := x.getLsbD 2
  let d := x.getLsbD 3
  let e := x.getLsbD 4
  let f := x.getLsbD 5
  let u := a && b
  let v := c && d
  let w := (a ^^ d) && (b ^^ c)
  let p := u ^^ v ^^ e
  let q := v ^^ w ^^ f
  let h := p && q
  let r := h ^^ ((p ^^ a) && (q ^^ d))
  let t := h ^^ ((p ^^ b) && (q ^^ c))
  BitVec.ofBool t ++ BitVec.ofBool r ++ BitVec.ofBool w ++ BitVec.ofBool v ++ BitVec.ofBool u

def dot (v x : V) : Bool :=
  let w := v &&& x
  w.getLsbD 0 ^^ w.getLsbD 1 ^^ w.getLsbD 2 ^^ w.getLsbD 3 ^^ w.getLsbD 4 ^^ w.getLsbD 5

def determinant (u v x y : V) : Bool :=
  (dot u x && dot v y) ^^ (dot u y && dot v x)

def independent (u v : V) : Bool := u != 0 && v != 0 && u != v

def inPlane (z u v : V) : Bool := z == u || z == v || z == (u ^^^ v)

def isotropic (x y : V) : Bool :=
  independent x y && (target x ^^^ target y ^^^ target (x ^^^ y) ^^^ target 0 == 0)

private def excepted (u v : V) : Bool :=
  (inPlane u 1 2 && inPlane v 1 2) ||
  (inPlane u 4 8 && inPlane v 4 8) ||
  (inPlane u 6 9 && inPlane v 6 9)

private def admissible (u v : V) : Bool := independent u v && !excepted u v

/-- Nine common isotropic two-planes suffice for all admissible pairs. -/
private def charts : List (V × V) :=
  [(1,16), (2,36), (8,32), (3,28), (9,48), (4,18), (24,41), (2,16), (4,32)]

private theorem charts_isotropic : charts.all (fun p => isotropic p.1 p.2) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem chart_cover :
    ∀ u v : V, admissible u v = true →
      charts.any (fun p => determinant u v p.1 p.2) = true := by decide

private def choices (a b : V) := [a, b, a ^^^ b]

private def exceptionalDir (u : V) : Bool := inPlane u 1 2 || inPlane u 4 8 || inPlane u 6 9

private def exceptionalWord (i : Fin 9) : V :=
  #v[1, 2, 3, 4, 8, 12, 6, 9, 15][i]

private theorem exceptional_lookup :
    ∀ u : V, exceptionalDir u = true →
      (List.finRange 9).any (fun i => exceptionalWord i == u) = true := by decide

private theorem exceptional_index (u : V) (h : exceptionalDir u = true) :
    ∃ i : Fin 9, exceptionalWord i = u := by
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp (exceptional_lookup u h)
  exact ⟨i, beq_iff_eq.mp hi⟩

private theorem outside_good :
    ∀ u v : V, exceptionalDir u = false → independent u v = true → admissible u v = true := by decide

private theorem admissible_symm : ∀ u v : V, admissible u v = admissible v u := by decide

private def hit (a b c d : V) : Bool :=
  (choices a b).any (fun u => (choices c d).any (fun v => admissible u v))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem inner_choose :
    ∀ i j k l : Fin 9,
      let a := exceptionalWord i
      let b := exceptionalWord j
      let c := exceptionalWord k
      let d := exceptionalWord l
      independent a b = true → independent c d = true →
      (inPlane c a b && inPlane d a b) = false → hit a b c d = true := by decide

private theorem choose_other (u c d : V) (hu : exceptionalDir u = false)
    (hz : u ≠ 0) (hcp : independent c d = true) :
    ∃ v ∈ choices c d, admissible u v = true := by
  simp [independent] at hcp
  by_cases h : u = c
  · exact ⟨d, by simp [choices], outside_good _ _ hu (by simp [independent, h, hcp.1.1, hcp.1.2, hcp.2])⟩
  · exact ⟨c, by simp [choices], outside_good _ _ hu (by
      simp [independent, hcp.1.1, h]
      exact hz)⟩

private theorem choose_left (a b c d u : V) (hu : u ∈ choices a b)
    (he : exceptionalDir u = false) (hz : u ≠ 0) (hq : independent c d = true) :
    hit a b c d = true := by
  obtain ⟨v,hv,h⟩ := choose_other u c d he hz hq
  exact List.any_eq_true.mpr ⟨u,hu, List.any_eq_true.mpr ⟨v,hv,h⟩⟩

private theorem choose_right (a b c d v : V) (hv : v ∈ choices c d)
    (he : exceptionalDir v = false) (hz : v ≠ 0) (hp : independent a b = true) :
    hit a b c d = true := by
  obtain ⟨u,hu,h⟩ := choose_other v a b he hz hp
  exact List.any_eq_true.mpr ⟨u,hu, List.any_eq_true.mpr ⟨v,hv,(admissible_symm u v).trans h⟩⟩

private theorem choose_pair (a b c d : V)
    (hp : independent a b = true) (hq : independent c d = true)
    (hd : (inPlane c a b && inPlane d a b) = false) :
    hit a b c d = true := by
  have hpn := hp
  have hqn := hq
  simp [independent] at hpn hqn
  cases ha : exceptionalDir a with
  | false => exact choose_left _ _ _ _ a (by simp [choices]) ha hpn.1.1 hq
  | true =>
    cases hb : exceptionalDir b with
    | false => exact choose_left _ _ _ _ b (by simp [choices]) hb hpn.1.2 hq
    | true =>
      cases hc : exceptionalDir c with
      | false => exact choose_right _ _ _ _ c (by simp [choices]) hc hqn.1.1 hp
      | true =>
        cases hd' : exceptionalDir d with
        | false => exact choose_right _ _ _ _ d (by simp [choices]) hd' hqn.1.2 hp
        | true =>
          obtain ⟨i, rfl⟩ := exceptional_index a ha
          obtain ⟨j, rfl⟩ := exceptional_index b hb
          obtain ⟨k, rfl⟩ := exceptional_index c hc
          obtain ⟨l, rfl⟩ := exceptional_index d hd'
          exact inner_choose i j k l hp hq hd

/-- Two distinct factor planes have transverse selected covectors on a common
    isotropic input plane. All fields give the actual factors and input directions. -/
theorem transverse (a b c d : V)
    (hp : independent a b = true) (hq : independent c d = true)
    (hd : (inPlane c a b && inPlane d a b) = false) :
    ∃ u v x y : V, inPlane u a b = true ∧ inPlane v c d = true ∧
      isotropic x y = true ∧ determinant u v x y = true := by
  obtain ⟨u, hu, row⟩ := List.any_eq_true.mp (choose_pair a b c d hp hq hd)
  obtain ⟨v, hv, h⟩ := List.any_eq_true.mp row
  obtain ⟨⟨x,y⟩, hc, hit⟩ := List.any_eq_true.mp (chart_cover u v h)
  have same {z p q : V} (hz : z ∈ choices p q) : inPlane z p q = true := by
    simpa [inPlane, choices, or_assoc] using hz
  exact ⟨u, v, x, y, same hu, same hv, List.all_eq_true.mp charts_isotropic (x,y) hc, hit⟩

#print axioms transverse
end FiveBlockGeometry
