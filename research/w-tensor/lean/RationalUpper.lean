import FieldExtension
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace WTensor

private abbrev Vector2 := Bool → ℚ
private abbrev CubicAtom := ℚ × (Fin 3 → Vector2)
private abbrev ProductAtom (m : ℕ) := ℚ × (Fin m → Fin 3 → Vector2)

private def vector2 (a b : ℚ) : Vector2 := fun x => if x then b else a
private def v0 : Vector2 := vector2 1 0
private def v1 : Vector2 := vector2 0 1

private def cube (v : Vector2) : Fin 3 → Vector2 := fun _ => v

private def cubeShift (s : ℚ) : List CubicAtom :=
  [(1 / (2 * s), cube (vector2 1 s)), (-1 / (2 * s), cube (vector2 1 (-s)))]

private def pencilShift (t : ℚ) : List CubicAtom :=
  [(1 / t, ![vector2 1 t, vector2 1 t, v0]), (1, ![v0, v0, vector2 (-1 / t) 1])]

private def pairList {X Y Z : Type*} (xs : List X) (ys : List Y) (make : X → Y → Z) : List Z :=
  xs.flatMap fun x => ys.map (make x)

private def pairProducts (scale : ℚ) (xs ys : List CubicAtom) : List (ProductAtom 2) :=
  pairList xs ys fun (a, x) (b, y) => (scale * a * b, ![x, y])

private def tripleProducts (scale : ℚ) (xs ys zs : List CubicAtom) : List (ProductAtom 3) :=
  pairList (pairProducts 1 xs ys) zs fun (ab, xy) (c, z) =>
    (scale * ab * c, ![xy 0, xy 1, z])

private def squareAtoms : List (ProductAtom 2) :=
  let B : List CubicAtom := [(1, cube v1)]
  pairProducts 1 (cubeShift 1) (cubeShift 1) ++
  pairProducts (-1) B (cubeShift (3 / 5)) ++
  pairProducts (-1) (cubeShift (4 / 5)) B

-- Chen–Friedland, arXiv:1708.08578v2, Equation (17), y = 2 and z = 3.
private def cubeAtoms : List (ProductAtom 3) :=
  let B : List CubicAtom := [(1, ![v1, v1, v0])]
  let A := pencilShift (-1)
  tripleProducts 1 A (pencilShift 1) (pencilShift (-1 / 2)) ++
  tripleProducts 1 B (pencilShift 2) (pencilShift (-2 / 3)) ++
  tripleProducts (1 / 2) (pencilShift (1 / 3)) A B ++
  tripleProducts (-1) (pencilShift 1) B A

private def tableFactor {m r : ℕ} (table : Fin r → ProductAtom m) (weightedMode : WSlot m)
    (s : Fin r) (j : WSlot m) (b : Bool) : ℚ :=
  (if j = weightedMode then (table s).1 else 1) * (table s).2 j.1 j.2 b

private def atomEntry {m : ℕ} (a : ProductAtom m) (p : WSlot m → Bool) : ℚ :=
  a.1 * ∏ j, a.2 j.1 j.2 (p j)

private def cubicEntry (a : CubicAtom) (p : Fin 3 → Bool) : ℚ :=
  a.1 * ∏ j, a.2 j (p j)

private def evaluate {X : Type*} (xs : List X) (test : X → ℚ) : ℚ := (xs.map test).sum

private theorem evaluate_pairs {X Y Z : Type*}
    (xs : List X) (ys : List Y) (make : X → Y → Z) (test : Z → ℚ)
    (f : X → ℚ) (g : Y → ℚ) (scale : ℚ)
    (h : ∀ x y, test (make x y) = scale * f x * g y) :
    evaluate (pairList xs ys make) test = scale * evaluate xs f * evaluate ys g := by
  induction xs with
  | nil => simp [pairList, evaluate]
  | cons x xs ih =>
    change evaluate (ys.map (make x) ++ pairList xs ys make) test = _
    simp only [evaluate, List.map_append, List.sum_append, List.map_map, List.map_cons, List.sum_cons]
    have hh : test ∘ make x = fun y => (scale * f x) * g y := funext (h x)
    rw [hh, List.sum_map_mul_left, show ((pairList xs ys make).map test).sum = _ from ih]
    unfold evaluate
    ring

private theorem evaluate_pairProducts (scale : ℚ) (xs ys : List CubicAtom) (p : WSlot 2 → Bool) :
    evaluate (pairProducts scale xs ys) (fun a => atomEntry a p) =
      scale * evaluate xs (fun a => cubicEntry a (fun j => p (0,j))) *
        evaluate ys (fun a => cubicEntry a (fun j => p (1,j))) := by
  apply evaluate_pairs
  rintro ⟨a,x⟩ ⟨b,y⟩
  simp [atomEntry, cubicEntry, Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_three]
  ring

private theorem evaluate_tripleProducts (scale : ℚ) (xs ys zs : List CubicAtom) (p : WSlot 3 → Bool) :
    evaluate (tripleProducts scale xs ys zs) (fun a => atomEntry a p) =
      scale * evaluate xs (fun a => cubicEntry a (fun j => p (0,j))) *
        evaluate ys (fun a => cubicEntry a (fun j => p (1,j))) *
        evaluate zs (fun a => cubicEntry a (fun j => p (2,j))) := by
  unfold tripleProducts
  have hh (ab : ProductAtom 2) (c : CubicAtom) :
      atomEntry (scale * ab.1 * c.1, ![ab.2 0, ab.2 1, c.2]) p =
        scale * atomEntry ab (fun (i,j) => p (i.castSucc,j)) *
          cubicEntry c (fun j => p (2,j)) := by
    rcases ab with ⟨ab,xy⟩
    rcases c with ⟨c,z⟩
    simp [atomEntry, cubicEntry, Fintype.prod_prod_type, Fin.prod_univ_three, Fin.prod_univ_two]
    ring
  rw [evaluate_pairs _ _ _ _ _ _ _ hh, evaluate_pairProducts]
  have h0 : (0 : Fin 2).castSucc = 0 := rfl
  have h1 : (1 : Fin 2).castSucc = 1 := rfl
  simp only [one_mul, h0, h1]
  ring

private def w (p : Fin 3 → Bool) : ℚ := wEntry (p 0) (p 1) (p 2)

private def b (p : Fin 3 → Bool) : ℚ := cubicEntry (1, cube v1) p

private def b' (p : Fin 3 → Bool) : ℚ := cubicEntry (1, ![v1, v1, v0]) p

private theorem evaluate_cubeShift (s : ℚ) (hs : s ≠ 0) (p : Fin 3 → Bool) :
    evaluate (cubeShift s) (fun a => cubicEntry a p) = w p + s ^ 2 * b p := by
  simp only [evaluate, cubeShift, cubicEntry, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Fin.prod_univ_three, w, b, cube, v1, vector2]
  cases h0 : p 0 <;> cases h1 : p 1 <;> cases h2 : p 2 <;>
    simp [wEntry, h0, h1, h2] <;> field_simp [hs] <;> ring

private theorem evaluate_pencilShift (t : ℚ) (ht : t ≠ 0) (p : Fin 3 → Bool) :
    evaluate (pencilShift t) (fun a => cubicEntry a p) = w p + t * b' p := by
  simp [evaluate, pencilShift, cubicEntry, Fin.prod_univ_three, w, b', v0, v1, vector2]
  cases h0 : p 0 <;> cases h1 : p 1 <;> cases h2 : p 2 <;>
    simp [wEntry, h0, h1, h2] <;> field_simp [ht]

private theorem evaluate_append {X : Type*} (xs ys : List X) (test : X → ℚ) :
    evaluate (xs ++ ys) test = evaluate xs test + evaluate ys test := by
  simp [evaluate]

private theorem evaluate_singleton {X : Type*} (x : X) (test : X → ℚ) :
    evaluate [x] test = test x := by
  simp [evaluate]

private theorem squareAtoms_correct (p : WSlot 2 → Bool) :
    evaluate squareAtoms (fun a => atomEntry a p) = powersW 2 p := by
  simp only [squareAtoms, evaluate_append, evaluate_pairProducts, evaluate_singleton]
  repeat rw [evaluate_cubeShift _ (by norm_num)]
  unfold powersW
  rw [Fin.prod_univ_two]
  change _ = w (fun j => p (0,j)) * w (fun j => p (1,j))
  unfold b
  ring

private theorem cubeAtoms_correct (p : WSlot 3 → Bool) :
    evaluate cubeAtoms (fun a => atomEntry a p) = powersW 3 p := by
  simp only [cubeAtoms, evaluate_append, evaluate_tripleProducts, evaluate_singleton]
  repeat rw [evaluate_pencilShift _ (by norm_num)]
  unfold b'
  unfold powersW
  rw [Fin.prod_univ_three]
  change _ = w (fun j => p (0,j)) * w (fun j => p (1,j)) * w (fun j => p (2,j))
  ring

private theorem rational_decomposition {m : ℕ} (weightedMode : WSlot m)
    (atoms : List (ProductAtom m))
    (h : ∀ p, evaluate atoms (fun a => atomEntry a p) = powersW m p) :
    HasOrdinaryDecomposition (powersW m : OrdinaryTensor ℚ _) atoms.length := by
  let table (i : Fin atoms.length) := atoms[i.val]
  refine ⟨tableFactor table weightedMode, fun p => ?_⟩
  rw [← h p]
  have hterm (s : Fin atoms.length) :
      (∏ j, tableFactor table weightedMode s j (p j)) = atomEntry (table s) p := by
    unfold tableFactor atomEntry
    rw [Finset.prod_mul_distrib, Fintype.prod_eq_single weightedMode]
    · simp
    · intro j hne
      simp [hne]
  simp_rw [hterm]
  unfold evaluate
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]

private theorem powersW_decomposition_charZero {K : Type*} [Field K] [CharZero K]
    {m r : ℕ} (h : HasOrdinaryDecomposition (powersW (K := ℚ) m) r) :
    HasOrdinaryDecomposition (powersW (K := K) m) r := by
  simpa only [map_powersW] using map_decomposition (Rat.castHom K) h

private theorem identity_decomposition {K : Type*} [Field K] {k m r : ℕ}
    (h : HasOrdinaryDecomposition (powersW (K := K) m) r) :
    HasOrdinaryDecomposition (separatedIW (K := K) k m) (k * r) := by
  obtain ⟨factor,hfactor⟩ := h
  let e : Fin (k * r) ≃ Fin k × Fin r :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin k × Fin r) = k * r)).symm
  let f (q : Fin k × Fin r) (j : StabilizedSlot m) : StabilizedIndex k m j → K :=
    match j with
    | .inl _ => fun b => if q.1 = b then 1 else 0
    | .inr i => factor q.2 i
  refine ⟨fun s => f (e s), fun p => ?_⟩
  have hsum : (∑ s : Fin (k * r), ∏ j, f (e s) j (p j)) =
      ∑ q : Fin k × Fin r, ∏ j, f q j (p j) := Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hsum, Fintype.sum_prod_type]
  change (if p (.inl false) = p (.inl true) then 1 else 0) * powersW m (fun j => p (.inr j)) = _
  rw [hfactor]
  simp only [Fintype.prod_sum_type, Fintype.prod_bool, f]
  let a (q : Fin k) : K :=
    (if q = p (.inl true) then 1 else 0) * (if q = p (.inl false) then 1 else 0)
  let b (s : Fin r) : K := ∏ j, factor s j (p (.inr j))
  change _ * (∑ s, b s) = ∑ q, ∑ s, a q * b s
  have hinner (q : Fin k) : (∑ s, a q * b s) = a q * ∑ s, b s :=
    (Finset.mul_sum _ _ _).symm
  simp_rw [hinner]
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_eq_single (p (.inl false))]
  · simp [a]
  · intro q _ hq
    simp [a, hq]
  · simp

private theorem hasSquareDecomposition {K : Type*} [Field K] [CharZero K] :
    HasOrdinaryDecomposition (powersW (K := K) 2) 8 := by
  apply powersW_decomposition_charZero
  have h : squareAtoms.length = 8 := by decide
  rw [← h]
  exact rational_decomposition (0,0) squareAtoms squareAtoms_correct

private theorem hasCubeDecomposition {K : Type*} [Field K] [CharZero K] :
    HasOrdinaryDecomposition (powersW (K := K) 3) 20 := by
  apply powersW_decomposition_charZero
  have h : cubeAtoms.length = 20 := by decide
  rw [← h]
  exact rational_decomposition (0,0) cubeAtoms cubeAtoms_correct

variable {K : Type*} [Field K] [CharZero K]

theorem ordinaryRank_WW_eq_8 : ordinaryRank (powersW (K := K) 2) = 8 :=
  le_antisymm (Nat.sInf_le (show 8 ∈ {r | HasOrdinaryDecomposition (powersW (K := K) 2) r}
    from hasSquareDecomposition)) ordinaryRank_WW_ge_8

theorem ordinaryRank_I2WW_eq_16 : ordinaryRank (separatedIW (K := K) 2 2) = 16 := by
  have h : HasOrdinaryDecomposition (separatedIW (K := K) 2 2) 16 :=
    identity_decomposition hasSquareDecomposition
  exact le_antisymm (Nat.sInf_le (show 16 ∈ {r | HasOrdinaryDecomposition _ r} from h))
    ordinaryRank_I2WW_ge_16

theorem ordinaryRank_WWW_eq_20 : ordinaryRank (powersW (K := K) 3) = 20 :=
  le_antisymm (Nat.sInf_le (show 20 ∈ {r | HasOrdinaryDecomposition (powersW (K := K) 3) r}
    from hasCubeDecomposition)) ordinaryRank_WWW_ge_20

#print axioms ordinaryRank_WW_eq_8
#print axioms ordinaryRank_I2WW_eq_16
#print axioms ordinaryRank_WWW_eq_20

end WTensor
