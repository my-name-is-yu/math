import Correctness

open PolyMul

namespace PolyBlock

abbrev Block (n m : Nat) := Fin n → Fin m → Bool
abbrev Linear (n r : Nat) := Fin r → Fin n → Bool

def lin (f : Fin n → Bool) (x : Fin n → Bool) : Bool :=
  xorSum (List.finRange n) (fun i => f i && x i)

def pairs (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x, y)

theorem sum_append (xs ys : List α) (f : α → Bool) :
    xorSum (xs ++ ys) f = (xorSum xs f ^^ xorSum ys f) := by
  induction xs with
  | nil => simp only [List.nil_append, xorSum, Bool.false_xor]
  | cons x xs ih => simp only [List.cons_append, xorSum, ih, Bool.xor_assoc]

theorem sum_map (xs : List α) (f : α → β) (g : β → Bool) :
    xorSum (xs.map f) g = xorSum xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, xorSum, ih]

theorem pair_sum (xs : List α) (ys : List β) (f : α → β → Bool) :
    xorSum (pairs xs ys) (fun p => f p.1 p.2) =
      xorSum xs (fun i => xorSum ys (f i)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [pairs, List.flatMap_cons, sum_append, sum_map, xorSum]
    rw [← pairs, ih]

def coeffPair (k : Nat) (a b : Fin m → Bool) : Bool :=
  xorSum (pairs (List.finRange m) (List.finRange m))
    (fun uv => decide (uv.1.val + uv.2.val = k) && a uv.1 && b uv.2)

theorem coeffPair_eq (k : Nat) (a b : Fin m → Bool) :
    coeffPair k a b = convolution a b k := by
  unfold coeffPair convolution
  exact pair_sum (List.finRange m) (List.finRange m)
    (fun i j => decide (i.val + j.val = k) && a i && b j)

def productAt (l v : Linear n r) (a b : Block n m)
    (t : Fin r) (k : Nat) : Bool :=
  coeffPair k (fun u => lin (l t) (fun i => a i u))
              (fun v' => lin (v t) (fun j => b j v'))

def band (a b : Block n m) (s k : Nat) : Bool :=
  xorSum (pairs (List.finRange n) (List.finRange n)) fun ij =>
    xorSum (pairs (List.finRange m) (List.finRange m)) fun uv =>
      decide (ij.1.val + ij.2.val = s) && decide (uv.1.val + uv.2.val = k) &&
        a ij.1 uv.1 && b ij.2 uv.2

def reconstruct (w : Nat → Fin r → Bool) (p : Fin r → Nat → Bool)
    (s k : Nat) : Bool :=
  xorSum (List.finRange r) (fun t => w s t && p t k)

theorem band_factor (l v : Linear n r) (w : Nat → Fin r → Bool)
    (correct : ∀ s (a b : Fin n → Bool),
      xorSum (List.finRange r) (fun t => w s t && (lin (l t) a && lin (v t) b)) =
        convolution a b s)
    (a b : Block n m) (s k : Nat) :
    reconstruct w (productAt l v a b) s k = band a b s k := by
  unfold reconstruct productAt coeffPair band
  have distribute (t : Fin r) :
      (w s t && xorSum (pairs (List.finRange m) (List.finRange m))
          (fun uv => decide (uv.1.val + uv.2.val = k) &&
            lin (l t) (fun i => a i uv.1) && lin (v t) (fun j => b j uv.2))) =
      xorSum (pairs (List.finRange m) (List.finRange m))
        (fun uv => decide (uv.1.val + uv.2.val = k) &&
          (w s t && (lin (l t) (fun i => a i uv.1) && lin (v t) (fun j => b j uv.2)))) := by
    rw [and_sum]
    congr 1
    funext uv
    simp only [Bool.and_assoc]
    rw [Bool.and_left_comm (w s t)]
  simp only [distribute]
  rw [sum_swap (List.finRange r)]
  rw [sum_swap (pairs (List.finRange n) (List.finRange n))]
  congr 1
  funext uv
  rw [← and_sum, correct, ← coeffPair_eq]
  unfold coeffPair
  rw [and_sum]
  congr 1
  funext ij
  simp only [Bool.and_assoc]
  rw [Bool.and_left_comm (decide (uv.1.val + uv.2.val = k))]

private theorem product_place (m : Nat) (hm : 0 < m) {i u s j : Nat}
    (hu : u < 2*m) (hj : j < m) :
    m*i+u = m*s+j ↔ (i=s ∧ u=j) ∨ (i+1=s ∧ u=m+j) := by
  constructor
  · intro h
    have hd := congrArg (fun x : Nat => x / m) h
    have hr := congrArg (fun x : Nat => x % m) h
    dsimp at hd hr
    simp only [Nat.mul_add_div hm, Nat.div_eq_of_lt hj, Nat.add_zero] at hd
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hj] at hr
    have hh : u/m < 2 := (Nat.div_lt_iff_lt_mul hm).2 (by simpa [Nat.mul_comm] using hu)
    have expand := Nat.mod_add_div u m
    have cases : u/m = 0 ∨ u/m = 1 := by
      rcases Nat.eq_zero_or_pos (u/m) with hz | hp
      · exact Or.inl hz
      · exact Or.inr (Nat.le_antisymm (Nat.lt_succ_iff.mp hh) hp)
    rcases cases with hz | ho
    · rw [hz, Nat.mul_zero, Nat.add_zero, hr] at expand
      exact Or.inl ⟨by omega, expand.symm⟩
    · rw [ho, Nat.mul_one, hr] at expand
      exact Or.inr ⟨by omega, by omega⟩
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨hs, rfl⟩
    · rfl
    · rw [← hs, Nat.mul_succ]
      omega

def flatSpec (a b : Block n m) (d : Nat) : Bool :=
  xorSum (pairs (List.finRange n) (List.finRange n)) fun ij =>
    xorSum (pairs (List.finRange m) (List.finRange m)) fun uv =>
      decide (m*(ij.1.val + ij.2.val)+uv.1.val+uv.2.val=d) &&
        a ij.1 uv.1 && b ij.2 uv.2

theorem assemble (a b : Block n m) (hm : 0 < m) (s j : Nat) (hj : j < m) :
    flatSpec a b (m*s+j) =
      (band a b s j ^^ (if s = 0 then false else band a b (s-1) (m+j))) := by
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte, Bool.xor_false, flatSpec, band]
    congr 1
    funext ij
    congr 1
    funext uv
    have place := product_place m hm (i := ij.1.val+ij.2.val) (u := uv.1.val+uv.2.val)
      (s := 0) (j := j) (by have := uv.1.isLt; have := uv.2.isLt; omega) hj
    rw [Nat.add_assoc]
    simp only [place]
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, false_and, or_false, Bool.decide_and]
  · simp only [hs, ↓reduceIte, flatSpec, band, ← sum_xor]
    congr 1
    funext ij
    congr 1
    funext uv
    have place := product_place m hm (i := ij.1.val+ij.2.val) (u := uv.1.val+uv.2.val)
      (s := s) (j := j) (by have := uv.1.isLt; have := uv.2.isLt; omega) hj
    rw [Nat.add_assoc]
    have carry : ij.1.val+ij.2.val+1 = s ↔ ij.1.val+ij.2.val = s-1 := by omega
    simp only [place, carry]
    by_cases h0 : ij.1.val+ij.2.val = s
    · have h1 : ¬ s = s-1 := by omega
      simp [h0,h1,Bool.xor_false]
    · simp [h0, Bool.false_xor, Bool.decide_and]

theorem band_edge (a b : Block n m) (s : Nat) : band a b s (m+(m-1)) = false := by
  unfold band
  have beyond (uv : Fin m × Fin m) : uv.1.val + uv.2.val ≠ m+(m-1) := by
    have := uv.1.isLt
    have := uv.2.isLt
    omega
  simp only [beyond, decide_false, Bool.and_false, Bool.false_and]
  generalize pairs (List.finRange n) (List.finRange n) = outer
  generalize pairs (List.finRange m) (List.finRange m) = inner
  have empty {α : Type} (xs : List α) : xorSum xs (fun _ => false) = false := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [xorSum, ih, Bool.xor_false]
  rw [empty inner, empty outer]

end PolyBlock
