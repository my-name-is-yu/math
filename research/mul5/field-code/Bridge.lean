import Matrix
namespace FieldCode
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def weight (v : V) := v[0].toNat + v[1].toNat + v[2].toNat + v[3].toNat + v[4].toNat

def bump (v : V) (b : Bool) : V := (v <<< 1) ||| (BitVec.ofBool b).zeroExtend 5

def stepCols : List V → Nat → List V
  | [], _ => []
  | c::cs, r => bump c (decide (r%2=1)) :: stepCols cs (r/2)

def admissible (d : Nat) (cs : List V) : Bool :=
  decide (cs.Pairwise (· ≤ ·)) && (List.range (2^d-1)).all fun i =>
    let v : V := .ofNat 5 (i+1)
    decide (5 ≤ weight v + score v cs)

def explore (d : Nat) : Nat → List V → Bool
  | 0, _ => true
  | k+1, cs => (List.finRange 128).any fun i =>
      let next := stepCols cs i.val
      admissible (d+1) next && explore (d+1) k next

def cut (d : Nat) (x : V) := x >>> (5-d)
private def nextBit (d : Nat) (x : V) := (cut (d+1) x)[0]
private def pack (d : Nat) : List V → Nat
  | [] => 0
  | x::xs => 2*pack d xs + (nextBit d x).toNat
private theorem pack_limit (d : Nat) (xs : List V) : pack d xs < 2^xs.length := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    simp only [pack,List.length_cons,Nat.pow_succ]
    cases nextBit d x <;> simp <;> omega
private theorem unpack_step (d : Fin 5) (xs : List V) :
    stepCols (xs.map (cut d)) (pack d xs) = xs.map (cut (d+1)) := by
  have one : ∀ (i : Fin 5) (x : Fin 32), bump (cut i (.ofFin x)) (nextBit i (.ofFin x)) =
      cut (i.val+1) (.ofFin x) := by decide
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,pack,stepCols]
    have hdiv : (2*pack d xs + (nextBit d x).toNat)/2 = pack d xs := by
      cases nextBit d x <;> simp <;> omega
    have hmod : decide ((2*pack d xs + (nextBit d x).toNat)%2=1) = nextBit d x := by
      cases nextBit d x <;> simp
    rw [hmod,hdiv,ih,one d x.toFin]

private theorem systematic_score (v : V) : score v [1,2,4,8,16] = weight v := by
  have h : ∀ w : Fin 32, score (.ofFin w) [1,2,4,8,16] = weight (.ofFin w) := by decide
  exact h v.toFin

private theorem prefix_ok (d : Fin 6) (cs : List V) (sorted : cs.Pairwise (· ≤ ·))
    (good : Good ([1,2,4,8,16]++cs)) : admissible d (cs.map (cut d)) = true := by
  have mono : ∀ (j : Fin 6) (x y : Fin 32), x ≤ y → cut j (.ofFin x) ≤ cut j (.ofFin y) := by decide
  have dotcut : ∀ (j : Fin 6) (v x : Fin 32), dot (.ofFin v) (cut j (.ofFin x)) =
      dot ((BitVec.ofFin (w := 5) v) <<< (5-j.val)) (.ofFin x) := by decide
  have sh : ∀ (j : Fin 6) (v : Fin 32), 0 < v.val → v.val < 2^j.val →
      ((BitVec.ofFin (w := 5) v) <<< (5-j.val)) ≠ 0 ∧
      weight ((BitVec.ofFin (w := 5) v) <<< (5-j.val)) = weight (.ofFin v) := by decide
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true; apply List.pairwise_map.mpr
    exact sorted.imp (fun {x y} h => mono d x.toFin y.toFin h)
  · apply List.all_eq_true.mpr
    intro i hi
    have lt := List.mem_range.mp hi
    have exp_all : ∀ j : Fin 6, 2^j.val ≤ 32 := by decide
    have exp := exp_all d
    let v : Fin 32 := ⟨i+1,by omega⟩
    have ⟨nz,we⟩ := sh d v (by dsimp [v]; omega) (by dsimp [v]; omega)
    have sc (ys : List V) : score (.ofFin v) (ys.map (cut d)) =
        score ((BitVec.ofFin (w := 5) v) <<< (5-d.val)) ys := by
      induction ys with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons,cons_score,ih,dotcut d v x.toFin]
    have h := good _ nz
    rw [append_score,systematic_score,we,← sc] at h
    have ev : (BitVec.ofNat 5 (i+1)) = BitVec.ofFin v := by
      apply BitVec.eq_of_toNat_eq
      exact Nat.mod_eq_of_lt (by dsimp [v] at *; omega)
    rw [ev]
    exact decide_eq_true h

theorem reach (k d : Nat) (limit : k+d=5) (cs : List V) (size : cs.length=7)
    (sorted : cs.Pairwise (· ≤ ·)) (good : Good ([1,2,4,8,16]++cs)) :
    explore d k (cs.map (cut d)) = true := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    apply List.any_eq_true.mpr
    let index : Fin 128 := ⟨pack d cs,by have h := pack_limit d cs; rwa [size] at h⟩
    refine ⟨index,List.mem_finRange _,?_⟩
    change admissible (d+1) (stepCols (cs.map (cut d)) (pack d cs)) &&
      explore (d+1) k (stepCols (cs.map (cut d)) (pack d cs)) = true
    rw [unpack_step (⟨d,by omega⟩ : Fin 5)]
    exact Bool.and_eq_true_iff.mpr ⟨prefix_ok ⟨d+1,by omega⟩ cs sorted good,ih (d+1) (by omega)⟩

def options (d : Nat) (cs : List V) :=
  (List.finRange 128).filter fun i => admissible (d+1) (stepCols cs i.val)
theorem dead {d k : Nat} {cs : List V}
    (h : ∀ i ∈ options d cs, explore (d+1) k (stepCols cs i.val) = false) :
    explore d (k+1) cs = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨i,hi,yes⟩ := List.any_eq_true.mp hit
  obtain ⟨valid,on⟩ := Bool.and_eq_true_iff.mp yes
  rw [h i (List.mem_filter.mpr ⟨hi,valid⟩)] at on
  contradiction
end FieldCode
