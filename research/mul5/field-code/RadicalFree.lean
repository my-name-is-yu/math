import Output
namespace FieldCode
open SevenInputLifts.Semantic
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
abbrev Point := BitVec 10
def decode (x : Point) : Cube 10 :=
  (x[0],x[1],x[2],x[3],x[4],x[5],x[6],x[7],x[8],x[9],())
theorem decode_add (x y : Point) : decode (x ^^^ y) = shift 10 (decode x) (decode y) := by
  simp only [decode,shift,BitVec.getElem_xor]; rfl
private theorem affine_delta {f : Fn 10} (ha : Affine f) (d x : Point) :
    (f (decode (x ^^^ d)) ^^ f (decode x)) = (f (decode d) ^^ f (decode 0)) := by
  have h := ha (decode d) (decode x)
  have zero : origin 10 = decode 0 := by rfl
  unfold delta at h
  rw [shift_origin,← decode_add,zero] at h
  exact h

private theorem factors {gs : List (Fn n)} (built : Circuit true gs) :
    ∃ fs : List (Fn n), fs.length = 2*gs.length ∧ (∀ h ∈ fs, Affine h) ∧
      ∀ x y, (∀ h ∈ fs, h x = h y) → ∀ g ∈ gs, g x = g y := by
  induction built with
  | empty => exact ⟨[],rfl,by simp,by simp⟩
  | @step old a b _ _ _ af ih =>
    obtain ⟨fs,size,aff,control⟩ := ih
    refine ⟨a::b::fs,by simp [size]; omega,?_,?_⟩
    · intro h hh
      rcases List.mem_cons.mp hh with rfl | hh
      · exact (af rfl).1
      rcases List.mem_cons.mp hh with rfl | hh
      · exact (af rfl).2
      · exact aff _ hh
    · intro x y eq g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · simp [prod,eq a (by simp),eq b (by simp)]
      · exact control x y (fun h hh => eq h (by simp [hh])) g hg

private def sig (x : Point) : List (Fn 10) → Nat
  | [] => 0
  | h::hs => 2*sig x hs + (h (decode x)).toNat
private theorem sig_bound (x : Point) (fs : List (Fn 10)) : sig x fs < 2^fs.length := by
  induction fs with
  | nil => simp [sig]
  | cons h hs ih => simp only [sig,List.length_cons,Nat.pow_succ]; cases h (decode x) <;> simp <;> omega
private theorem sig_inj (x y : Point) (fs : List (Fn 10)) (eq : sig x fs = sig y fs) :
    ∀ h ∈ fs, h (decode x) = h (decode y) := by
  induction fs with
  | nil => simp
  | cons h hs ih =>
    simp only [sig] at eq
    have e : h (decode x) = h (decode y) := by
      cases a : h (decode x) <;> cases b : h (decode y) <;> simp [a,b] at eq <;> first | rfl | omega
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact e
    · rw [e] at eq
      exact ih (by omega) f hf
private theorem collision (fs : List (Fn 10)) (small : fs.length ≤ 8) :
    ∃ x y : Point, x ≠ y ∧ sig x fs = sig y fs := by
  classical
  have bound (x : Point) : sig x fs < 256 :=
    Nat.lt_of_lt_of_le (sig_bound x fs) (Nat.pow_le_pow_right (by decide) small)
  let tag (i : Fin 1024) : Fin 256 := ⟨sig (.ofFin i) fs,bound _⟩
  apply Classical.byContradiction
  intro no
  have inj : ∀ a b : Fin 1024, tag a = tag b → a=b := by
    intro a b eq
    apply Classical.byContradiction
    intro ne
    exact no ⟨.ofFin a,.ofFin b,fun z => ne (congrArg BitVec.toFin z),congrArg Fin.val eq⟩
  have distinct : ((List.finRange 1024).map tag).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange 1024).imp (fun ne eq => ne (inj _ _ eq)))
  have abs := distinct.length_le_of_subset (l₂ := List.finRange 256) (fun x _ => List.mem_finRange x)
  simp at abs

/-- Four affine products on ten bits always leave a nonzero direction
along which the derivative of every available readout is constant. -/
theorem four_radical {gs : List (Fn 10)} (built : Circuit true gs) (budget : gs.length ≤ 4) :
    ∃ d : Point, d ≠ 0 ∧ ∀ f, Available gs f → ∀ x,
    (f (decode (x ^^^ d)) ^^ f (decode x)) = (f (decode d) ^^ f (decode 0)) := by
  obtain ⟨fs,len,aff,control⟩ := factors built
  obtain ⟨x,y,ne,hit⟩ := collision fs (by omega)
  let d := x ^^^ y
  have nz : d ≠ 0 := fun z => ne (BitVec.xor_eq_zero_iff.mp z)
  have same (f) (hf : f ∈ fs) (z : Point) : f (decode (z ^^^ d)) = f (decode z) := by
    have e := sig_inj x y fs hit f hf
    have first := affine_delta (aff f hf) d x
    have later := affine_delta (aff f hf) d z
    have xy : x ^^^ d = y := by simp [d,← BitVec.xor_assoc]
    rw [xy,← e,Bool.xor_self] at first
    rw [← first] at later
    have cancel (a b : Bool) : (a ^^ b) = false → a=b := by decide +revert
    exact cancel _ _ later
  refine ⟨d,nz,?_⟩
  intro f hf
  induction hf with
  | affine a => exact affine_delta a d
  | @gate g hg =>
    intro z
    have e (t : Point) := control (decode (t ^^^ d)) (decode t) (fun f hf => same f hf t) _ hg
    have ez : g (decode d) = g (decode 0) := by simpa using e 0
    rw [e z,ez]
    simp
  | add _ _ ih jh =>
    intro z
    have rearr (a b c e : Bool) : ((a ^^ b) ^^ (c ^^ e)) = ((a ^^ c) ^^ (b ^^ e)) := by decide +revert
    unfold plus
    rw [rearr,ih z,jh z]
    exact (rearr ..).symm
end FieldCode
