import PermanentBatch

namespace PermanentMod.Uniform
open Groundwork Groundwork.Prog Groundwork.Stepped Turing WeightedCSP
abbrev Word := List Bool

/-- An ordinary machine chooses one of two ordinary machines. The input
adapter cost is included by the single, fixed polynomial simulator. -/
theorem mux (p : Word→Bool) (pre : Word→Word) (hp : PolyT p) (hpre : PolyT pre)
    (S F : TM2ComputableAux Bool Bool) (fs : ∀ i,Finite (S.tm.Γ i)) (ff : ∀ i,Finite (F.tm.Γ i)) :
    ∃ (H : TM2ComputableAux Bool Bool) (c : ℕ), (∀ i,Finite (H.tm.Γ i)) ∧
      ∀ (x y : Word) (t : ℕ), (if p x then Wrap.Outputs S (pre x) y t else Wrap.Outputs F x y t) →
      ∃ r, Wrap.Outputs H x y r ∧ r≤c*(x.length+(pre x).length+t+2)^c := by
  obtain ⟨a⟩ := Wrap.coding_exists S fs
  obtain ⟨b⟩ := Wrap.coding_exists F ff
  let sm := Wrap.sim a pre id
  let fm := Wrap.sim b id id
  let _ : IsPolyT sm := Wrap.sim_isPolyT a hpre PolyT.id'
  let _ : IsPolyT fm := Wrap.sim_isPolyT b PolyT.id' PolyT.id'
  let both := Stepped.ite p sm fm
  let _ : IsPolyT both := IsPolyT.ite hp
  obtain ⟨H,q,fin,run⟩ := CountKSat.exists_tmW both
  let P := fun n : ℕ => q*(n+1)*((a.a+b.a+3)*(n+2))^q
  have pb : PB P := ((PB.const q).mul (PB.id'.add (PB.const 1))).mul
    (((PB.const (a.a+b.a+3)).mul (PB.id'.add (PB.const 2))).pow q)
  obtain ⟨c,hc⟩ := pb
  refine ⟨H,c,fin,?_⟩
  intro x y t out
  let n := x.length+(pre x).length+t
  have h : both.Runs x t ((a.a+b.a+2)*(n+1)+1) y := by
    cases e : p x with
    | false =>
      rw [if_neg (by simp [e])] at out
      have r := Wrap.sim_runs b id id out
      apply (ite_runs_false (M:=sm) (N:=fm) e r).mono le_rfl
      simp only [id_eq]; dsimp only [n]; nlinarith
    | true =>
      rw [if_pos e] at out
      have r := Wrap.sim_runs a pre id out
      apply (ite_runs_true (M:=sm) (N:=fm) e r).mono le_rfl
      dsimp only [n]; nlinarith
  refine ⟨_,run _ _ _ _ h,?_⟩
  apply le_trans (b:=P n)
  · dsimp only [P]
    apply Nat.mul_le_mul
    · apply Nat.mul_le_mul_left; dsimp [n]; omega
    · apply Nat.pow_le_pow_left; dsimp [n]; nlinarith
  · exact (hc n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [n]; omega) _))

end PermanentMod.Uniform
