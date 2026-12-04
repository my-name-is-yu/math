import Blocks
import StepMachines.Math.CodeSeq
import Mathlib.Logic.Equiv.Fin.Basic

namespace WeightedCSP.Wires

open Finset Groundwork Eight.SecNetworks

/-- There is one width-s chunk for every enabled entry and a zero-length
chunk for every other entry. Non-power-of-two domains reject invalid names. -/
def digWidth (n : ℕ) (on : Bool) := if on then Nat.clog 2 n else 0

def wordOK (n : ℕ) (on : Bool) (w : List Bool) : Prop :=
  w.length = digWidth n on ∧ ofWord w < n

instance (n : ℕ) (on : Bool) (w : List Bool) : Decidable (wordOK n on w) := by
  unfold wordOK; infer_instance

def digit (n : ℕ) [NeZero n] (on : Bool) :
    Code (if on then (univ : Finset (Fin n)) else {0}) (digWidth n on) where
  D := (words (digWidth n on)).filter fun w => ofWord w < n
  dec w := ⟨ofWord w % n, Nat.mod_lt _ (NeZero.pos n)⟩
  len _ hw := mem_words.mp (mem_filter.mp hw).1
  bij := by
    refine ⟨?_,?_,?_⟩
    · intro z hz
      rcases mem_filter.mp hz with ⟨hl,hz⟩
      cases on
      · have : z = [] := List.length_eq_zero_iff.mp (mem_words.mp hl)
        simp [this, ofWord]
      · simp
    · intro z hz z' hz' eq
      rcases mem_filter.mp hz with ⟨hl,hz⟩
      rcases mem_filter.mp hz' with ⟨hl',hz'⟩
      have e := congrArg Fin.val eq
      change ofWord z % n = ofWord z' % n at e
      rw [Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt hz'] at e
      rw [← toWord_ofWord z, ← toWord_ofWord z', mem_words.mp hl, mem_words.mp hl', e]
    · intro x hx
      have hx' : x.val < 2^(digWidth n on) := by
        cases on
        · have : x = 0 := by simpa using hx
          simp [this, digWidth]
        · exact x.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) n)
      refine ⟨toWord (digWidth n on) x.val, mem_filter.mpr ⟨mem_words.mpr (length_toWord _ _), ?_⟩, ?_⟩
      · simp [ofWord_toWord hx']
      · apply Fin.ext
        simp only [ofWord_toWord hx', Nat.mod_eq_of_lt x.isLt]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r n : ℕ} [NeZero n]

omit [Fintype ι] [DecidableEq ι] in
private theorem bij_index (key : ι ≃ Fin r) :
    Set.BijOn (fun i => (key i).val) {_i | True} (range r) := by
  refine ⟨fun i _ => mem_range.mpr (key i).isLt,
    fun i _ j _ h => key.injective (Fin.ext h), ?_⟩
  intro k hk
  exact ⟨key.symm ⟨k,mem_range.mp hk⟩, trivial, by simp⟩

def total (n r : ℕ) (mask : ℕ → Bool) := ∑ k ∈ range r, digWidth n (mask k)

def chunksCode (key : ι ≃ Fin r) (mask : ℕ → Bool) (n : ℕ) [NeZero n] :
    Code (tuples (fun i => mask (key i) = true) (fun _ => (univ : Finset (Fin n))) 0)
      (total n r mask) :=
  (Code.seq (fun _ : ι => True) (fun i => (key i).val) r (bij_index key)
    (fun k => digWidth n (mask k)) (fun i => (digit n (mask (key i))).D)
    (fun i => (digit n (mask (key i))).dec)
    (fun i _ => (digit n (mask (key i))).len)
    (fun i _ => (digit n (mask (key i))).bij) 0).cast
      (by simp [tuples]) rfl

theorem chunks_mem (key : ι ≃ Fin r) (mask : ℕ → Bool) (w : List Bool) :
    w ∈ (chunksCode key mask n).D ↔ w.length = total n r mask ∧
      ∀ k < r, ofWord (chunkAt (fun i => digWidth n (mask i)) k w) < n := by
  simp only [chunksCode, Code.cast, Code.seq, digit, mem_filter, mem_words, forall_const]
  constructor
  · rintro ⟨len, h⟩
    refine ⟨len, fun k hk => ?_⟩
    simpa using (h (key.symm ⟨k,hk⟩)).2
  · rintro ⟨len,h⟩
    exact ⟨len, fun i => ⟨length_chunkAt _ (key i).isLt len, h _ (key i).isLt⟩⟩

theorem chunks_dec (key : ι ≃ Fin r) (mask : ℕ → Bool) (w : List Bool) (i : ι) :
    ((chunksCode key mask n).dec w i).val =
      ofWord (chunkAt (fun j => digWidth n (mask j)) (key i) w) % n := by
  simp [chunksCode, Code.cast, Code.seq, digit]

omit [DecidableEq ι] [NeZero n] in
theorem total_eq_sum (key : ι ≃ Fin r) (mask : ℕ → Bool) :
    total n r mask = ∑ i : ι, digWidth n (mask (key i)) := by
  rw [total, ← Fin.sum_univ_eq_sum_range]
  exact (Equiv.sum_comp key _).symm

end WeightedCSP.Wires
