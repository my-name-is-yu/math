import PermanentHostMatrix
import Wrap.CodingExists
import Wrap.Sim
import ToTuring.Poly.Range
import ToTuring.Poly.Comb

noncomputable section
namespace PermanentMod.Batch
open Groundwork Groundwork.Prog Groundwork.Stepped Turing WeightedCSP
abbrev Word := List Bool
abbrev Arg := Word × ℕ

def signed (w : Word) : ℤ :=
  let n : ℤ := PolyT.bval w.tail
  if w.headD false then -n else n
theorem signed_output (z : ℤ) : signed (Compile.output z)=z := by
  by_cases h : z<0 <;> simp [signed,Compile.output,PolyT.bval_bits,h,abs_of_neg,abs_of_nonneg,le_of_not_gt]
@[fun_prop] theorem signed_poly {α} [Enc α] {w : α→Word} (hw : PolyT w) :
    PolyT fun x => signed (w x) := by unfold signed; fun_prop

/-- One interpreter, independent of the length of the list of calls.
The exponent q belongs to the interpreter and its fixed subroutine. -/
theorem machine (M : TM2ComputableAux Bool Bool) (fin : ∀ i, Finite (M.tm.Γ i))
    (num : Word→ℕ) (build : Arg→Word) (weight : Arg→ℤ) (finish : Word×ℤ→Word)
    (hn : PolyT num) (hb : PolyT build) (hw : PolyT weight) (hf : PolyT finish) :
    ∃ H : TM2ComputableAux Bool Bool, (∀ i, Finite (H.tm.Γ i)) ∧ ∃ q : ℕ,
      ∀ (x : Word) (B : ℕ) (v : ℕ→ℤ), x.length≤B → num x≤B →
        (∀ j<num x, (build (x,j)).length≤B ∧ size (weight (x,j))≤B ∧
          (weight (x,j)*v j).natAbs≤2^B ∧ ∃ t≤B, Wrap.Outputs M (build (x,j)) (Compile.output (v j)) t) →
        ∃ t≤q*(B+2)^q, Wrap.Outputs H x (finish (x,∑ j ∈ Finset.range (num x),weight (x,j)*v j)) t := by
  obtain ⟨K⟩ := Wrap.coding_exists M fin
  let sim := Wrap.sim K id id
  let _ := Wrap.sim_isPolyT K (pre:=id) (post:=id) PolyT.id' PolyT.id'
  let _ := IsPolyT.mapIn (M:=sim) hb
  let counter := mapOut (mapIn build sim) signed
  let _ := IsPolyT.mapOut (M:=mapIn build sim) (signed_poly PolyT.id')
  let _ := IsPolyT.ofFun hw
  let call := mul2 (ofFun weight) counter
  let _ := IsPolyT.mul2 (M:=ofFun weight) (N:=counter)
  let _ := IsPolyT.sumRange (M:=call) hn
  let _ : IsPolyT (ofFun (id : Word→Word)) := IsPolyT.ofFun (by fun_prop)
  let whole := map2 (fun x r => finish (x,r)) (ofFun (id : Word→Word)) (sumRange num call)
  let _ : IsPolyT whole := IsPolyT.map2 hf
  obtain ⟨H,c,hH,run⟩ := CountKSat.exists_tmW whole
  let space (b : ℕ) := 80*(K.a+1)*(b+2)^2
  let tim (b : ℕ) := (b+2)^2+3
  have grow : PB fun b => c*(tim b+1)*(b+space b+1)^c :=
    ((PB.const c).mul (((PB.id'.add (PB.const 2)).pow 2 |>.add (PB.const 3)).add (PB.const 1))).mul
      (((PB.id'.add ((PB.const (80*(K.a+1))).mul ((PB.id'.add (PB.const 2)).pow 2))).add (PB.const 1)).pow c)
  obtain ⟨q,hq⟩ := grow
  refine ⟨H,hH,q,?_⟩
  intro x B v hx hn' h
  let S := 16*(K.a+1)*(B+2)
  have each (j : ℕ) (hj : j<num x) : call.Runs (x,j) (B+2) S (weight (x,j)*v j) := by
    obtain ⟨bl,wl,_,t,ht,out⟩ := h j hj
    have r := Wrap.sim_runs K id id out
    have r' := mapOut_runs (M:=mapIn build sim) (f:=signed) (a:=(x,j)) (mapIn_runs r)
    change counter.Runs (x,j) t (K.a*((build (x,j)).length+1)+K.a*t) (signed (Compile.output (v j))) at r'
    rw [signed_output] at r'
    apply (mul2_runs (ofFun_runs weight (x,j)) r').mono (by omega)
    have sj := size_nat_le j
    have inp : size (x,j) ≤ 3*B+3 := by change size x+size j ≤ _; rw [size_bools]; omega
    have tmp : max (size (x,j)) (size (weight (x,j))) ≤ 3*B+3 := max_le inp (by omega)
    dsimp only [S]; apply Nat.succ_le_of_lt; apply max_lt
    · nlinarith
    · nlinarith [Nat.mul_le_mul_left K.a bl,Nat.mul_le_mul_left K.a ht]
  have loop := sumRange_runs (M:=call) (a:=x) (N:=num) (fun _ => B+2) (fun j => weight (x,j)*v j)
    (2^B) S each (fun j hj => (h j hj).2.2.1)
  have rr := map2_runs (f:=fun x r => finish (x,r)) (ofFun_runs (id : Word→Word) x) loop
  have mag : size (num x * 2^B) ≤ 2*B+2 := by
    rw [size_nat]; apply Nat.succ_le_succ; rw [Nat.size_le]
    have h1 : num x < 2^(B+1) := lt_of_le_of_lt hn' (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    calc _ < 2^(B+1)*2^B := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
         _ ≤ _ := by rw [←pow_add]; apply Nat.pow_le_pow_right (by decide); omega
  have rr' : whole.Runs x (tim B) (space B) (finish (x,∑ j ∈ Finset.range (num x), weight (x,j)*v j)) := by
    apply rr.mono
    · simp [tim]; nlinarith [Nat.mul_le_mul_right (B+3) hn']
    · have sn := size_nat_le (num x)
      have sx : size x ≤ 2*B+1 := by rw [size_bools]; omega
      simp only [id_eq,max_self]; dsimp only [space,S]
      apply Nat.succ_le_of_lt; apply max_lt <;> nlinarith only [sx,sn,hn',mag,Nat.zero_le (K.a*B),Nat.zero_le (K.a*B^2)]
  refine ⟨_,(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right hx _) _) _)).trans ?_,run _ _ _ _ rr'⟩
  exact (hq B).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

end PermanentMod.Batch
