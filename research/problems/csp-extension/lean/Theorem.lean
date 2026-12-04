import Normalize
import Corollary

namespace WeightedCSP

open Factors Groundwork Groundwork.Host Turing Input Raw Encode

/-- Printed Definition 2 value for the actual network queried by the machine. -/
theorem factor_network_value {v n m w g : ℕ} (F : Tables v n m) (hw : Factors.BitsLE F w)
    (hg : 0<g) [NeZero (domain (preprocess (encode F w)))] :
    (Access.net (preprocess (encode F w)) hg).value = Factors.value F := by
  rw [Access.net_value,preprocess_encode F hw]
  have wb := normalize_bits F hw
  have up : (2:ℤ)^(w*m) ≤ 2^(width v w*m) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by unfold width; omega))
  have bits : (normalize F).BitsLE (width v w*m) :=
    ⟨fun a u => (wb.1 a u).trans up, fun a b u t => (wb.2 a b u t).trans up⟩
  rw [model_word _ bits,Instance.reindex_value,normalize_value]

/-- Counts, precisions and both input representations fit the same polynomial.
The binary constraint list can contain multiple entries for an unordered pair. -/
theorem factor_sizes {v n m d p w : ℕ} (F : Tables v n m) (hn : 2≤n) (hd : OccurrenceLE F d)
    (hw : w≤((v+2)*n)^p) :
    let Z := (v+2)*n
    let D := d+p+4
    (encode F w).length ≤ Z^(8*D+7) ∧
    (word (normalize F) (width v w*m)).length ≤ Z^(8*D+7) := by
  intro Z D
  let X := Z^D
  have z4 : 4≤Z := (by decide : 4≤2*2).trans (Nat.mul_le_mul (by omega : 2≤v+2) hn)
  have z1 : 1≤Z := by omega
  have vz : v≤Z := (show v≤v+2 by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have nz : n≤Z := Nat.le_mul_of_pos_left _ (by omega)
  have Dx : Z≤X := Nat.le_self_pow (by dsimp [D]; omega) _
  have x2 : 2≤X := by omega
  have x1 : 1≤X := by omega
  have dZ : d≤Z^d := (Nat.lt_two_pow_self (n:=d)).le.trans (Nat.pow_le_pow_left (by omega : 2≤Z) d)
  have mx : m≤X := by
    have h := (factor_count F hd).trans (Nat.mul_le_mul vz dZ)
    rw [Nat.mul_comm Z,pow_succ Z d |>.symm] at h
    exact h.trans (Nat.pow_le_pow_right z1 (by dsimp [D]; omega))
  have Zp : Z^p≤Z^(p+1) := Nat.pow_le_pow_right z1 (by omega)
  have up : Z≤Z^(p+1) := Nat.le_self_pow (by omega) _
  have zp1 : 1≤Z^(p+1) := Nat.one_le_pow _ _ z1
  have sx : width v w ≤ X := by
    have full := Nat.mul_le_mul_left (Z^(p+1)) z4
    have room : Z^(p+1+1)≤X := Nat.pow_le_pow_right z1 (by dsimp [D]; omega)
    rw [pow_succ] at room
    unfold width; change w≤Z^p at hw; omega
  have prec : width v w*m≤Z^(2*D) := by
    have h := Nat.mul_le_mul sx mx
    exact h.trans_eq (by change Z^D*Z^D=Z^(2*D); rw [←pow_add,two_mul])
  have powx {a b : ℕ} (h : a≤b) : X^a≤X^b := Nat.pow_le_pow_right x1 h
  have twoX : X≤X^2 := Nat.le_self_pow (by decide) _
  have xv := vz.trans Dx
  have xn := nz.trans Dx
  have X4 : 4≤X := z4.trans Dx
  have X2 : 2≤X^2 := x2.trans twoX
  have top : m+1+(v+n+width v w+3+v^2+m*(n*n+2)*(width v w+1)) ≤ X^8 := by
    have header : m+1+(v+n+width v w+3+v^2) ≤ X^4 := by
      have h4 := Nat.pow_le_pow_left X4 2
      have mult := Nat.mul_le_mul_left (X^2) (show 16≤X^2 by omega)
      have h1 := Nat.pow_le_pow_left xv 2
      rw [show X^4 = X^2*X^2 by ring]
      omega
    have nsq := Nat.mul_le_mul xn xn
    have rhs : n*n+2 ≤ X^3 := by
      have mult := Nat.mul_le_mul_left (X^2) x2
      rw [pow_succ]; rw [←pow_two X] at nsq; omega
    have ws : width v w+1 ≤ X^2 := by
      have mult := Nat.mul_le_mul_left X x2; rw [pow_two]; omega
    have prod := Nat.mul_le_mul (Nat.mul_le_mul mx rhs) ws
    have peq : X*X^3*X^2 = X^6 := by ring
    rw [peq] at prod
    have mult := Nat.mul_le_mul_left (X^6) X2
    rw [show X^8 = X^6*X^2 by ring]
    have := powx (by decide : 4≤6)
    omega
  constructor
  · rw [encode_length]
    apply top.trans
    dsimp only [X]
    rw [← pow_mul]
    apply Nat.pow_le_pow_right z1; omega
  · exact (encoded_length_le (normalize F) hn prec).trans (Nat.pow_le_pow_right z1 (by omega))

/-- The finite expression with v+2 and log₂(v+4) also implies the literal
max(2,v)/sqrt(log₂(2·max(2,v))) rate, uniformly including v=0. -/
theorem compare_exponents (v A : ℕ) :
    let V := max 2 v
    (A:ℝ)*((v:ℝ)+2)/Real.sqrt (Real.logb 2 ((v:ℝ)+4)) ≤
      (4*A:ℕ)*(V:ℝ)/Real.sqrt (Real.logb 2 (2*(V:ℝ))) := by
  intro V
  have v2 : v+2≤2*V := by dsimp [V]; omega
  have V2 : 2≤V := le_max_left _ _
  have v0 := Nat.cast_nonneg (α:=ℝ) v
  have h : (0:ℝ)<(v:ℝ)+4 := by linarith
  have lg0 : 0<Real.logb 2 ((v:ℝ)+4) := Real.logb_pos (by norm_num) (by linarith)
  have Vpos : 0<(V:ℝ) := by exact_mod_cast (by omega : 0<V)
  have lg1 : 0<Real.logb 2 (2*(V:ℝ)) := Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1<2*V))
  have vsmall : V≤v+4 := by dsimp [V]; omega
  have mono : Real.logb 2 (2*(V:ℝ)) ≤ Real.logb 2 (((v:ℝ)+4)^2) := by
    apply (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mpr
    have h' : (V:ℝ) ≤ (v:ℝ)+4 := by exact_mod_cast vsmall
    nlinarith only [h',sq_nonneg (v:ℝ),v0]
  rw [Real.logb_pow] at mono
  have L := Real.sq_sqrt lg0.le
  have R := Real.sq_sqrt lg1.le
  have bound : Real.sqrt (Real.logb 2 (2*(V:ℝ))) ≤ 2*Real.sqrt (Real.logb 2 ((v:ℝ)+4)) := by
    norm_num at mono
    nlinarith only [L,R,mono,lg0,Real.sqrt_nonneg (Real.logb 2 (2*(V:ℝ))),Real.sqrt_nonneg (Real.logb 2 ((v:ℝ)+4))]
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr lg0) (Real.sqrt_pos.mpr lg1)]
  have step := mul_le_mul (show (v:ℝ)+2≤2*(V:ℝ) by exact_mod_cast v2) bound
    (Real.sqrt_nonneg _) (by positivity)
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left step (Nat.cast_nonneg (α:=ℝ) A)]

/-- One ordinary finite-alphabet machine for each fixed occurrence bound d.
Its input contains every factor individually. Its output is exactly the signed
sum of products. The program is independent of the precision exponent p. -/
theorem count_bounded_occurrence (d : ℕ) :
    ∃ machine : TM2ComputableAux Bool Bool, (∀ k, Finite (machine.tm.Γ k)) ∧
      ∀ p : ℕ, ∃ C : ℕ, ∀ (v n m w : ℕ) (F : Tables v n m),
      2≤n → OccurrenceLE F d → Factors.BitsLE F w → w≤((v+2)*n)^p →
      ∃ time : ℕ, Nonempty (TM2OutputsInTime machine.tm ((encode F w).map machine.inputAlphabet.invFun)
        (some ((Compile.output (Factors.value F)).map machine.outputAlphabet.invFun)) time) ∧
        (time:ℝ) ≤ (n:ℝ)^((C:ℝ)*((max 2 v:ℕ):ℝ)/
          Real.sqrt (Real.logb 2 (2*((max 2 v:ℕ):ℝ)))) := by
  obtain ⟨mach,hfinite,rates⟩ := ordinary_preprocess d preprocess preprocess_poly
  refine ⟨mach,hfinite,?_⟩
  intro p
  obtain ⟨A,run⟩ := rates (8*(d+p+4)+7)
  refine ⟨4*A,?_⟩
  intro v n m w F hn hd hb hw
  let W := width v w*m
  have win : w*m≤W := Nat.mul_le_mul_right _ (by unfold width; omega)
  have bits := normalize_bits F hb
  have up : (2:ℤ)^(w*m)≤2^W := pow_le_pow_right₀ (by norm_num) win
  have bits' : (normalize F).BitsLE W :=
    ⟨fun a u => (bits.1 a u).trans up, fun a b u t => (bits.2 a b u t).trans up⟩
  have good := model_word (normalize F) bits'
  have deg : (model (word (normalize F) W)).DegreeLE d := by
    rw [good]; exact (Instance.reindex_degree _ _ _).mpr (normalize_degree F hd)
  have value_eq : (model (word (normalize F) W)).value = Factors.value F := by
    rw [good,Instance.reindex_value,normalize_value]
  have use := run (encode F w)
  obtain ⟨small,packed⟩ := factor_sizes F hn hd hw
  dsimp only at use
  rw [preprocess_encode F hb] at use
  rw [show width v w*m=W from rfl] at use
  have ve : vertices (word (normalize F) W)=v := by simp [word]
  have ne : domain (word (normalize F) W)=n := by simp [word]
  simp only [ve,ne] at use
  obtain ⟨time,hr,ht⟩ := use hn deg packed small
  refine ⟨time,?_,ht.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1≤n) : (1:ℝ)≤(n:ℝ)) (compare_exponents v A))⟩
  rwa [←value_eq]

end WeightedCSP
