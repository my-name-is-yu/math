import GraphHomEncode
import GraphHomRate

noncomputable section
namespace GraphHomCount
open WeightedCSP Groundwork Finset Turing
variable {v n m : ℕ}

theorem input_length (H : Pattern v m) (A : Fin n→Fin n→ℤ) (b : ℕ) :
    let w:=Raw.width v b
    (input H A b).length=m+v+n+w+4+n*n*(w+1)+m*(2*(w+1)) := by
  intro w
  have ends : (endpoints H w).length=m*(2*(w+1)) := by
    change ((List.ofFn H.edge).flatMap (pairWord w)).length=_
    rw [Raw.flat_length _ _ (pair_length w),List.length_ofFn]
  simp only [input,Serial.header,List.length_append,List.length_replicate,List.length_cons,host_length]
  rw [←show w=Raw.width v b from rfl,ends]
  omega

theorem input_bound (H : Pattern v m) (A : Fin n→Fin n→ℤ) (b d p : ℕ) (hn : 2≤n)
    (hd : ∀ i,degree H i≤d) (hw : b≤((v+2)*n)^p) :
    let Z:=(v+2)*n
    (input H A b).length≤Z^(8*(d+p+4)+7+3) := by
  intro Z
  let F:=tables H A
  let T:=(Raw.encode F b).length
  let w:=Raw.width v b
  have Tbound := (factor_sizes F hn (occurrence H A hd) hw).1
  have len := Raw.encode_length F b
  change T=m+1+(v+n+w+3+v^2+m*(n*n+2)*(w+1)) at len
  have rest : m*(2*(w+1))≤m*(n*n+2)*(w+1) := by rw [←Nat.mul_assoc]; gcongr; omega
  have wT : w+1≤T := by omega
  have h0 : (input H A b).length ≤ T + n*n*(w+1) := by
    rw [input_length]; change m+v+n+w+4+n*n*(w+1)+m*(2*(w+1))≤_; omega
  have nz : n≤Z := Nat.le_mul_of_pos_left _ (by omega : 0<v+2)
  have z2 : 2≤Z := hn.trans nz
  have nz3 : 1+n*n≤Z^3 := by
    have sq := Nat.mul_le_mul nz nz
    nlinarith [Nat.mul_le_mul_left (Z*Z) z2]
  calc _ ≤ T+n*n*T := h0.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ wT) _)
       _ = T*(1+n*n) := by ring
       _ ≤ Z^(8*(d+p+4)+7)*Z^3 := Nat.mul_le_mul Tbound nz3
       _ = _ := (pow_add ..).symm

private theorem wrap_cost {n v c p q t l : ℕ} (hn : 2≤n)
    (ht : (t:ℝ)≤(n:ℝ)^((c:ℝ)*rate v)) (hl : l≤((v+2)*n)^p) :
    ((q*(t+l+1)^q:ℕ):ℝ)≤(n:ℝ)^(((3*q*(16*(p+1)+c):ℕ):ℝ)*rate v) := by
  let a := 16*(p+1)+c
  let Q:=(n:ℝ)^((a:ℝ)*rate v)
  have zero : 0≤rate v := by unfold rate; positivity
  have nn : (1:ℝ)≤n := by exact_mod_cast (by omega : 1≤n)
  have grow {b : ℕ} (h : b≤a) : (n:ℝ)^((b:ℝ)*rate v)≤Q :=
    Real.rpow_le_rpow_of_exponent_le nn (mul_le_mul_of_nonneg_right (by exact_mod_cast h) zero)
  have T := ht.trans (grow (by dsimp [a]; omega))
  have lh : (l:ℝ)≤Q := (show (l:ℝ)≤((((v+2)*n)^p:ℕ):ℝ) by exact_mod_cast hl).trans
    ((absorb_polynomial hn p).trans (grow (by dsimp [a]; omega)))
  have z4 : 4≤(v+2)*n := (by nlinarith)
  have z1 := (absorb_polynomial (v:=v) hn 1).trans (grow (by dsimp [a]; omega))
  have four : (4:ℝ)≤Q := (show (4:ℝ)≤(((v+2)*n:ℕ):ℝ) by exact_mod_cast z4).trans (by simpa only [pow_one] using z1)
  have qq : (q:ℝ)≤Q^q := (show (q:ℝ)≤(2:ℝ)^q by exact_mod_cast (Nat.lt_two_pow_self (n:=q)).le).trans (pow_le_pow_left₀ (by norm_num) (by linarith) q)
  have inside : (t:ℝ)+l+1≤Q^2 := by nlinarith
  push_cast only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  calc _ ≤ Q^q*(Q^2)^q := mul_le_mul qq (pow_le_pow_left₀ (by positivity) inside q) (by positivity) (by positivity)
       _ = Q^(3*q) := by rw [←pow_mul,←pow_add]; congr 1; ring
       _ = _ := by
         dsimp only [Q]; rw [←Real.rpow_natCast _ (3*q),←Real.rpow_mul (by positivity : (0:ℝ)≤n)]
         congr 1; dsimp only [a]; push_cast; ring

/-- One host matrix on tape. The same machine works for every precision exponent p. -/
theorem count_weighted (d : ℕ) :
    ∃ M : TM2ComputableAux Bool Bool, (∀ s,Finite (M.tm.Γ s)) ∧ ∀ p : ℕ, ∃ C : ℕ,
    ∀ {v n m} (H : Pattern v m) (A : Fin n→Fin n→ℤ) (b : ℕ),
      2≤n → (∀ i,degree H i≤d) → (∀ i j,|A i j|≤(2:ℤ)^b) → b≤((v+2)*n)^p →
      ∃ t,Wrap.Outputs M (input H A b) (Compile.output (partition H A)) t ∧
        (t:ℝ)≤(n:ℝ)^((C:ℝ)*rate v) := by
  obtain ⟨M,fin,all⟩ := count_bounded_occurrence d
  obtain ⟨K⟩ := Wrap.coding_exists M fin
  obtain ⟨L,q,finL,wrap⟩ := Wrap.wraps_of_coding K expand_poly (PolyT.id' (α:=List Bool))
  refine ⟨L,finL,?_⟩
  intro p
  obtain ⟨c,R⟩ := all p
  let e:=8*(d+p+4)+7+3
  refine ⟨3*q*(16*(e+1)+c),?_⟩
  intro v n m H A b hn hd hb hw
  let F:=tables H A
  obtain ⟨t,r,ht⟩ := R v n m b F hn (occurrence H A hd) (fun _ => hb) hw
  have out : Wrap.Outputs M (expand (input H A b)) (Compile.output (partition H A)) t := by
    rw [expand_input]; exact r
  refine ⟨_,wrap _ _ _ out,wrap_cost hn ?_ (input_bound H A b d p hn hd hw)⟩
  simpa only [rate,mul_div_assoc] using ht

theorem count_bounded_degree (d : ℕ) : Claim d := by
  obtain ⟨M,f,h⟩ := count_weighted d
  obtain ⟨C,R⟩ := h 0
  refine ⟨M,C,f,?_⟩
  intro v n m H G inst hn hd
  have w (i j : Fin n) : |matrix G i j| ≤ (2:ℤ)^0 := by unfold matrix; split <;> norm_num
  obtain ⟨t,out,ht⟩ := R H (matrix G) 0 hn hd w (by simp)
  rw [←table_value,count_eq] at out
  exact ⟨t,out,by simpa only [rate,mul_div_assoc] using ht⟩
end GraphHomCount
