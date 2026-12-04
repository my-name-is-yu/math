import Compile
import Prepare

namespace WeightedCSP

open Groundwork Groundwork.Prog Groundwork.Host Groundwork.TM Turing Eight.SecNetworks Printed
open Input Access Rate Prepare QueryMachines

theorem limits_mono {g P B P' B' : ℕ} {N : Net g} (h : N.Is P B) (hp : P≤P') (hb : B≤B') :
    N.Is P' B' := by
  have bt : (2:ℤ)^B ≤ 2^B' := pow_le_pow_right₀ (by norm_num) hb
  exact ⟨h.P_pos.trans hp,h.B_pos.trans hb,h.len_S,fun a => (h.len_le a).trans hp,h.Ψ_symm,
    h.c_symm,h.fact,fun a => (h.i a).trans hp,fun a z hz => (h.ii_W a z hz).trans_le bt,
    fun a b hab z hz t ht => (h.ii_Ψ a b hab z hz t ht).trans_le bt,
    fun a b hab z hz t ht => (h.ii_f a b hab z hz t ht).trans_le bt⟩

theorem padded_is {d g : ℕ} (x : Word) [NeZero (domain x)] (hg : 0<g) (hn : 2 ≤ domain x)
    (hd : (model x).DegreeLE d) {V : ℕ} (hv : vertices x ≤ V) :
    (net x hg).Is (stateWidth V (domain x) d g) (valueWidth V (precision x) g) := by
  have hs : slots (vertices x) g ≤ slots V g := Nat.add_le_add_right (Nat.div_le_div_right hv) 1
  apply limits_mono (net_is x hg hn hd)
  · exact Nat.mul_le_mul_left _ hs
  · unfold valueWidth; gcongr

/-- The polynomial simulation charges the bit length of the input and the full
state size returned by Solves. -/
theorem simulation_budget {Q : ℝ} (h2 : 2≤Q) (q T S g P B : ℕ) (x y : Word)
    (ht : (T:ℝ)≤Q) (hs : (S:ℝ)≤Q) (hx : (x.length:ℝ)≤Q) (hy : (y.length:ℝ)≤Q)
    (hg : (g:ℝ)≤Q) (hp : (P:ℝ)≤Q) (hb : (B:ℝ)≤Q) :
    ((q*(3*T+1)*(x.length+(2*size (y,g)+S+10*(g+P+B+1)+2)+1)^q : ℕ):ℝ) ≤ Q^(9*q+3) := by
  have h0 : 0≤Q := by linarith
  have h1 : 1≤Q := by linarith
  have hc : (q:ℝ)≤Q^q :=
    (show (q:ℝ)≤(2:ℝ)^q by exact_mod_cast (Nat.lt_two_pow_self (n:=q)).le).trans
      (pow_le_pow_left₀ (by norm_num) h2 q)
  have h4 : (4:ℝ) ≤ Q^2 := (by norm_num : (4:ℝ)≤2^2).trans (pow_le_pow_left₀ (by norm_num) h2 2)
  have h100 : (100:ℝ)≤Q^7 := (by norm_num : (100:ℝ)≤2^7).trans (pow_le_pow_left₀ (by norm_num) h2 7)
  have ht' : 3*(T:ℝ)+1 ≤ Q^3 := by
    have h := mul_le_mul_of_nonneg_right h4 h0
    nlinarith only [h,ht,h1]
  have hsize : (size (y,g):ℝ) ≤ 2*(y.length:ℝ)+g+2 := by
    simp only [size_prod,size_bools]; exact_mod_cast (show 2*y.length+1+size g ≤ 2*y.length+g+2 by have := size_nat_le g; omega)
  have hroom : (x.length:ℝ)+(2*(size (y,g):ℝ)+S+10*((g:ℝ)+P+B+1)+2)+1 ≤ Q^8 := by
    have h := mul_le_mul_of_nonneg_right h100 h0
    nlinarith only [h,hsize,hx,hy,hg,hp,hb,hs,h1]
  push_cast
  calc _ ≤ (Q^q*Q^3)*(Q^8)^q := by gcongr
       _ = Q^(9*q+3) := by rw [←pow_mul,←pow_add,←pow_add]; congr 1; omega

/-- A finite-alphabet ordinary multi-stack machine computes the signed partition
function on dense explicit inputs. p bounds the encoded word length. -/
theorem machine_exp (d : ℕ) (decode : Word → Word) (hdec : PolyT decode) :
    ∃ (machine : TM2ComputableAux Bool Bool) (threshold : ℕ), d+1≤threshold ∧ (∀ k, Finite (machine.tm.Γ k)) ∧ ∀ p : ℕ, ∃ C : ℕ,
      ∀ raw : Word, let x := decode raw; let V := volume threshold x; let n := domain x
      2≤n → (model x).DegreeLE d → x.length≤(V*n)^p → raw.length≤(V*n)^p →
      ∃ time : ℕ, Nonempty (TM2OutputsInTime machine.tm (raw.map machine.inputAlphabet.invFun)
        (some ((Compile.output (model x).value).map machine.outputAlphabet.invFun)) time) ∧
        (time:ℝ) ≤ (2:ℝ)^((C:ℝ)*V*Nat.clog 2 n / Real.sqrt (Real.logb 2 ((V:ℝ)+4))) := by
  obtain ⟨M,ch,threshold,C₀,C₁,A₀,hM,hch,hthreshold,choose⟩ := schedule d
  let k (x : Word) := (ch x).length
  let prep (x : Word) := ((x,3*(k x)^8),metadata d threshold x (k x))
  have hu : Unary k := Unary.of_length hch
  have hp : PolyT prep := PolyT.prodMk (PolyT.prodMk PolyT.id'
      ((PolyT.const 3).mul (PaddedDescent.F.unary_pow_const hu 8).poly))
      (metadata_poly d threshold PolyT.id' hu)
  obtain ⟨inst⟩ := Compile.host_poly hM hp
  let _ := inst
  let _ := IsPolyT.mapIn (M:=Compile.host M prep) hdec
  obtain ⟨mach,q,hmach,htm⟩ := CountKSat.exists_tmW (Stepped.mapIn decode (Compile.host M prep))
  refine ⟨mach,threshold,hthreshold,hmach,?_⟩
  intro p
  let factor := 10+172*(p+16+1)*(C₀+1)
  let C := factor*(d+1)*(C₁+5)*(9*q+3)*A₀
  refine ⟨C,?_⟩
  intro raw x V n hn hd hx hraw
  let _ : NeZero (domain x) := ⟨by change 2≤domain x at hn; omega⟩
  let K := k x
  let g := 3*K^8
  obtain ⟨e,hk,hlo,hhi,he,he',selected⟩ := choose x
  change 2≤K at hk
  change K^17≤V at hlo
  change V≤K^171 at hhi
  change 1≤e*(K:ℝ) at he
  change e≤(A₀:ℝ)/Real.sqrt (Real.logb 2 ((V:ℝ)+4)) at he'
  have hg : 0<g := Nat.mul_pos (by decide) (pow_pos (by omega : 0<K) _)
  let N := net x hg
  let P := stateWidth V n d g
  let B := valueWidth V (precision x) g
  have hN : N.Is P B := padded_is x hg hn hd (le_max_right _ _)
  have dvs : d+1≤V := hthreshold.trans (le_max_left _ _)
  have prec : precision x ≤ x.length := by
    have hi (y : Word) : field y ≤ y.length := (List.takeWhile_prefix (l:=y) id).length_le
    have ht (y : Word) : (tail y).length ≤ y.length := by simp [tail]
    exact ((hi _).trans (ht _)).trans (ht _)
  have V1 : 1≤V := by omega
  have vn1 : 1≤V*n := Nat.mul_pos V1 (by omega)
  have extra := basic_extras N hn dvs hk hlo (prec.trans hx) (Nat.one_le_pow p _ vn1) hN
  have hU : N.U ≤ g*P := by
    simpa [Net.U] using (Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin g))) => hN.i a)
  have gv : g≤V := by
    have kk := Nat.pow_le_pow_left hk 2
    have k9 : 3≤K^9 := (show 3≤K^2 by omega).trans (Nat.pow_le_pow_right (by omega) (by decide))
    calc g ≤ K^9*K^8 := Nat.mul_le_mul_right _ k9
         _ = K^17 := by rw [←pow_add]
         _ ≤ V := hlo
  have gp := (total_width V n d g).trans (Nat.mul_le_mul_right _ (show V+g≤4*V by omega))
  obtain ⟨bound,Sbound,Zbound,Q2⟩ := envelope (C₀:=C₀) (C₁:=C₁) hk hlo hhi hn he hU gp extra
  let S := Counted.budget e K C₀ g P B N.U + (g*(P+B)+size ((1:ℕ),2*K))^C₁
  let E := (factor:ℝ)*(e*V*((d+1:ℕ):ℝ)*Nat.clog 2 n)*((C₁:ℝ)+5)
  let Q := (2:ℝ)^E
  change 2≤Q at Q2
  change (S:ℝ)≤Q at Sbound
  change ((scale V n ^(p+16):ℕ):ℝ) ≤ Q at Zbound
  obtain ⟨T,rr,ht⟩ := selected N P B 1 hN (by decide)
  have hi : prep x = ((x,g),ExplicitCost.groupingInput 1 (2*K) K N P B) :=
    congrArg (fun y => ((x,g),y)) (metadata_eq d threshold x K hg)
  have rh := Compile.remove_oracle hg hN hi rr
  rw [show N.value = (model x).value from net_value x hg] at rh
  have out := htm raw _ _ _ (Stepped.mapIn_runs rh)
  refine ⟨_,out,?_⟩
  have gz := extra.2.1
  have lim {z : ℕ} (hz : z≤g*(P+B)) : (z:ℝ) ≤ Q :=
    (show (z:ℝ) ≤ ((scale V n ^(p+16):ℕ):ℝ) by exact_mod_cast (hz.trans (Nat.le_add_right _ _)).trans gz).trans Zbound
  have hZ := vn_le_scale V n
  have xZ := (hx.trans (Nat.pow_le_pow_left hZ p)).trans (Nat.pow_le_pow_right (vn1.trans hZ) (show p≤p+16 by omega))
  have ps : 1≤P := hN.P_pos
  have gp1 : P+B ≤ g*(P+B) := Nat.le_mul_of_pos_left _ hg
  have rawZ := (hraw.trans (Nat.pow_le_pow_left hZ p)).trans (Nat.pow_le_pow_right (vn1.trans hZ) (show p≤p+16 by omega))
  have sim := simulation_budget Q2 q T S g P B raw x (ht.trans bound) Sbound
    ((show (raw.length:ℝ) ≤ ((scale V n ^(p+16):ℕ):ℝ) by exact_mod_cast rawZ).trans Zbound)
    ((show (x.length:ℝ) ≤ ((scale V n ^(p+16):ℕ):ℝ) by exact_mod_cast xZ).trans Zbound)
    (lim (Nat.le_mul_of_pos_right _ (by omega))) (lim ((Nat.le_add_right _ _).trans gp1))
    (lim ((Nat.le_add_left _ _).trans gp1))
  apply sim.trans
  change Q^_ ≤ _
  dsimp only [Q]
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have mult := mul_le_mul_of_nonneg_right he' (by positivity : 0≤(factor:ℝ)*V*((d+1:ℕ):ℝ)*Nat.clog 2 n*((C₁:ℝ)+5)*(9*(q:ℝ)+3))
  dsimp only [E,C]
  push_cast at mult ⊢
  calc _ = e*((factor:ℝ)*V*((d:ℝ)+1)*Nat.clog 2 n*((C₁:ℝ)+5)*(9*(q:ℝ)+3)) := by ring
       _ ≤ _ := mult
       _ = _ := by ring

end WeightedCSP
