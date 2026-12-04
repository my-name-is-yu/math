import UniformWirePoly
import PermanentBudget
import PermanentRate

namespace PermanentMod.Uniform.Wire
open WeightedCSP Groundwork Groundwork.Prog Groundwork.Stepped Host
def bits (p : W×ℕ) := Program.wBits (core p.1 (job p.1 p.2))
theorem bits_un : Unary bits := Program.bits_un (core_poly (by fun_prop) (by fun_prop))

/-- The index j is a binary integer. Its value can be superpolynomial in N;
its size in the input to the table generator is polynomial when k ≤ N. -/
theorem arguments {N k : ℕ} (A : Square N ℤ) (hn : 2≤N) (hk : k≤N) :
    let x := input k A
    x.length ≤ 100*(N+2)^4 ∧ num x ≤ codeCount k*N^2 ∧
      ∀ j<num x, len (x,j)≤100*(N+2)^4 := by
  intro x
  have xl : x.length=k+1+(N+1+N*N*k) := by simp [x,input,Serial.header,Program.input_length]; omega
  have nx : num x≤(N+1)*codeCount k := by simp only [x,num,Direct.dim_input,Direct.prec_input]; split <;> omega
  have jpow : codeCount k≤2^((2*k+2)*(4*k+2)) := by
    unfold codeCount radix width; rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have dom : N+1≤2^(N+1) := Nat.lt_two_pow_self.le
  have L : N*N*k≤N^3 := by simpa [pow_succ] using Nat.mul_le_mul_left (N*N) hk
  have K2 : k*k≤N*N := Nat.mul_le_mul hk hk
  have calcLen : 3*x.length+3*((N+1)+(2*k+2)*(4*k+2))+12≤100*(N+2)^4 := by
    rw [xl]; nlinarith only [L,hk,K2,Nat.zero_le (N^4),Nat.zero_le (N^3),Nat.zero_le (N^2),Nat.zero_le N]
  refine ⟨by omega, nx.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by nlinarith)),?_⟩
  intro j hj
  have jp : j<2^((N+1)+(2*k+2)*(4*k+2)) := by
    rw [pow_add]; exact hj.trans_le (nx.trans (Nat.mul_le_mul dom jpow))
  have js := Nat.size_le.mpr jp
  rw [len_pair,len_bools,len_nat]; omega

theorem overhead : ∃ p : ℕ,∀ {N k} (A : Square N ℤ), 2≤N → k≤N →
    let x := input k A
    x.length≤N^p ∧ ∀ j<num x,
      (build (x,j)).length ≤ N^p ∧ size (weight (x,j))≤N^p ∧ bits (x,j)≤N^p ∧
      N*(4*k)+bits (x,j)*(6*k)+size (weight (x,j))≤N^p := by
  obtain ⟨b,pb,mb,hb⟩ := build_poly.len_bound
  obtain ⟨w,pw,mw,hw⟩ := weight_poly.len_bound
  obtain ⟨u,pu,mu,hul⟩ := bits_un.len_bound
  have hu (x : W×ℕ) : bits x≤u (len x) := by
    have h := hul x
    apply le_trans _ h
    simpa only [List.length_replicate] using length_le_len (List.replicate (bits x) ())
  let s := fun n : ℕ => 100*(n+2)^4
  have ps : PB s := (PB.const 100).mul ((PB.id'.add (PB.const 2)).pow 4)
  let f := fun n => s n + b (s n) + w (s n) + u (s n) + n*(4*n)+u (s n)*(6*n)
  have pf : PB f := ((((ps.add (pb.comp ps)).add (pw.comp ps)).add (pu.comp ps)).add
    (PB.id'.mul ((PB.const 4).mul PB.id'))).add ((pu.comp ps).mul ((PB.const 6).mul PB.id'))
  obtain ⟨p,hp⟩ := Program.pb_power pf
  refine ⟨p,?_⟩
  intro N k A hn hk x
  have h := arguments A hn hk
  have H := hp N hn
  change s N+b (s N)+w (s N)+u (s N)+N*(4*N)+u (s N)*(6*N)≤N^p at H
  have xl : x.length≤s N := h.1
  refine ⟨by omega,?_⟩
  intro j hj
  have jl : len (x,j)≤s N := h.2.2 j hj
  have v := (hb (x,j)).trans (mb jl)
  have z := (hw (x,j)).trans (mw jl)
  have ub := (hu (x,j)).trans (mu jl)
  rw [len_bools] at v
  rw [len_int] at z
  rw [size_int]
  have z' := Nat.mul_le_mul ub (Nat.mul_le_mul_left 6 hk)
  have v' := Nat.mul_le_mul_left N (Nat.mul_le_mul_left 4 hk)
  omega

end PermanentMod.Uniform.Wire
