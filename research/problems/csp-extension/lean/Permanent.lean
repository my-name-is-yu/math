import PermanentCounter
import PermanentTimeArithmetic
import PermanentProgramPoly
import PermanentPrefix
import PermanentFinite

noncomputable section
namespace PermanentMod
open WeightedCSP Groundwork Turing Layout Program
/-- For every precision, a finite-alphabet ordinary multistack machine on
the raw residue matrix. Both exponent constants are independent of k. -/
theorem permanent_mod_power_two : TimeClaim := by
  classical
  obtain ⟨p,hp⟩ := overhead build_poly weight_poly (m_poly PolyT.id')
  obtain ⟨M,fin,c,call⟩ := counter p
  obtain ⟨H,hfin,q,run⟩ := Batch.machine M fin num build weight finish num_poly build_poly weight_poly finish_poly
  let P (k : ℕ) := Prefix.machine H (frame k)
  have total (k N : ℕ) (A : Square N ℤ) : ∃ t,Wrap.Outputs (P k) (input k A) (output k A) t := by
    obtain ⟨B,hx,hn,hb⟩ := finite_budget M A k (fun b h => (call A k b h).1)
    obtain ⟨t,_,done⟩ := run (source A k) B (valueAt A k) hx hn hb
    rw [finish_correct] at done
    exact ⟨t+1,Prefix.specialize H _ _ _ done⟩
  choose f hf using fun k => small_budget k (P k) (fun A => total k _ A)
  refine ⟨fun k => f k+1,q*c,q*(p+2)+q+1,?_⟩
  intro k
  refine ⟨P k,hfin,?_⟩
  intro N A
  by_cases large : threshold k≤N
  · have hn : 2≤N := (le_max_left ..).trans large
    obtain ⟨sx,nx,wx,ex⟩ := hp A k large
    let B := budget N k c p
    have old : N^p≤B := le_max_left ..
    have one (b : ℕ) (hb : b<num (source A k)) :
        ∃ t≤B,RunsAt M A k b t := by
      obtain ⟨t,r,cost⟩ := (call A k b hb).2 wx
      exact ⟨t,(Nat.le_floor cost).trans (le_max_right ..),r⟩
    obtain ⟨t,ht,out⟩ := run (source A k) B (valueAt A k) (sx.trans old) (nx.trans old)
      (fun b h => ⟨(ex b h).1.trans old,(ex b h).2.1.trans old,
        (ex b h).2.2.trans (Nat.pow_le_pow_right (by decide) old),one b h⟩)
    rw [finish_correct] at out
    refine ⟨t+1,Prefix.specialize H _ _ _ out,?_⟩
    rw [max_eq_right hn]
    have it := batch_rate hn k c p q
    have rr := (show ((t+1:ℕ):ℝ) ≤ ((q*(B+2)^q+1:ℕ):ℝ) by exact_mod_cast Nat.succ_le_succ ht).trans it
    apply rr.trans
    rw [mul_div_assoc]
    apply le_mul_of_one_le_left (by positivity)
    exact_mod_cast (by omega : 1≤f k+1)
  · obtain ⟨t,ht,out⟩ := hf k A (by omega)
    refine ⟨t,out,?_⟩
    have le : (t:ℝ)≤((f k+1:ℕ):ℝ) := by exact_mod_cast (ht.trans (Nat.le_succ _))
    apply le.trans
    apply le_mul_of_one_le_right (by positivity)
    apply Real.one_le_rpow
    · exact_mod_cast (by omega : 1≤max 2 N)
    · positivity

end PermanentMod
