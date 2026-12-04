import HafnianBudget
import PermanentFinite
import PermanentPrefix

noncomputable section
namespace HafnianMod
open WeightedCSP Groundwork Turing Finset Wire
open PermanentMod.Program (bounded integer)
private theorem small_budget (k : ℕ) (M : TM2ComputableAux Bool Bool)
    (run : ∀ {N} (A : Matrix (Fin N) (Fin N) ℤ), ∃ t,Wrap.Outputs M (PermanentMod.input k A) (output k A) t) :
    ∃ f : ℕ, ∀ {N} (A : Matrix (Fin N) (Fin N) ℤ), N<threshold k → ∃ t≤f,Wrap.Outputs M (PermanentMod.input k A) (output k A) t := by
  classical
  let I := (n : Fin (threshold k)) × Matrix (Fin n.val) (Fin n.val) (Fin (2^k))
  let T (p : I) := (run (integer p.2)).choose
  refine ⟨∑ p : I,T p,?_⟩
  intro N A hn
  let p : I := ⟨⟨N,hn⟩,bounded A k⟩
  refine ⟨T p,single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ p),?_⟩
  have r := (run (integer (bounded A k))).choose_spec
  change Wrap.Outputs M _ _ (T p) at r
  rw [PermanentMod.Program.canonical,PermanentMod.Program.same_input] at r
  simpa only [output,←show residues A k=PermanentMod.Program.residues A k from rfl,residue_haf] using r

/-- A finite-alphabet ordinary machine for each precision. It reads one square
residue matrix and outputs the hafnian modulo 2^k within the specified rate. -/
theorem hafnian_mod_power_two : TimeClaim := by
  classical
  obtain ⟨p,hp⟩ := overhead build_poly weight_poly (md_poly PolyT.id')
  obtain ⟨M,fin,c,call⟩ := counter p
  obtain ⟨H,hfin,q,run⟩ := PermanentMod.Batch.machine M fin num build weight finish num_poly build_poly weight_poly finish_poly
  let P (k : ℕ) := PermanentMod.Prefix.machine H (programData k)
  have total (k N : ℕ) (A : Matrix (Fin N) (Fin N) ℤ) : ∃ t,Wrap.Outputs (P k) (PermanentMod.input k A) (output k A) t := by
    obtain ⟨B,hx,hn,hb⟩ := finite_budget M A k (fun b h => (call A k b h).1)
    obtain ⟨t,_,done⟩ := run (source A k) B (valueAt A k) hx hn hb
    rw [finish_ok] at done
    exact ⟨t+1,PermanentMod.Prefix.specialize H _ _ _ done⟩
  choose f hf using fun k => small_budget k (P k) (fun A => total k _ A)
  refine ⟨fun k => f k+1,q*c,q*(p+2)+q+1,?_⟩
  intro k
  refine ⟨P k,hfin,?_⟩
  intro N A _symmetry
  by_cases large : threshold k≤N
  · have hn : 2≤N := (le_max_left ..).trans large
    obtain ⟨sx,nx,wx,ex⟩ := hp A k large
    let B := PermanentMod.Program.budget N k c p
    have old : N^p≤B := le_max_left ..
    have one (b : ℕ) (hb : b<num (source A k)) :
        ∃ t≤B,RunsAt M A k b t := by
      obtain ⟨t,r,cost⟩ := (call A k b hb).2 wx
      exact ⟨t,(Nat.le_floor cost).trans (le_max_right ..),r⟩
    obtain ⟨t,ht,out⟩ := run (source A k) B (valueAt A k) (sx.trans old) (nx.trans old)
      (fun b h => ⟨(ex b h).1.trans old,(ex b h).2.1.trans old,
        (ex b h).2.2.trans (Nat.pow_le_pow_right (by decide) old),one b h⟩)
    rw [finish_ok] at out
    refine ⟨t+1,PermanentMod.Prefix.specialize H _ _ _ out,?_⟩
    rw [max_eq_right hn]
    have it := PermanentMod.Program.batch_rate hn k c p q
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

end HafnianMod
