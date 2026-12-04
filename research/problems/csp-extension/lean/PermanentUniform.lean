import UniformTerms
import UniformRate

noncomputable section
set_option maxHeartbeats 2200000
namespace PermanentMod.Uniform.Wire
open Finset Jobs Packed Incidence WeightedCSP WeightedCSP.Factors Groundwork Scalar
variable {N k : ℕ} (A : Square N ℤ)
local notation "x" => input k A

def atCode (i : Fin (N+1)) (j : Fin (codeCount k)) : ℤ :=
  if h : valid k j=true then
    let q := (acceptedEquiv k).symm ⟨j,h⟩
    value (Incidence.factors q (liftNat (evalB (Program.residues A k) k i))
      (liftNat (evalU (Program.residues A k) k i)))
  else value (emptyF N)

def atBatch (b : ℕ) : ℤ :=
  if h : b<(N+1)*codeCount k then
    let p := finProdFinEquiv.symm (⟨b,h⟩ : Fin ((N+1)*codeCount k))
    atCode A p.1 p.2 else 0

theorem at_coord (i : Fin (N+1)) (j : Fin (codeCount k)) : atBatch (k:=k) A (coord i j)=atCode A i j := by
  rw [atBatch,dif_pos (show coord i j<(N+1)*codeCount k from (finProdFinEquiv (i,j)).isLt)]
  change (fun p : Fin (N+1) × Fin (codeCount k) => atCode A p.1 p.2) (finProdFinEquiv.symm (finProdFinEquiv (i,j)))=_
  rw [Equiv.symm_apply_apply]

theorem at_index (i : Fin (N+1)) (q : Job k) :
    atCode A i (index q)=value (Incidence.factors q (liftNat (evalB (Program.residues A k) k i))
      (liftNat (evalU (Program.residues A k) k i))) := by
  rw [atCode,dif_pos (valid_index q)]
  change value (Incidence.factors ((acceptedEquiv k).symm ((acceptedEquiv k) q)) _ _)=_
  rw [Equiv.symm_apply_apply]

theorem coord_table (hk : 0<k) (i : Fin (N+1)) (j : Fin (codeCount k)) :
    ∃ t<k, ∃ F : Tables (4*t) N (6*t),OccurrenceLE F 3 ∧ BitsLE F (bits (x,coord i j)) ∧
    build (x,coord i j)=Raw.encode F (bits (x,coord i j)) ∧ atBatch (k:=k) A (coord i j)=value F := by
  have h := uncoord A i j
  simp only [bits,build,h.1,h.2,at_coord]
  by_cases ok : valid k j=true
  · obtain ⟨q,rfl⟩ := index_onto j ok
    exact ⟨_,q.1.isLt,_,Incidence.degree q _ _,table_bits A i q,table_build A i q,at_index A i q⟩
  · have bad : valid k j=false := Bool.eq_false_iff.mpr ok
    refine ⟨0,hk,emptyF N,?_,?_,empty_build A i j bad,?_⟩
    · intro v; exact Fin.elim0 v
    · intro r; exact Fin.elim0 r
    · rw [atCode,dif_neg ok]

theorem numerator_sum (hn : 2≤N) (hk : 0<k) :
    ((∑ b ∈ range (num x),weight (x,b)*atBatch A (k:=k) b : ℤ) : ZMod (modulus N k)) =
      (numerator (Program.residues A k) k : ℤ) := by
  have len : num x=(N+1)*codeCount k := by simp [num,show ¬N<2 by omega,hk.ne']
  rw [len,←Fin.sum_univ_eq_sum_range,←Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  have hz (i : Fin (N+1)) (j : Fin (codeCount k)) (bad : valid k j=false) :
      weight (x,coord i j)*atBatch (k:=k) A (coord i j)=0 := by simp [weight,(uncoord A i j).1,bad]
  have inner (i : Fin (N+1)) : (∑ j : Fin (codeCount k),weight (x,coord i j)*atBatch (k:=k) A (coord i j))=
      ∑ q : Job k,Jobs.answer (Program.residues A k) k i q := by
    rw [sum_codes _ (hz i)]
    apply sum_congr rfl; intro q _
    rw [at_coord,at_index,weighted_value]
  change ((∑ i : Fin (N+1), ∑ j : Fin (codeCount k),weight (x,coord i j)*atBatch (k:=k) A (coord i j) : ℤ):ZMod (modulus N k))=_
  simp_rw [inner]; push_cast
  exact (all_jobs (Program.residues A k) k).symm

theorem represents : Represents := by
  intro k N A hn _
  let src := input k A
  refine ⟨atBatch (k:=k) A,?_,?_⟩
  · intro b hb
    by_cases hk : k=0
    · simp [num,hk] at hb
    · have len : num src=(N+1)*codeCount k := by simp [src,num,show ¬N<2 by omega,hk]
      rw [len] at hb
      let r : Fin ((N+1)*codeCount k) := ⟨b,hb⟩
      obtain ⟨⟨i,j⟩,eq⟩ := finProdFinEquiv.surjective r
      have e : coord i j=b := congrArg Fin.val eq
      exact e ▸ coord_table A (by omega) i j
  · by_cases hk : k=0
    · subst k; simp [finish,Program.finish,output,show N≠1 by omega, Groundwork.toWord]
    · have h := (ZMod.intCast_eq_intCast_iff' ..).mp (numerator_sum A hn (Nat.pos_of_ne_zero hk))
      simp only [finish,Program.finish,core_k,core_n,core_m,if_neg (by omega : N≠0),if_neg (by omega : N≠1),output]
      apply congrArg (Groundwork.toWord k)
      rw [←Program.residue_per A k,←Scalar.decode (Program.residues A k) k]
      rw [←h,←Program.umod_eq _ (modulus_pos _ _)]
      rw [←Int.natCast_ediv,Int.toNat_natCast]

end PermanentMod.Uniform.Wire

namespace PermanentMod.Uniform
/-- One finite machine reads unary precision and the row-major residue matrix.
The constants are independent of both input parameters. -/
theorem permanent_mod_power_two_uniform : Target := target_of_represents Wire.represents
end PermanentMod.Uniform
