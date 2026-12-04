import HafnianSigns
import PermanentBorder
namespace HafnianMod
open Finset Matrix
variable {N : ℕ} {R : Type*} [CommRing R]
def baseMat (N : ℕ) : Matrix (Fin N) (Fin N) R := fun i j => if j=i.rev then 1 else 0
def direction (i : Fin N) : R := if i < i.rev then 1 else -1
theorem rev_ne (even : Even N) (i : Fin N) : i.rev≠i := by
  obtain ⟨h,hh⟩ := even
  intro he
  have e := congrArg Fin.val he
  simp only [Fin.val_rev] at e
  omega
theorem dir_rev (even : Even N) (i : Fin N) : direction i.rev = -(direction i : R) := by
  have hn := rev_ne even i
  rcases lt_or_gt_of_ne hn with h|h <;> simp [direction,Fin.rev_rev,h,h.not_gt]
theorem dir_sq (i : Fin N) : direction i * direction i = (1:R) := by
  unfold direction
  split <;> simp
theorem base_entry (even : Even N) (i j : Fin N) :
    skew (baseMat N) i j = if j=i.rev then (direction i : R) else 0 := by
  have nn := rev_ne even i
  by_cases h : j=i.rev
  · subst j
    rcases lt_or_gt_of_ne nn with h|h <;> simp [skew,baseMat,direction,h,h.not_gt]
  · have h' : i≠j.rev := fun hh => h (by rw [hh,Fin.rev_rev])
    simp [skew,baseMat,h,h']
theorem base_square (even : Even N) :
    skew (baseMat N) * skew (baseMat N) = -(1:Matrix (Fin N) (Fin N) R) := by
  ext i j
  simp only [Matrix.mul_apply,base_entry even,ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,if_true,
    Matrix.neg_apply,Matrix.one_apply,Fin.rev_rev,dir_rev even]
  by_cases h : j=i
  · subst j; simp [dir_sq]
  · simp [h,Ne.symm h]

def shifted (A : Matrix (Fin N) (Fin N) R) (z : R) := baseMat N + z • A
def standard (A : Matrix (Fin N) (Fin N) R) := -(skew (baseMat N)*skew A)
theorem skew_shifted (A : Matrix (Fin N) (Fin N) R) (z : R) :
    skew (shifted A z) = skew (baseMat N) + z • skew A := by
  ext i j
  simp only [skew,shifted,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  split_ifs <;> ring
theorem normal_form (even : Even N) (A : Matrix (Fin N) (Fin N) R) (z : R) :
    skew (shifted A z) = skew (baseMat N) * (1+z • standard A) := by
  rw [skew_shifted,mul_add,mul_one,Matrix.mul_smul]
  simp only [standard,mul_neg,←Matrix.mul_assoc,base_square even,neg_mul,one_mul,neg_neg]

def inverse (A : Matrix (Fin N) (Fin N) R) (z : R) (h : ℕ) :=
  PermanentMod.Border.neumann (standard A) z h * (-skew (baseMat N))
theorem inverse_shifted (even : Even N) (A : Matrix (Fin N) (Fin N) R)
    {z : R} {h : ℕ} (hz : z^h=0) : inverse A z h * skew (shifted A z)=1 := by
  rw [mul_eq_one_comm]
  rw [normal_form even,inverse,←Matrix.mul_assoc]
  rw [Matrix.mul_assoc (skew (baseMat N)),PermanentMod.Border.neumann_ok _ hz,mul_one,mul_neg,base_square even,neg_neg]

theorem pfOn_pair (A : Matrix (Fin N) (Fin N) R) {i j : Fin N} (h : i < j) :
    pfOn A {i,j}=A i j := by
  have one : matchings ({i,j} : Finset (Vertex N))={{(i,j)}} := by
    have up : upper ({i,j} : Finset (Vertex N))={(i,j)} := by
      ext e
      rcases e with ⟨a,b⟩
      simp only [mem_upper,mem_insert,mem_singleton,Prod.mk.injEq]
      grind
    ext M
    simp only [matchings,up,mem_filter,mem_powerset,subset_singleton_iff,mem_singleton]
    constructor
    · rintro ⟨rfl|rfl,hc⟩
      · have := hc i (mem_insert_self ..)
        simp at this
      · rfl
    · rintro rfl
      refine ⟨Or.inr rfl,fun v hv => ?_⟩
      rcases mem_insert.mp hv with rfl|hv
      · simp [filter_singleton,inc]
      · obtain rfl := mem_singleton.mp hv
        simp [filter_singleton,inc]
  have z : ¬cross ((i,j),(i,j)) := by simp [cross]
  simp [pfOn,signedLayer,one,sign,crossings,filter_singleton,z,mass]

def alter (A : Matrix (Fin N) (Fin N) R) (e : Edge N) (w : R) :
    Matrix (Fin N) (Fin N) R := fun i j => A i j + if (i,j)=e then w else 0
theorem update_pf (A U : Matrix (Fin N) (Fin N) R) (hu : U*skew A=1)
    (e : Edge N) (he : e.1 < e.2) (w : R) : pfOn (alter A e w) univ =
    pfOn A univ * (1-w*U e.1 e.2) := by
  let K : Finset (Edge N) := {e}
  have hp : Partial univ K := singleton_partial (mem_upper.mpr ⟨mem_univ _,mem_univ _,he⟩)
  let rest := fun M : Finset (Edge N) => mass A (M.erase e)
  have deltaM (M : Finset (Edge N)) : mass (alter A e w) M =
      mass A M + if e∈M then w*rest M else 0 := by
    by_cases em : e∈M
    · rw [if_pos em]
      have agree : mass (alter A e w) (M.erase e)=rest M := by
        apply prod_congr rfl
        intro a ha
        simp [alter,(mem_erase.mp ha).1]
      have s (D : Matrix (Fin N) (Fin N) R) : mass D M=D e.1 e.2 * mass D (M.erase e) :=
        (mul_prod_erase M _ em).symm
      rw [s,s A,agree]
      simp [alter,rest,add_mul]
    · simp only [if_neg em,add_zero]
      apply prod_congr rfl
      intro a ha
      simp [alter,ne_of_mem_of_not_mem ha em]
  let A₁ := fun i j => if (i,j)=e then (1:R) else A i j
  have child : prescribed A₁ univ K = -(U e.1 e.2 * pfOn A univ) := by
    have sign1 : (sign K : R)=1 := by
      have no : ¬cross (e,e) := by simp [cross]
      simp [K,sign,crossings,filter_singleton,no]
    have mc : mass A₁ K=1 := by simp [K,mass,A₁]
    have T : ends K={e.1,e.2} := by simp [K,ends]
    have cap : pfOn A₁ (univ\ends K)=pfOn A (univ\ends K) := by
      apply sum_congr rfl
      intro M hm
      simp only [empty_subset,if_true]
      congr 1
      apply prod_congr rfl
      intro c hc
      have sep := (mem_sdiff.mp (mem_upper.mp (((matching_iff ..).mp hm).1 hc)).1).2
      have ne : c≠e := fun h => sep (h ▸ (each_end (K:=K) (e:=e) (mem_singleton_self _)).1)
      simp [A₁,ne]
    rw [prescribed_complement A₁ hp,sign1,mc,one_mul,one_mul,cap]
    have hh := jacobi A U hu (ends K)
    change ambientSign (ends K) * pfOn A (univ\ends K)=_ at hh
    have eq : pfOn A (univ\ends K)=ambientSign (ends K) * (pfOn A univ*pfOn U (ends K)) := by
      rw [←hh,←mul_assoc,ambientSign_sq,one_mul]
    rw [eq,←mul_assoc,endpoint_phase hp,T,pfOn_pair U he]
    simp [K,mul_comm]
  have combin : pfOn (alter A e w) univ = pfOn A univ + w*prescribed A₁ univ K := by
    unfold pfOn signedLayer prescribed
    simp only [empty_subset,if_true,Finset.sum_filter,K,singleton_subset_iff,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro M hm
    rw [deltaM]
    by_cases em : e∈M
    · have eq : mass A₁ M=rest M := by
        change (∏ c∈M,A₁ c.1 c.2)=_
        rw [←mul_prod_erase M (fun c => A₁ c.1 c.2) em]
        simp only [A₁,Prod.mk.eta,if_true,one_mul]
        apply prod_congr rfl
        intro c hc
        simp [(mem_erase.mp hc).1]
      simp only [if_pos em,eq]
      ring
    · simp [em]
  rw [combin,child]
  ring
end HafnianMod
