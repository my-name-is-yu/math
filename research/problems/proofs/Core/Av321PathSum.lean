import Core.Av321Minor
import Core.Av321Readout
namespace Av321Compiler
open Finset Equiv
open Classical
noncomputable section
variable {R : Type*} [CommRing R]

def Op.valid (w : ℕ) : Op R → Prop
  | .two i .. => i+1<w
  | .diag _ => True

def paths (w : ℕ) : List (Op R) → (Mask → R) → Mask → R
  | [],f,s => f s
  | g::gs,f,s => ∑ t ∈ (range w).powerset, minor g s t * paths w gs f t

lemma flip_bounded {s : Mask} {w i : ℕ} (h : s⊆range w) (hi : i+1<w) :
    flip i s⊆range w := by
  intro j hj; rw [mem_flip] at hj
  have p := mem_range.mp (h hj)
  by_cases a : j=i <;> by_cases b : j=i+1 <;> simp_all [swap_apply_def] <;> omega

lemma sum_delta (w : ℕ) {s : Mask} (h : s⊆range w) (f : Mask → R) :
    (∑ t ∈ (range w).powerset, delta t s*f t) = f s := by simp [delta,mem_powerset.mpr h]

lemma contract (w : ℕ) (g : Op R) (s : Mask) (hs : s⊆range w) (hg : g.valid w) (f : Mask → R) :
    (∑ t∈(range w).powerset, minor g s t * f t)=g.pull f s := by
  simp_rw [minor_kernel]
  cases g with
  | diag e => simp only [Op.pull,mul_assoc,←mul_sum,sum_delta w hs]
  | two i a b c d =>
    have h' := flip_bounded hs hg
    by_cases a1 : i∈s <;> by_cases a2 : i+1∈s <;>
      simp only [Op.pull,a1,a2,if_true,if_false,add_mul,mul_assoc,sum_add_distrib,←mul_sum,
        sum_delta w hs,sum_delta w h']

theorem paths_run (w : ℕ) (p : List (Op R)) (hg : ∀ g∈p,g.valid w)
    (f : Mask → R) (s : Mask) (hs : s⊆range w) : paths w p f s = run p f s := by
  induction p generalizing s with
  | nil => rfl
  | cons g gs ih =>
    change (∑ t∈_, minor g s t * paths w gs f t)=_
    calc
      _ = ∑ t∈(range w).powerset, minor g s t * run gs f t := by
        apply sum_congr rfl; intro t ht; rw [ih (fun u hu => hg u (by simp [hu])) _ (mem_powerset.mp ht)]
      _ = _ := contract w g s hs (hg g (by simp)) _

lemma program_valid {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (g : Op R) (hg : g∈program A) :
    g.valid (n*n) := by
  have prep (i) (h : i∈preparation n) : i+1<n*n := by
    simp only [preparation,List.mem_flatMap,List.mem_range,List.mem_map] at h
    obtain ⟨k,hk,j,hj,rfl⟩ := h
    have hmul := Nat.mul_le_mul_right n hk
    rw [Nat.succ_mul] at hmul; omega
  have exc (x y : ℕ) (xy : x<y) (hy : y<n*n) (mem : g∈exclude (R:=R) x y) : g.valid (n*n) := by
    have rout (i) (hi : i∈route x y) : i+1<n*n := by
      simp only [route,List.mem_reverse,List.mem_map,List.mem_range] at hi
      obtain ⟨j,hj,rfl⟩ := hi; omega
    have adj (i) (hi : i∈route x y) (h : g∈adjacent (R:=R) i) : g.valid (n*n) := by
      have := rout i hi; simp only [adjacent,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl <;> exact this
    simp only [exclude,List.mem_append,List.mem_flatMap,List.mem_reverse,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with (⟨i,hi,h⟩|rfl|rfl)|⟨i,hi,h⟩
    · exact adj i hi h
    · change x+1<n*n; omega
    · change x+1<n*n; omega
    · exact adj i hi h
  simp only [program,List.mem_append,List.mem_map,List.mem_reverse,List.mem_flatMap,List.mem_singleton] at hg
  rcases hg with ((⟨i,hi,rfl⟩|rfl)|⟨xy,hm,hh⟩)|⟨i,hi,rfl⟩
  · exact prep i hi
  · trivial
  · obtain ⟨j,i,k,hik,hx,hy⟩ := pairs_spec.mp (by simpa using hm)
    apply exc xy.1 xy.2 _ _ hh
    · rw [hx,hy]; unfold packed; exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hik (Nat.zero_lt_of_lt j.isLt)) _
    · rw [hy]; unfold packed; have h := Nat.mul_le_mul_right n k.isLt; rw [Nat.succ_mul] at h; have := j.isLt; omega
  · exact prep i hi

theorem path_sum_exact {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    paths (n*n) (program A) (delta (home n n)) (home n n) = A.permanent := by
  rw [paths_run,program_exact]
  · exact program_valid A
  · intro z hz; obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.mul_lt_mul_of_pos_right (mem_range.mp hi) (Nat.zero_lt_of_lt (mem_range.mp hi)))
end
end Av321Compiler
