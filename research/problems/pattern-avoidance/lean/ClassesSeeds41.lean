import ClassesSign41
namespace PermanentMod.Frame41
open Equiv Event40 Finset
noncomputable section
open scoped Classical
variable {n k : ℕ}
abbrev dec3 : Perm (Fin 3) := Fin.revPerm
def pair4 : Perm (Fin 4) := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
abbrev Avoid (τ : Perm (Fin k)) (p : Perm (Fin n)) := ¬ Occ τ p

theorem seed321 (p : Perm (Fin n)) : Avoid dec3 p ↔ Order38.free321 p := by
  apply not_congr
  constructor
  · rintro ⟨u,mu,h⟩
    exact ⟨u 0,u 1,u 2,mu (by decide),mu (by decide),(h 2 1).mp (by decide),(h 1 0).mp (by decide)⟩
  · rintro ⟨i,j,l,ij,jl,bl,bj⟩
    let u : Fin 3 → Fin n := ![i,j,l]
    refine ⟨u,?_,?_⟩
    · exact Fin.strictMono_iff_lt_succ.mpr (by intro a; fin_cases a <;> assumption)
    · intro a b; fin_cases a <;> fin_cases b <;>
        simp [u,dec3,Fin.revPerm] <;> omega

theorem seed2143 (p : Perm (Fin n)) : Avoid pair4 p ↔ Schedule.avoids2143 p := by
  apply not_congr
  constructor
  · rintro ⟨u,mu,h⟩
    exact ⟨u 0,u 1,u 2,u 3,mu (by decide),mu (by decide),mu (by decide),
      (h 1 0).mp (by decide),(h 3 2).mp (by decide),(h 0 3).mp (by decide)⟩
  · rintro ⟨i,j,l,m,ij,jl,lm,bj,bm,bi⟩
    let u : Fin 4 → Fin n := ![i,j,l,m]
    refine ⟨u,?_,?_⟩
    · exact Fin.strictMono_iff_lt_succ.mpr (by intro a; fin_cases a <;> assumption)
    · intro a b; fin_cases a <;> fin_cases b <;>
        simp [u,pair4,Equiv.swap_apply_def] <;> omega

def flip (p : Perm (Fin n)) := p.trans Fin.revPerm
theorem flip_occ (τ : Perm (Fin k)) (p : Perm (Fin n)) :
    Occ (flip τ) (flip p) ↔ Occ τ p := by
  constructor <;> rintro ⟨u,mu,h⟩ <;> refine ⟨u,mu,fun i j => ?_⟩ <;>
    simpa only [flip,Equiv.trans_apply,Fin.revPerm_apply,Fin.rev_lt_rev] using h j i

def reflect (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => A i j.rev
theorem reflect_transfer (τ : Perm (Fin k)) (A : Matrix (Fin n) (Fin n) ℤ) :
    perAvoid (Avoid (flip τ)) (reflect A)=perAvoid (Avoid τ) A ∧
    detAvoid (Avoid (flip τ)) (reflect A)=((Fin.revPerm (n:=n)).sign:ℤ)*detAvoid (Avoid τ) A := by
  let e : Perm (Perm (Fin n)) := Equiv.mulLeft (Fin.revPerm (n:=n))
  have ev (p) : e p=flip p := rfl
  have w (p : Perm (Fin n)) (i) : reflect A i (flip p i)=A i (p i) := by simp [reflect,flip]
  have g (p : Perm (Fin n)) : Avoid (flip τ) (flip p) ↔ Avoid τ p := not_congr (flip_occ ..)
  constructor
  · unfold perAvoid; rw [←Equiv.sum_comp e]; simp only [ev,g,w]; apply sum_congr rfl; intro p _; by_cases h : Avoid τ p <;> simp [h]
  · unfold detAvoid; rw [←Equiv.sum_comp e,Finset.mul_sum]; apply sum_congr rfl; intro p _
    rw [ev,g]; simp only [w]; split <;> simp [flip,Perm.sign_trans,mul_assoc,mul_left_comm]

theorem reflect_sparse (A : Matrix (Fin n) (Fin n) ℤ) (h : SparseBinary A) :
    SparseBinary (reflect A) := by
  refine ⟨fun i j => h.1 i j.rev,fun i => ?_,fun j => h.2.2 j.rev⟩
  apply (card_le_card (t:=(univ.filter fun j => A i j≠0).image Fin.rev) _).trans
      (card_image_le.trans (h.2.1 i))
  intro j hj; exact mem_image.mpr ⟨j.rev,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,j.rev_rev⟩
#print axioms seed2143
#print axioms reflect_transfer
end
end PermanentMod.Frame41
