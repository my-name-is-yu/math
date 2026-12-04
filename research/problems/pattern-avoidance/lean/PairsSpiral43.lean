import Pairs43
namespace PermanentMod.Pairs43
open Equiv Event40 Event40.Schedule Frame41
noncomputable section
open scoped Classical
variable {n : ℕ}
def splitFrame (tail : Perm (Fin 2)) : Frame 2 :=
  ⟨⟨0,by decide⟩,⟨1,by decide⟩,tail⟩

theorem split_choose (s : ℤˣ) : ∃ tail : Perm (Fin 2),
    ((splitFrame tail).fill (1:Perm (Fin n))).sign=s := by
  let F := splitFrame (1:Perm (Fin 2))
  let a := F.row.split n
  let b := F.col.split n
  let swapper := Equiv.swap (0:Fin 2) 1
  have eq : (splitFrame swapper).fill (1:Perm (Fin n))=
      (F.fill (1:Perm (Fin n))).trans (b.permCongr (Equiv.sumCongr (1:Perm (Fin n)) swapper)) := by
    ext i; obtain ⟨j,rfl⟩ := a.surjective i
    cases j <;> simp [F,a,b,splitFrame,Frame.fill,Equiv.permCongr_apply]
  by_cases h : (F.fill (1:Perm (Fin n))).sign=s
  · exact ⟨1,h⟩
  · refine ⟨swapper,?_⟩
    rw [eq,Perm.sign_trans,Perm.sign_permCongr,Perm.sign_sumCongr,
       show swapper.sign=(-1) from Perm.sign_swap (by decide : (0:Fin 2)≠1)]
    rcases Int.units_eq_one_or ((F.fill (1:Perm (Fin n))).sign) with e|e <;>
      rcases Int.units_eq_one_or s with z|z <;> simp_all

def Interior (η : Perm (Fin 4)) := ∃ i j, η i < η 3 ∧ η 3 < η j

theorem split_safe (η : Perm (Fin 4)) (h : Interior η) (p : Perm (Fin n)) (tail : Perm (Fin 2)) :
    Occ η ((splitFrame tail).fill p) ↔ Occ η p := by
  refine ⟨?_,inside _⟩
  rintro ⟨u,mu,rel⟩
  let F := splitFrame tail
  have top : (u 3).val<n := by
    by_contra bad
    let y : Fin 2 := ⟨(u 3).val-n,by have := (u 3).isLt; omega⟩
    have hy : F.row.out n y=u 3 := by apply Fin.ext; simp [F,splitFrame,Gap.out,y]; omega
    obtain ⟨i,j,il,lj⟩ := h
    have a := (rel i 3).mp il
    have b := (rel 3 j).mp lj
    change F.fill p (u i)<F.fill p (u 3) at a
    change F.fill p (u 3)<F.fill p (u j) at b
    rw [←hy,Frame.outer] at a b
    have bound := (F.fill p (u j)).isLt
    change _ < (if (tail y).val<1 then (tail y).val else n+(tail y).val) at a
    change (if (tail y).val<1 then (tail y).val else n+(tail y).val) < _ at b
    have := (tail y).isLt
    split_ifs at a b <;> omega
  have allin (i : Fin 4) : (u i).val<n :=
    lt_of_le_of_lt (mu.monotone (Fin.le_last i)) top
  let w := fun i => (⟨(u i).val,allin i⟩ : Fin n)
  have hw (i) : F.row.inn (w i)=u i := Fin.ext (by simp [F,splitFrame,Gap.inn,w])
  refine ⟨w,fun _ _ ij => mu ij,fun i j => ?_⟩
  have z := rel i j; change _ ↔ F.fill p _ < F.fill p _ at z
  rwa [←hw,←hw,Frame.inner,Frame.inner,Gap.inn_lt] at z

def SpiralClass (p : Perm (Fin n)) := ∀ η : Perm (Fin 4),
  Classes39.Spiral.forbidden (fun i => (η i).val) → Interior η → Avoid η p

theorem spiral_sandwich {v m : ℕ} (s : Schedule v m) (targetSign : ℤˣ) :
    let n := s.nTw+2
    ∃ A : Matrix (Fin n) (Fin n) ℤ, SparseBinary A ∧
      ∀ C : Perm (Fin n) → Prop, (∀ p, SpiralClass p → C p) → (∀ p, C p → avoids3412 p) →
        perAvoid C A=(s.count:ℤ) ∧ detAvoid C A=(targetSign:ℤ)*s.count := by
  let p := s.spiralPerm
  let sg := (p zeroBit).sign
  obtain ⟨tail,hsg⟩ := split_choose (n:=s.nTw) (targetSign*sg)
  let F := splitFrame tail
  let B := binaryUnion (p zeroBit) (p (fun _=>true))
  refine ⟨F.board B,F.sparse B (union_sparse ..),?_⟩
  intro C lower upper
  have accept (x) : C (F.fill (p x)) ↔ s.independent x := by
    constructor
    · intro ok; apply (s.spiral_iff x).mp
      rintro ⟨i,j,k,l,ij,jk,kl,a,b,c⟩
      exact upper _ ok ⟨F.row.inn i,F.row.inn j,F.row.inn k,F.row.inn l,
        (F.row.inn_lt ..).mpr ij,(F.row.inn_lt ..).mpr jk,(F.row.inn_lt ..).mpr kl,
        by simpa using a,by simpa using b,by simpa using c⟩
    · intro ok; apply lower
      intro η forbid interior hit
      apply Classes39.Spiral.spiral_excludes (fun i => (η i).val) (fun i => (s.spiralPerm x i).val)
        (fun i => s.cell ((s.placedTw true x).symm i)) forbid _ ((split_safe η interior (p x) tail).mp hit)
      intro i j ij
      obtain ⟨p,rfl⟩ := (s.placedTw true x).surjective i
      obtain ⟨q,rfl⟩ := (s.placedTw true x).surjective j
      simp only [Equiv.symm_apply_apply,s.outputTw]
      change Classes39.Spiral.pairOK _ _ (decide (s.placedTw false x p<s.placedTw false x q))=true
      simp only [s.placed_lt]
      exact s.pair_rule x ok p q ((s.placed_lt ..).mp ij)
  have cnt := Lanes.count_signed s (fun q => C (F.fill q)) p s.spiral_injective s.spiral_decode accept s.spiral_common
  obtain ⟨a,b⟩ := F.transfer B (fun q => C (F.fill q)) C (fun _=>Iff.rfl)
  refine ⟨a.trans cnt.1,?_⟩
  change (F.fill (1:Perm (Fin s.nTw))).sign=targetSign*sg at hsg
  rw [b,hsg,cnt.2]
  change ((targetSign*sg : ℤˣ):ℤ)*((sg:ℤ)*s.count)=_
  rcases Int.units_eq_one_or sg with e|e <;> simp [e]

end
#print axioms split_safe
#print axioms spiral_sandwich
end PermanentMod.Pairs43
