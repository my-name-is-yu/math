import Core.GridHostClean
import Mathlib.Data.Fintype.Pigeonhole
namespace CyclicGrid.HostGraph
open Function Relation
noncomputable section
open Classical
variable {V : Type*} [Fintype V] (E : V → V → Prop)
abbrev Reach (x y : V) := ReflTransGen E x y
def Local (F : V → V) := ∀ {x y z},E x y → E x z → F y=F z → y=z
def Preserves (F : V → V) := ∀ {x y},E x y → E (F x) (F y)

private theorem idempotent_power (F : V → V) : ∃ m,0<m ∧ ∀ y,F^[m] (F^[m] y)=F^[m] y := by
  obtain ⟨i,j,hne,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => F^[i])
  have go (i j : ℕ) (lt : i<j) (eq : F^[i]=F^[j]) : ∃ m,0<m ∧ ∀ y,F^[m] (F^[m] y)=F^[m] y := by
    let d:=j-i
    have dp:0<d:=by dsimp [d];omega
    have periodicAt (k t : ℕ) (hk : i≤k) : F^[k+t*d]=F^[k] := by
      induction t with
      | zero => simp
      | succ t ih =>
        have one : F^[(k+t*d-i)+j]=F^[(k+t*d-i)+i] := by
          simp only [iterate_add,←eq]
        have a : (k+t*d-i)+j=k+(t+1)*d := by rw [Nat.add_mul,one_mul];dsimp [d] at *;omega
        have b : (k+t*d-i)+i=k+t*d := by omega
        rwa [a,b,ih] at one
    let m:=(i+1)*d
    have hm : i+1≤m := by simpa [m] using Nat.mul_le_mul_left (i+1) dp
    refine ⟨m,by omega,fun y => ?_⟩
    rw [←iterate_add_apply]
    exact congrFun (periodicAt m (i+1) (by omega)) y
  rcases lt_or_gt_of_ne hne with h|h
  · exact go _ _ h eq
  · exact go _ _ h eq.symm

theorem local_onto {F : V → V} (sym : Symmetric E) (edge : Preserves E F) (inj : Local E F)
    (x : V) (move : Reach E x (F x)) :
    ∀ y,E (F x) y → ∃ z,E x z ∧ F z=y := by
  have iter (m : ℕ) : Preserves E (F^[m]) ∧ Local E (F^[m]) := by
    induction m with
    | zero => exact ⟨fun h=>h,fun _ _ e=>e⟩
    | succ m ih => exact ⟨fun h=>ih.1 (edge h),fun h g eq=>inj h g (ih.2 (edge h) (edge g) eq)⟩
  have trip (m : ℕ) : Reach E x (F^[m] x) := by
    induction m with
    | zero => exact .refl
    | succ m ih =>
      exact ih.trans (move.lift (F^[m]) (fun _ _ h => (iter m).1 h))
  obtain ⟨m,pos,idemp⟩ := idempotent_power F
  have spread {u v} (fixed : F^[m] u=u) (e : E u v) : F^[m] v=v := by
    have ez := (iter m).1 e
    rw [fixed] at ez
    exact ((iter m).2 e ez (idemp v).symm).symm
  have back {u v} (path : Reach E u v) : F^[m] v=v → F^[m] u=u := by
    induction path with
    | refl => exact id
    | tail _ e ih => exact fun fixed => ih (spread fixed (sym e))
  have fixx:=back (trip m) (idemp x)
  have fixFx : F^[m] (F x)=F x := by rw [←iterate_succ_apply,iterate_succ_apply',fixx]
  intro y hy
  have fixy:=spread fixFx hy
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  refine ⟨F^[d] y,?_,?_⟩
  · have z:=(iter d).1 hy
    rwa [←iterate_succ_apply,fixx] at z
  · exact (iterate_succ_apply' F d y).symm.trans fixy

end
end CyclicGrid.HostGraph
