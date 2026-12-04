import HafnianTransport
import HafnianInterpolate
noncomputable section
namespace HafnianMod
open Finset
variable {N r k : ℕ} {R : Type*} [CommRing R]
def Good (F : Finset (Collision N)) := (∀ p∈F,cross p) ∧ fixedEdges F∈matchings (carrier F)
instance (F : Finset (Collision N)) : Decidable (Good F) := inferInstanceAs (Decidable (_ ∧ _))
theorem good_partial {F : Finset (Collision N)} (hg : Good F) : Partial univ (fixedEdges F) := by
  constructor
  · intro e he
    have h := mem_upper.mp (((matching_iff ..).mp hg.2).1 he)
    exact mem_upper.mpr ⟨mem_univ _,mem_univ _,h.2.2⟩
  · exact (partial_of_subset hg.2 (Subset.rfl)).2
theorem invalid_layer (A : Matrix (Fin N) (Fin N) R) {F : Finset (Collision N)}
    (hg : ¬Good F) : signedLayer A univ F=0 := by
  apply sum_eq_zero
  intro M hm
  apply if_neg
  intro hh
  obtain ⟨hc,hs⟩ := layer_condition.mp hh
  exact hg ⟨hc,partial_matches_ends (partial_of_subset hm hs)⟩
theorem good_map (f : Fin r ↪o Fin N) (F : Finset (Collision r)) :
    Good (F.map (collisions f)) ↔ Good F := by
  simp only [Good,carrier_map,fixed_map,match_map,forall_mem_map,cross_map]
abbrev Active (N k : ℕ) := {F : Finset (Collision N) // F.card < k ∧ Good F}
abbrev Shape (r k : ℕ) := {F : Finset (Collision r) // F.card < k ∧ Good F ∧ carrier F=univ}
abbrev Placement (r N : ℕ) := {x : Fin r → Fin N // StrictMono x}
def orderMap (x : Placement r N) : Fin r ↪o Fin N := OrderEmbedding.ofStrictMono x.val x.property
abbrev Placed (N k : ℕ) := (r : Fin (4*k+1)) × Shape r.val k × Placement r.val N

def place (p : Placed N k) : Active N k :=
  ⟨p.2.1.val.map (collisions (orderMap p.2.2)),by
    exact ⟨by simpa using p.2.1.property.1,(good_map ..).mpr p.2.1.property.2.1⟩⟩
theorem placed_carrier (r : Fin (4*k+1)) (F : Shape r.val k) (x : Placement r.val N) :
    carrier (place ⟨r,F,x⟩).val=univ.map (orderMap x).toEmbedding := by
  rw [place,carrier_map,F.property.2.2]
theorem place_inj : Function.Injective (place (N:=N) (k:=k)) := by
  rintro ⟨r,F,x⟩ ⟨s,G,y⟩ he
  have hc := congrArg (fun a : Active N k => carrier a.val) he
  rw [placed_carrier,placed_carrier] at hc
  have hc' := congrArg card hc
  simp only [card_map,card_univ,Fintype.card_fin] at hc'
  obtain rfl : r=s := Fin.ext hc'
  have xy : orderMap x = orderMap y := by
    let T := univ.map (orderMap y).toEmbedding
    have cardT : T.card=r.val := by simp [T]
    trans T.orderEmbOfFin cardT
    · apply orderEmbOfFin_unique'
      intro i
      rw [←show univ.map (orderMap x).toEmbedding=T from hc]
      exact mem_map_of_mem _ (mem_univ i)
    · symm
      apply orderEmbOfFin_unique'
      intro i
      exact mem_map_of_mem _ (mem_univ i)
  have xy' : x=y := Subtype.ext (funext fun i => congrArg (fun e : Fin r.val ↪o Fin N => e i) xy)
  subst y
  have same : F=G := Subtype.ext ((map_injective _) (congrArg Subtype.val he))
  cases same
  rfl
theorem place_surj : Function.Surjective (place (N:=N) (k:=k)) := by
  intro a
  let T := carrier a.val
  have hb := touched_bound a.val
  have hk := a.property.1
  let r : Fin (4*k+1) := ⟨T.card,by dsimp [T,carrier]; omega⟩
  let f : Fin r.val ↪o Fin N := T.orderEmbOfFin rfl
  have image : univ.map f.toEmbedding=T := map_orderEmbOfFin_univ T rfl
  let F := preSet (collisions f) a.val
  have up : F.map (collisions f)=a.val := lift_collisions f image.symm
  have all : carrier F=univ := (map_injective f.toEmbedding) (by rw [←carrier_map,up,image])
  have good : Good F := (good_map f F).mp (by rw [up]; exact a.property.2)
  have small : F.card < k := by rw [←up,card_map] at hk; exact hk
  refine ⟨⟨r,⟨F,small,good,all⟩,⟨f,f.strictMono⟩⟩,Subtype.ext up⟩
def placeEquiv (N k : ℕ) := Equiv.ofBijective (place (N:=N) (k:=k)) ⟨place_inj,place_surj⟩

def shapeSign {r k : ℕ} (F : Shape r k) (L : Finset (Edge r)) : ℤ :=
  (-2:ℤ)^F.val.card * (-1:ℤ)^(fixedEdges F.val).card * sign (fixedEdges F.val) * sign L
def localVal (A U : Matrix (Fin N) (Fin N) R) (K L : Finset (Edge r)) (x : Fin r→Fin N) :=
  (∏ e∈K,A (x e.1) (x e.2)) * ∏ e∈L,U (x e.1) (x e.2)

theorem placed_value (A U : Matrix (Fin N) (Fin N) R) (hu : U*skew A=1)
    (r : Fin (4*k+1)) (F : Shape r.val k) (x : Placement r.val N) :
    let C := (place ⟨r,F,x⟩).val
    (-2:R)^C.card*signedLayer A univ C =
      ∑ L∈matchings (univ : Finset (Fin r.val)),
        (shapeSign F L : R) * pfOn A univ * localVal A U (fixedEdges F.val) L x.val := by
  let f := orderMap x
  let C := (place ⟨r,F,x⟩).val
  have good := (place ⟨r,F,x⟩).property.2
  dsimp only
  rw [layer_formula A U hu good.1 (good_partial good)]
  change (-2:R)^(F.val.map (collisions f)).card * (_ * _ * _ * pfOn A univ * pfOn U (carrier C))=_
  rw [show carrier C=univ.map f.toEmbedding from placed_carrier ..,pf_map,mul_sum]
  simp only [place,fixed_map,card_map,sign_map,mass_map,mul_sum]
  apply sum_congr rfl
  intro L _
  simp [shapeSign,localVal,sign,f,orderMap]
  ring

theorem shapes_sum (A U : Matrix (Fin N) (Fin N) R) (hu : U*skew A=1) (k : ℕ) :
    truncated k A = ∑ r : Fin (4*k+1), ∑ F : Shape r.val k, ∑ L∈matchings univ,
      (shapeSign F L : R)*pfOn A univ * ∑ x : Placement r.val N,localVal A U (fixedEdges F.val) L x.val := by
  classical
  let val := fun a : Active N k => (-2:R)^a.val.card*signedLayer A univ a.val
  have restrict : truncated k A=∑ a : Active N k,val a := by
    unfold truncated
    change _ = ∑ a : Active N k,(-2:R)^a.val.card*signedLayer A univ a.val
    rw [←Finset.sum_subtype (p:=fun F : Finset (Collision N) => F.card < k ∧ Good F) (univ.filter (fun F : Finset (Collision N) => F.card < k ∧ Good F)) (by simp) (fun F => (-2:R)^F.card*signedLayer A univ F)]
    simp only [sum_filter]
    apply sum_congr rfl
    intro F _
    by_cases h : Good F <;> simp [h,invalid_layer A]
  rw [restrict,←Equiv.sum_comp (placeEquiv N k),Fintype.sum_sigma]
  apply sum_congr rfl
  intro r _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro F _
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  exact placed_value A U hu r F x
end HafnianMod
