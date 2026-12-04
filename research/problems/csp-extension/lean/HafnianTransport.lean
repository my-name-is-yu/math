import HafnianSigns
import Mathlib.Data.Finset.Sort
namespace HafnianMod
open Finset
variable {N r : ℕ} {R : Type*} [CommRing R]
def pairEmb {α β : Type*} (f : α ↪ β) : (α×α) ↪ (β×β) :=
  ⟨fun e => (f e.1,f e.2),fun _ _ h => Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))⟩
abbrev edges (f : Fin r ↪o Fin N) := pairEmb f.toEmbedding
abbrev collisions (f : Fin r ↪o Fin N) := pairEmb (edges f)
def carrier (F : Finset (Collision N)) := ends (fixedEdges F)

theorem ended_map (f : Fin r ↪o Fin N) (K : Finset (Edge r)) :
    ends (K.map (edges f))=(ends K).map f.toEmbedding := by
  ext v
  simp only [ends,mem_union,mem_image,mem_map]
  constructor
  · rintro (⟨_,⟨e,he,rfl⟩,rfl⟩|⟨_,⟨e,he,rfl⟩,rfl⟩)
    · exact ⟨e.1,Or.inl ⟨e,he,rfl⟩,rfl⟩
    · exact ⟨e.2,Or.inr ⟨e,he,rfl⟩,rfl⟩
  · rintro ⟨v,(⟨e,he,rfl⟩|⟨e,he,rfl⟩),rfl⟩
    · exact Or.inl ⟨_,⟨e,he,rfl⟩,rfl⟩
    · exact Or.inr ⟨_,⟨e,he,rfl⟩,rfl⟩
theorem fixed_map (f : Fin r ↪o Fin N) (F : Finset (Collision r)) :
    fixedEdges (F.map (collisions f))=(fixedEdges F).map (edges f) := by
  ext e
  simp only [fixedEdges,mem_union,mem_image,mem_map]
  constructor
  · rintro (⟨_,⟨c,hc,rfl⟩,rfl⟩|⟨_,⟨c,hc,rfl⟩,rfl⟩)
    · exact ⟨c.1,Or.inl ⟨c,hc,rfl⟩,rfl⟩
    · exact ⟨c.2,Or.inr ⟨c,hc,rfl⟩,rfl⟩
  · rintro ⟨e,(⟨c,hc,rfl⟩|⟨c,hc,rfl⟩),rfl⟩
    · exact Or.inl ⟨_,⟨c,hc,rfl⟩,rfl⟩
    · exact Or.inr ⟨_,⟨c,hc,rfl⟩,rfl⟩
theorem carrier_map (f : Fin r ↪o Fin N) (F : Finset (Collision r)) :
    carrier (F.map (collisions f))=(carrier F).map f.toEmbedding := by
  rw [carrier,fixed_map,ended_map,carrier]
theorem cross_map (f : Fin r ↪o Fin N) (p : Collision r) : cross (collisions f p) ↔ cross p := by
  change (f _ < f _ ∧ f _ < f _ ∧ f _ < f _) ↔ _
  simp [cross]
theorem sign_map (f : Fin r ↪o Fin N) (K : Finset (Edge r)) :
    (sign (K.map (edges f)) : R)=sign K := by
  have eq : crossings (K.map (edges f))=(crossings K).map (collisions f) := by
    ext p
    simp only [crossings,mem_map,mem_filter,mem_product]
    constructor
    · rintro ⟨⟨⟨e,he,h₁⟩,⟨b,hb,h₂⟩⟩,hp⟩
      have ee : collisions f (e,b)=p := Prod.ext h₁ h₂
      exact ⟨(e,b),⟨⟨he,hb⟩,(cross_map f _).mp (ee ▸ hp)⟩,ee⟩
    · rintro ⟨p,⟨⟨ha,hb⟩,hc⟩,rfl⟩
      exact ⟨⟨⟨_,ha,rfl⟩,⟨_,hb,rfl⟩⟩,(cross_map f _).mpr hc⟩
  simp [sign,eq]
theorem match_map (f : Fin r ↪o Fin N) (K : Finset (Edge r)) (S : Finset (Vertex r)) :
    K.map (edges f) ∈ matchings (S.map f.toEmbedding) ↔ K∈matchings S := by
  have incs (v : Fin r) : (K.map (edges f)).filter (inc (f v)) = (K.filter (inc v)).map (edges f) := by
    rw [filter_map]
    congr 1
    apply filter_congr
    intro e _
    change (f e.1=f v ∨ f e.2=f v) ↔ _
    simp [inc]
  have upperMap (e : Edge r) : edges f e ∈ upper (S.map f.toEmbedding) ↔ e∈upper S := by
    simp only [mem_upper]
    change (f.toEmbedding e.1 ∈ _ ∧ f.toEmbedding e.2 ∈ _ ∧ f e.1 < f e.2) ↔ _
    simp
  rw [matching_iff,matching_iff]
  constructor
  · rintro ⟨hs,hc⟩
    refine ⟨fun e he => (upperMap e).mp (hs (mem_map_of_mem _ he)),fun v hv => ?_⟩
    simpa [incs] using hc (f v) (mem_map_of_mem _ hv)
  · rintro ⟨hs,hc⟩
    constructor
    · intro e he
      obtain ⟨a,ha,heq⟩ := mem_map.mp he
      rw [←heq]
      exact (upperMap a).mpr (hs ha)
    · intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
      change ((K.map (edges f)).filter (inc (f v))).card=1
      simp [incs,hc v hv]
theorem mass_map (A : Matrix (Fin N) (Fin N) R) (f : Fin r ↪o Fin N) (K : Finset (Edge r)) :
    mass A (K.map (edges f)) = ∏ e∈K,A (f e.1) (f e.2) := by simp [mass,pairEmb]

def preSet {α β : Type*} [Fintype α] [DecidableEq β] (f : α ↪ β) (T : Finset β) :=
  univ.filter (fun i => f i∈T)
theorem map_preSet {α β : Type*} [Fintype α] [DecidableEq β] (f : α ↪ β) (T : Finset β)
    (h : ∀ j∈T,∃ i,f i=j) : (preSet f T).map f=T := by
  ext j
  simp only [preSet,mem_map,mem_filter,mem_univ,true_and]
  grind
theorem lift_edge (f : Fin r ↪o Fin N) {T : Finset (Vertex r)} {e : Edge N}
    (a : e.1∈T.map f.toEmbedding) (b : e.2∈T.map f.toEmbedding) :
    ∃ e',edges f e'=e := by
  obtain ⟨a,_,ha⟩ := mem_map.mp a
  obtain ⟨b,_,hb⟩ := mem_map.mp b
  exact ⟨(a,b),Prod.ext ha hb⟩
theorem lift_matching (f : Fin r ↪o Fin N) {M : Finset (Edge N)} {T : Finset (Vertex r)}
    (hm : M∈matchings (T.map f.toEmbedding)) :
    (preSet (edges f) M).map (edges f)=M := by
  apply map_preSet
  intro e he
  have hh := mem_upper.mp (((matching_iff ..).mp hm).1 he)
  exact lift_edge f hh.1 hh.2.1
theorem pf_map (A : Matrix (Fin N) (Fin N) R) (f : Fin r ↪o Fin N) (T : Finset (Vertex r)) :
    pfOn A (T.map f.toEmbedding) =
      ∑ M∈matchings T,(sign M : R) * ∏ e∈M,A (f e.1) (f e.2) := by
  simp only [pfOn,signedLayer,empty_subset,if_true]
  symm
  apply sum_bij (fun M _ => M.map (edges f))
  · exact fun M hm => (match_map f M T).mpr hm
  · exact fun _ _ _ _ hh => (map_injective _) hh
  · intro M hm
    have hh := lift_matching f hm
    exact ⟨_,(match_map f _ _).mp (by rwa [hh]),hh⟩
  · intro M _
    rw [sign_map,mass_map]
theorem lift_collisions (f : Fin r ↪o Fin N) {F : Finset (Collision N)} {T : Finset (Vertex r)}
    (hc : carrier F = T.map f.toEmbedding) : (preSet (collisions f) F).map (collisions f)=F := by
  apply map_preSet
  intro p hp
  have edge {e : Edge N} (he : e∈fixedEdges F) : ∃ e',edges f e'=e := by
    obtain ⟨a,b⟩ := each_end he
    change e.1∈carrier F at a
    change e.2∈carrier F at b
    exact lift_edge f (hc ▸ a) (hc ▸ b)
  obtain ⟨a,ha⟩ := edge (mem_union_left _ (mem_image_of_mem Prod.fst hp))
  obtain ⟨b,hb⟩ := edge (mem_union_right _ (mem_image_of_mem Prod.snd hp))
  exact ⟨(a,b),Prod.ext ha hb⟩
end HafnianMod
