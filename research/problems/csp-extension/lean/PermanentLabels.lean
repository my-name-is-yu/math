import PermanentInversions
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Fintype.Perm

noncomputable section
namespace PermanentMod
open Finset
variable {N a : ℕ}

def vertices (F : Finset (Edge N)) := F.image Prod.fst ∪ F.image Prod.snd
theorem vertex_count (F : Finset (Edge N)) : (vertices F).card ≤ 2*F.card := by
  simpa [vertices,two_mul] using (Finset.card_union_le (F.image Prod.fst) (F.image Prod.snd)).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

abbrev labelings (F : Finset (Edge N)) (a : ℕ) := Fin a ≃ ↥(vertices F)

theorem labeling_count (F : Finset (Edge N)) (h : (vertices F).card=a) :
    Fintype.card (labelings F a) = a.factorial := by
  let e : Fin a ≃ ↥(vertices F) := (Fintype.equivFinOfCardEq (by simpa using h)).symm
  simpa [labelings] using Fintype.card_equiv e

def pullEdges (F : Finset (Edge N)) (l : labelings F a) : Finset (Edge a) :=
  univ.filter fun p => ((l p.1).val,(l p.2).val) ∈ F

def represented (E : Finset (Edge a)) (x : Fin a → Fin N) : Finset (Edge N) :=
  E.image fun p => (x p.1,x p.2)

theorem push_pull (F : Finset (Edge N)) (l : labelings F a) :
    represented (pullEdges F l) (fun i => (l i).val)=F := by
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hq).2
  · intro hp
    have hx : p.1 ∈ vertices F := mem_union_left _ (mem_image_of_mem _ hp)
    have hy : p.2 ∈ vertices F := mem_union_right _ (mem_image_of_mem _ hp)
    let q : Edge a := (l.symm ⟨p.1,hx⟩, l.symm ⟨p.2,hy⟩)
    exact mem_image.mpr ⟨q,by simpa [pullEdges,q] using hp,by simp [q]⟩

/-- A labelled edge pattern together with the actual distinct row indices.
Every label appears in the pattern. -/
@[ext] structure Placement (N a : ℕ) where
  edges : Finset (Edge a)
  full : vertices edges = univ
  rows : Fin a ↪ Fin N
deriving DecidableEq

instance : Fintype (Placement N a) :=
  Fintype.ofEquiv ({E : Finset (Edge a) // vertices E = univ} × (Fin a ↪ Fin N))
    { toFun := fun ⟨⟨E,he⟩,x⟩ => ⟨E,he,x⟩
      invFun := fun p => (⟨p.edges,p.full⟩,p.rows)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem vertices_image (E : Finset (Edge a)) (x : Fin a → Fin N) :
    vertices (represented E x) = (vertices E).image x := by
  ext i
  simp [vertices,represented,Finset.image_union,Finset.image_image,Function.comp_def]

def labelRows (F : Finset (Edge N)) (l : labelings F a) : Fin a ↪ Fin N :=
  l.toEmbedding.trans (Function.Embedding.subtype _)

theorem pull_full (F : Finset (Edge N)) (l : labelings F a) : vertices (pullEdges F l)=univ := by
  apply eq_univ_of_forall
  intro i
  have h := congrArg vertices (push_pull F l)
  rw [vertices_image] at h
  have mem : (l i).val ∈ (vertices (pullEdges F l)).image (fun j => (l j).val) := h.symm ▸ (l i).property
  obtain ⟨j,hj,eq⟩ := mem_image.mp mem
  rwa [(labelRows F l).injective eq] at hj

def fromLabel (F : Finset (Edge N)) (l : labelings F a) : Placement N a :=
  ⟨pullEdges F l,pull_full F l,labelRows F l⟩

def rowsEquiv (p : Placement N a) : labelings (represented p.edges p.rows) a :=
  Equiv.ofBijective (fun i => ⟨p.rows i, by rw [vertices_image,p.full]; simp⟩)
    ⟨fun _ _ h => p.rows.injective (congrArg Subtype.val h), by
      rintro ⟨v,hv⟩
      rw [vertices_image,p.full] at hv
      obtain ⟨i,_,hi⟩ := mem_image.mp hv
      exact ⟨i,Subtype.ext hi⟩⟩

@[simp] theorem rowsEquiv_val (p : Placement N a) (i) : (rowsEquiv p i).val=p.rows i := rfl

theorem rebuilt (p : Placement N a) : fromLabel _ (rowsEquiv p) = p := by
  have e : pullEdges (represented p.edges p.rows) (rowsEquiv p) = p.edges := by
    ext q
    simp only [pullEdges,mem_filter,mem_univ,true_and,represented,mem_image]
    exact ⟨fun ⟨j,hj,h⟩ => by
      have h1 := p.rows.injective (congrArg Prod.fst h)
      have h2 := p.rows.injective (congrArg Prod.snd h)
      simpa [Prod.ext h1 h2] using hj,fun h => ⟨q,h,rfl⟩⟩
  apply Placement.ext e
  rfl

/-- Exactly a! oriented placements above each edge set on a incident rows. -/
def fiberEquiv (F : Finset (Edge N)) :
    labelings F a ≃ {p : Placement N a // represented p.edges p.rows=F} where
  toFun l := ⟨fromLabel F l,push_pull F l⟩
  invFun p := p.property ▸ rowsEquiv p.val
  left_inv l := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    have transport (E G : Finset (Edge N)) (h : E=G) (w : labelings E a) :
        ((h ▸ w : labelings G a) i).val = (w i).val := by subst G; rfl
    exact transport _ _ _ _
  right_inv := by
    rintro ⟨p,rfl⟩
    exact Subtype.ext (rebuilt p)

theorem fiber_sum {R : Type*} [CommRing R] (F : Finset (Edge N))
    (h : (vertices F).card=a) (w : R) :
    (∑ _p : {p : Placement N a // represented p.edges p.rows=F}, w) = (a.factorial:R)*w := by
  simp only [sum_const,card_univ,nsmul_eq_mul]
  rw [← Fintype.card_congr (fiberEquiv F),labeling_count F h]

def valuation (a : ℕ) := a.factorial.factorization 2
def oddPart (a : ℕ) := ordCompl[2] a.factorial
theorem precision_bound {a t k : ℕ} (ha : a≤2*t) (ht : t<k) : k+valuation a≤3*k := by
  have h : valuation a≤a := by simpa [valuation] using Nat.factorization_factorial_le_div_pred Nat.prime_two a
  omega

theorem division (a k : ℕ) (z : ℤ) :
    let v := valuation a
    let r := ((a.factorial:ℤ)*z) % (2:ℤ)^(k+v)
    ((oddPart a : ZMod (2^k))⁻¹ * ((r / (2:ℤ)^v : ℤ) : ZMod (2^k))) = (z : ZMod (2^k)) := by
  intro v r
  have hom : (a.factorial:ℤ) = (2:ℤ)^v*(oddPart a:ℤ) := by
    exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self a.factorial 2).symm
  have eq : r / (2:ℤ)^v = ((oddPart a:ℤ)*z) % (2:ℤ)^k := by
    dsimp [r]
    rw [hom, mul_assoc, Nat.add_comm, pow_add,Int.mul_emod_mul_of_pos _ _ (by positivity)]
    exact Int.mul_ediv_cancel_left _ (by positivity)
  rw [eq]
  have unit : IsUnit (oddPart a : ZMod (2^k)) := (ZMod.isUnit_iff_coprime ..).mpr
    ((Nat.coprime_ordCompl Nat.prime_two a.factorial_ne_zero).symm.pow_right k)
  have modcast (w : ℤ) : ((w % (2:ℤ)^k : ℤ) : ZMod (2^k)) = w := by
    simpa using ZMod.intCast_mod w (2^k)
  rw [modcast,Int.cast_mul,Int.cast_natCast,←mul_assoc,ZMod.inv_mul_of_unit _ unit,one_mul]

end PermanentMod
