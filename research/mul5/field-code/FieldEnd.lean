import Rank0
import Rank1
import Rank2
import Rank3
import Rank4
import Rank5
import Rank6
import Rank7
import CodeEnd
import RankOneBudget
namespace FieldCode.Field
open SevenInputLifts.Semantic
set_option maxRecDepth 16384
set_option maxHeartbeats 0
private theorem all_words (v : V) (nz : v ≠ 0) (d : Point) (nd : d ≠ 0) : differs v d = true := by
  have np : d.toFin.val ≠ 0 := fun h => nd (BitVec.eq_of_toNat_eq h)
  have cover : ∀ j : Fin 32, BitVec.ofFin (w := 5) j=0 ∨ BitVec.ofFin (w := 5) j=1 ∨ BitVec.ofFin (w := 5) j=2 ∨ BitVec.ofFin (w := 5) j=3 ∨ BitVec.ofFin (w := 5) j=4 ∨ BitVec.ofFin (w := 5) j=5 ∨ BitVec.ofFin (w := 5) j=6 ∨ BitVec.ofFin (w := 5) j=7 ∨ BitVec.ofFin (w := 5) j=8 ∨ BitVec.ofFin (w := 5) j=9 ∨ BitVec.ofFin (w := 5) j=10 ∨ BitVec.ofFin (w := 5) j=11 ∨ BitVec.ofFin (w := 5) j=12 ∨ BitVec.ofFin (w := 5) j=13 ∨ BitVec.ofFin (w := 5) j=14 ∨ BitVec.ofFin (w := 5) j=15 ∨ BitVec.ofFin (w := 5) j=16 ∨ BitVec.ofFin (w := 5) j=17 ∨ BitVec.ofFin (w := 5) j=18 ∨ BitVec.ofFin (w := 5) j=19 ∨ BitVec.ofFin (w := 5) j=20 ∨ BitVec.ofFin (w := 5) j=21 ∨ BitVec.ofFin (w := 5) j=22 ∨ BitVec.ofFin (w := 5) j=23 ∨ BitVec.ofFin (w := 5) j=24 ∨ BitVec.ofFin (w := 5) j=25 ∨ BitVec.ofFin (w := 5) j=26 ∨ BitVec.ofFin (w := 5) j=27 ∨ BitVec.ofFin (w := 5) j=28 ∨ BitVec.ofFin (w := 5) j=29 ∨ BitVec.ofFin (w := 5) j=30 ∨ BitVec.ofFin (w := 5) j=31 := by decide
  have cases : v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 ∨ v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 ∨ v=14 ∨ v=15 ∨ v=16 ∨ v=17 ∨ v=18 ∨ v=19 ∨ v=20 ∨ v=21 ∨ v=22 ∨ v=23 ∨ v=24 ∨ v=25 ∨ v=26 ∨ v=27 ∨ v=28 ∨ v=29 ∨ v=30 ∨ v=31 := (cover v.toFin).resolve_left nz
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (word1 d.toFin).resolve_left np
  · exact (word2 d.toFin).resolve_left np
  · exact (word3 d.toFin).resolve_left np
  · exact (word4 d.toFin).resolve_left np
  · exact (word5 d.toFin).resolve_left np
  · exact (word6 d.toFin).resolve_left np
  · exact (word7 d.toFin).resolve_left np
  · exact (word8 d.toFin).resolve_left np
  · exact (word9 d.toFin).resolve_left np
  · exact (word10 d.toFin).resolve_left np
  · exact (word11 d.toFin).resolve_left np
  · exact (word12 d.toFin).resolve_left np
  · exact (word13 d.toFin).resolve_left np
  · exact (word14 d.toFin).resolve_left np
  · exact (word15 d.toFin).resolve_left np
  · exact (word16 d.toFin).resolve_left np
  · exact (word17 d.toFin).resolve_left np
  · exact (word18 d.toFin).resolve_left np
  · exact (word19 d.toFin).resolve_left np
  · exact (word20 d.toFin).resolve_left np
  · exact (word21 d.toFin).resolve_left np
  · exact (word22 d.toFin).resolve_left np
  · exact (word23 d.toFin).resolve_left np
  · exact (word24 d.toFin).resolve_left np
  · exact (word25 d.toFin).resolve_left np
  · exact (word26 d.toFin).resolve_left np
  · exact (word27 d.toFin).resolve_left np
  · exact (word28 d.toFin).resolve_left np
  · exact (word29 d.toFin).resolve_left np
  · exact (word30 d.toFin).resolve_left np
  · exact (word31 d.toFin).resolve_left np

theorem scalar_lower (v : V) (nz : v ≠ 0) {k : Nat} (has : Realizable k (comp v coordinate)) : 5 ≤ k := by
  obtain ⟨g,built,len,target⟩ := has
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨d,nonzero,constant⟩ := four_radical built (by omega)
  have eq := constant (comp v coordinate) target (probe v d)
  simp only [scalar] at eq
  have different := all_words v nz d nonzero
  unfold differs at different
  have fail (a b c e : Bool) : (a ^^ b)=(c ^^ e) → (a ^^ b ^^ c ^^ e)=true → False := by decide +revert
  exact fail _ _ _ _ eq different

theorem pencil_bound {n : Nat} (f : Fin 5 → Fn n)
    (scalarCost : ∀ v : V, v ≠ 0 → ∀ k, Realizable k (comp v f) → 5 ≤ k)
    {g : List (Fn n)} (built : Circuit true g) (av : ∀ i, Available g (f i)) : 13 ≤ g.length := by
  obtain ⟨cs,size,cover⟩ := output_code built f av
  apply Nat.le_of_not_gt
  intro small
  let pad := List.replicate (12-cs.length) (0 : V)
  have length : (cs++pad).length = 12 := by simp [pad]; omega
  apply no_code _ length
  intro v nz
  have le := scalarCost v nz _ (cover v)
  rw [append_score]
  omega

theorem field_flat_lower {g : List (Fn 10)} (built : Circuit true g) (av : ∀ i, Available g (coordinate i)) :
    13 ≤ g.length := pencil_bound coordinate (fun v nz _ h => scalar_lower v nz h) built av

def input (i : Fin 10) : Fn 10 := fun p => (encode p).getLsbD i.val
def polys (k : Fin 9) : Fn 10 := match k.val with
  | 0 => (prod (input 0) (input 5))
  | 1 => (plus (prod (input 0) (input 6)) (prod (input 1) (input 5)))
  | 2 => (plus (plus (prod (input 0) (input 7)) (prod (input 1) (input 6))) (prod (input 2) (input 5)))
  | 3 => (plus (plus (plus (prod (input 0) (input 8)) (prod (input 1) (input 7))) (prod (input 2) (input 6))) (prod (input 3) (input 5)))
  | 4 => (plus (plus (plus (plus (prod (input 0) (input 9)) (prod (input 1) (input 8))) (prod (input 2) (input 7))) (prod (input 3) (input 6))) (prod (input 4) (input 5)))
  | 5 => (plus (plus (plus (prod (input 1) (input 9)) (prod (input 2) (input 8))) (prod (input 3) (input 7))) (prod (input 4) (input 6)))
  | 6 => (plus (plus (prod (input 2) (input 9)) (prod (input 3) (input 8))) (prod (input 4) (input 7)))
  | 7 => (plus (prod (input 3) (input 9)) (prod (input 4) (input 8)))
  | _ => (prod (input 4) (input 9))

private theorem inverse (p : Cube 10) : decode (encode p) = p := by
  rcases p with ⟨a,b,c,d,e,f,g,h,i,j,last⟩
  cases last
  have b0 : (encode ⟨a,b,c,d,e,f,g,h,i,j,()⟩)[0] = a := by
    change (BitVec.ofBoolListLE [a,b,c,d,e,f,g,h,i,j]).getLsbD 0 = a
    rw [BitVec.getLsbD_ofBoolListLE]; rfl
  have b1 : (encode ⟨a,b,c,d,e,f,g,h,i,j,()⟩)[1] = b := by
    change (BitVec.ofBoolListLE [a,b,c,d,e,f,g,h,i,j]).getLsbD 1 = b
    rw [BitVec.getLsbD_ofBoolListLE]; rfl
  have b2 : (encode ⟨a,b,c,d,e,f,g,h,i,j,()⟩)[2] = c := by
    change (BitVec.ofBoolListLE [a,b,c,d,e,f,g,h,i,j]).getLsbD 2 = c
    rw [BitVec.getLsbD_ofBoolListLE]; rfl
  have b3 : (encode ⟨a,b,c,d,e,f,g,h,i,j,()⟩)[3] = d := by
    change (BitVec.ofBoolListLE [a,b,c,d,e,f,g,h,i,j]).getLsbD 3 = d
    rw [BitVec.getLsbD_ofBoolListLE]; rfl
  have b4 : (encode ⟨a,b,c,d,e,f,g,h,i,j,()⟩)[4] = e := by
    change (BitVec.ofBoolListLE [a,b,c,d,e,f,g,h,i,j]).getLsbD 4 = e
    rw [BitVec.getLsbD_ofBoolListLE]; rfl
  have b5 : (encode ⟨a,b,c,d,e,f,g,h,i,j,()⟩)[5] = f := by
    change (BitVec.ofBoolListLE [a,b,c,d,e,f,g,h,i,j]).getLsbD 5 = f
    rw [BitVec.getLsbD_ofBoolListLE]; rfl
  have b6 : (encode ⟨a,b,c,d,e,f,g,h,i,j,()⟩)[6] = g := by
    change (BitVec.ofBoolListLE [a,b,c,d,e,f,g,h,i,j]).getLsbD 6 = g
    rw [BitVec.getLsbD_ofBoolListLE]; rfl
  have b7 : (encode ⟨a,b,c,d,e,f,g,h,i,j,()⟩)[7] = h := by
    change (BitVec.ofBoolListLE [a,b,c,d,e,f,g,h,i,j]).getLsbD 7 = h
    rw [BitVec.getLsbD_ofBoolListLE]; rfl
  have b8 : (encode ⟨a,b,c,d,e,f,g,h,i,j,()⟩)[8] = i := by
    change (BitVec.ofBoolListLE [a,b,c,d,e,f,g,h,i,j]).getLsbD 8 = i
    rw [BitVec.getLsbD_ofBoolListLE]; rfl
  have b9 : (encode ⟨a,b,c,d,e,f,g,h,i,j,()⟩)[9] = j := by
    change (BitVec.ofBoolListLE [a,b,c,d,e,f,g,h,i,j]).getLsbD 9 = j
    rw [BitVec.getLsbD_ofBoolListLE]; rfl
  simp only [decode,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9] <;> rfl

private theorem input_aff (i : Fin 10) : Affine (input i) := by
  intro u x
  rw [← inverse u,← inverse x]
  unfold delta input
  rw [← decode_add,encode_decode,encode_decode,shift_origin,encode_decode]
  have e : encode (origin 10) = 0 := rfl
  have z : (0 : Point).getLsbD i.val = false := @BitVec.getLsbD_zero 10 i.val
  rw [e,BitVec.getLsbD_xor,z]
  cases (encode u).getLsbD i.val <;> cases (encode x).getLsbD i.val <;> rfl

private theorem qadd {a b : Fn n} (ha : Quadratic a) (hb : Quadratic b) : Quadratic (plus a b) := by
  intro u
  have eq : delta u (plus a b) = plus (delta u a) (delta u b) := by
    funext x
    have sw (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide +revert
    exact sw ..
  rw [eq]
  exact affine_plus (ha u) (hb u)

theorem poly_quad (k : Fin 9) : Quadratic (polys k) := by
  have one (a b : Fin 10) := affine_product_quadratic (input_aff a) (input_aff b)
  have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [polys] <;> repeat first | apply qadd | exact one _ _

theorem field_from_polynomial {g : List (Fn 10)} (av : ∀ j, Available g (polys j)) :
    ∀ i, Available g (coordinate i) := by
  intro i
  have f0 : coordinate 0 = (plus (plus (polys 0) (polys 5)) (polys 8)) := by
    have chk : ∀ z : Fin 1024, coordinate 0 (decode (.ofFin z)) = (plus (plus (polys 0) (polys 5)) (polys 8)) (decode (.ofFin z)) := by
      simp only [coordinate,polys,plus,prod,input,encode_decode]
      decide +kernel
    funext p
    have inv : decode (BitVec.ofFin (encode p).toFin) = p := inverse p
    simpa only [inv] using chk (encode p).toFin
  have f1 : coordinate 1 = (plus (polys 1) (polys 6)) := by
    have chk : ∀ z : Fin 1024, coordinate 1 (decode (.ofFin z)) = (plus (polys 1) (polys 6)) (decode (.ofFin z)) := by
      simp only [coordinate,polys,plus,encode_decode]
      decide +kernel
    funext p
    have inv : decode (BitVec.ofFin (encode p).toFin) = p := inverse p
    simpa only [inv] using chk (encode p).toFin
  have f2 : coordinate 2 = (plus (plus (plus (polys 2) (polys 5)) (polys 7)) (polys 8)) := by
    have chk : ∀ z : Fin 1024, coordinate 2 (decode (.ofFin z)) = (plus (plus (plus (polys 2) (polys 5)) (polys 7)) (polys 8)) (decode (.ofFin z)) := by
      simp only [coordinate,polys,plus,prod,input,encode_decode]
      decide +kernel
    funext p
    have inv : decode (BitVec.ofFin (encode p).toFin) = p := inverse p
    simpa only [inv] using chk (encode p).toFin
  have f3 : coordinate 3 = (plus (plus (polys 3) (polys 6)) (polys 8)) := by
    have chk : ∀ z : Fin 1024, coordinate 3 (decode (.ofFin z)) = (plus (plus (polys 3) (polys 6)) (polys 8)) (decode (.ofFin z)) := by
      simp only [coordinate,polys,plus,prod,input,encode_decode]
      decide +kernel
    funext p
    have inv : decode (BitVec.ofFin (encode p).toFin) = p := inverse p
    simpa only [inv] using chk (encode p).toFin
  have f4 : coordinate 4 = (plus (polys 4) (polys 7)) := by
    have chk : ∀ z : Fin 1024, coordinate 4 (decode (.ofFin z)) = (plus (polys 4) (polys 7)) (decode (.ofFin z)) := by
      simp only [coordinate,polys,plus,encode_decode]
      decide +kernel
    funext p
    have inv : decode (BitVec.ofFin (encode p).toFin) = p := inverse p
    simpa only [inv] using chk (encode p).toFin
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · rw [f0]; exact (Available.add (Available.add (av 0) (av 5)) (av 8))
  · rw [f1]; exact (Available.add (av 1) (av 6))
  · rw [f2]; exact (Available.add (Available.add (Available.add (av 2) (av 5)) (av 7)) (av 8))
  · rw [f3]; exact (Available.add (Available.add (av 3) (av 6)) (av 8))
  · rw [f4]; exact (Available.add (av 4) (av 7))

theorem polynomial_quadratic_lower {g : List (Fn 10)} (built : Circuit false g)
    (quad : ∀ w ∈ g, Quadratic w) (av : ∀ j, Available g (polys j)) : 13 ≤ g.length := by
  obtain ⟨ds,flat,len,keep⟩ := flatten built quad
  rw [← len]
  exact field_flat_lower flat (fun i => keep _ (field_from_polynomial av i))

theorem field_quadratic_lower {g : List (Fn 10)} (built : Circuit false g)
    (quad : ∀ w ∈ g, Quadratic w) (av : ∀ i, Available g (coordinate i)) : 13 ≤ g.length := by
  obtain ⟨ds,flat,len,keep⟩ := flatten built quad
  rw [← len]
  exact field_flat_lower flat (fun i => keep _ (av i))

open EightInputLifts.RankOneBudget in
theorem polynomial_rank_one_budget {g : List (Fn 10)} (history : History g b)
    (aligned : Aligned g) (high : ∃ w ∈ g, ¬ Quadratic w) (av : ∀ j, Available g (polys j)) :
    15 ≤ g.length+b := by
  obtain ⟨ds,flat,len,keep⟩ := low_birth_bound history aligned high
  have lower := field_flat_lower flat (field_from_polynomial (fun j => keep _ (av j) (poly_quad j)))
  omega
#print axioms pencil_bound
#print axioms field_quadratic_lower
#print axioms polynomial_quadratic_lower
#print axioms polynomial_rank_one_budget
end FieldCode.Field
