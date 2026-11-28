import Std
namespace FieldCode
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev V := BitVec 5
def dot (a b : V) : Bool :=
  (a[0] && b[0]) ^^ (a[1] && b[1]) ^^ (a[2] && b[2]) ^^ (a[3] && b[3]) ^^ (a[4] && b[4])
def score (v : V) (xs : List V) : Nat := ((xs.filter (dot v))).length
def Good (xs : List V) : Prop := ∀ v : V, v ≠ 0 → 5 ≤ score v xs
theorem append_score (v : V) (xs ys : List V) : score v (xs++ys) = score v xs + score v ys := by
  simp [score]
theorem cons_score (v x : V) (xs : List V) : score v (x::xs) = (dot v x).toNat + score v xs := by
  cases e : dot v x <;> simp [score,e, Nat.add_comm]

private def change (u t x : V) := x ^^^ (if dot u x then t else 0)
private theorem dot_symm (x y : V) : dot x y = dot y x := by simp only [dot,Bool.and_comm]
theorem dot_add (x y z : V) : dot x (y ^^^ z) = (dot x y ^^ dot x z) := by
  simp only [dot,BitVec.getElem_xor,Bool.and_xor_distrib_left]
  simp only [Bool.xor_assoc,Bool.xor_left_comm]
private theorem dual (v u t x : V) : dot v (change u t x) = dot (change t u v) x := by
  have left_add (m k z : V) : dot (m ^^^ k) z = (dot m z ^^ dot k z) := by
    rw [dot_symm (m ^^^ k),dot_add,dot_symm z m,dot_symm z k]
  cases a : dot u x <;> cases b : dot t v <;>
    simp [change,a,b,left_add,dot_add,dot_symm v t]
private theorem nonzero (v u t : V) (vt : v ≠ 0) (ut : dot u t = false) :
    change t u v ≠ 0 := by
  cases b : dot t v
  · simpa [change,b] using vt
  · intro eq
    have e : v = u := by
      have eq' : v ^^^ u = 0 := by simpa [change,b] using eq
      exact BitVec.xor_eq_zero_iff.mp eq'
    rw [e,dot_symm,ut] at b
    contradiction
private theorem map_score (v u t : V) (xs : List V) :
    score v (xs.map (change u t)) = score (change t u v) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,cons_score,dual,ih]

theorem pivot {old rest : List V} {u : V} (self : dot u u = true)
    (zero : ∀ x ∈ old, dot u x = false) (h : Good (old++rest)) :
    ∃ tail : List V, tail.length+1 = rest.length ∧ Good ((u::old)++tail) := by
  have nu : u ≠ 0 := by rintro rfl; contradiction
  have first : score u old = 0 := by simpa [score,List.filter_eq_nil_iff] using zero
  have pick : ∃ x ∈ rest, dot u x = true := by
    apply Classical.byContradiction
    intro fail
    have no (y) (mem : y ∈ rest) : dot u y = false := by
      cases he : dot u y
      · rfl
      · exact (fail ⟨y,mem,he⟩).elim
    have z : score u rest = 0 := by simpa [score,List.filter_eq_nil_iff] using no
    have bad := h u nu
    rw [append_score,first,z] at bad
    omega
  obtain ⟨x,hx,pos⟩ := pick
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp hx
  let t := x ^^^ u
  have ortho : dot u t = false := by simp [t,dot_add,self,pos]
  have map_old : old.map (change u t) = old := by
    calc
      _ = old.map id := List.map_congr_left (fun y hy => by simp [change,zero y hy])
      _ = old := by simp
  have sing : change u t x = u := by simp [change,pos,t,← BitVec.xor_assoc]
  refine ⟨(pre++post).map (change u t),by simp; omega,?_⟩
  intro v hv
  have bound := h (change t u v) (nonzero v u t hv ortho)
  have parts : score (change t u v) (old++(pre++x::post)) =
      score v ((old++(pre++x::post)).map (change u t)) := (map_score ..).symm
  rw [parts] at bound
  simp only [List.map_append,List.map_cons,map_old,sing,append_score,cons_score] at bound ⊢
  omega


end FieldCode
