import Core.Av321Readout
namespace Av321Compiler
open Classical
variable {R : Type*} [CommRing R]
private theorem flat_bound {α β : Type*} (xs : List α) (f : α → List β) (B : ℕ)
    (h : ∀ a∈xs, (f a).length≤B) :
    (xs.flatMap f).length≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have hh := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have := h x (by simp); omega

theorem boardSize_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    boardSize A ≤ n*n + (2*(n*n)+1+n^3*(8*(n*n)+2))*(n*n+1) := by
  have hh : (holes n).length≤n*n := by simpa [holes] using List.length_filter_le (fun i => i%n != 0) (List.range (n*n))
  have hprep : (preparation n).length≤n*n := by
    unfold preparation
    apply le_trans (flat_bound _ _ n ?_) (by simp)
    intro i hi; simp
  have hp : (pairs n).length≤n^3 := by
    unfold pairs
    apply le_trans (flat_bound _ _ (n*n) ?_) (by simp; ring_nf; rfl)
    intro j hj
    apply le_trans (flat_bound _ _ n ?_) (by simp)
    intro i hi
    simpa using List.length_filter_le (fun k => decide (i<k)) (List.range n)
  have he : ((pairs n).flatMap fun z => exclude (R:=R) z.1 z.2).length≤n^3*(8*(n*n)+2) := by
    apply le_trans (flat_bound _ _ _ ?_) (Nat.mul_le_mul_right _ hp)
    intro z hz
    obtain ⟨j,i,k,_,_,hy⟩ := pairs_spec.mp (by simpa using hz)
    have hy' : z.2 < n*n := by
      rw [hy]; unfold packed
      have p := Nat.mul_le_mul_right n k.isLt
      rw [Nat.succ_mul] at p; have := j.isLt; omega
    have bound (l : List ℕ) : (l.flatMap (adjacent (R:=R))).length≤l.length*4 :=
      flat_bound _ _ _ (fun _ _ => by simp [adjacent])
    have p := bound (route z.1 z.2)
    have q := bound (route z.1 z.2).reverse
    unfold exclude
    simp only [List.length_append,List.length_cons,List.length_nil]
    have bl : (route z.1 z.2).length = z.2-z.1-1 := by simp [route]
    simp only [List.length_reverse, bl] at p q
    omega
  unfold boardSize
  apply Nat.add_le_add hh (Nat.mul_le_mul_right _ ?_)
  simp only [program,List.length_append,List.length_map,List.length_reverse,List.length_cons,List.length_nil]
  omega
end Av321Compiler
