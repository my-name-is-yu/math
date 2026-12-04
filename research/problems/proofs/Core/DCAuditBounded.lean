import Core.DCAudit

namespace DCAudit
noncomputable section
open Matrix Polynomial Module Finset
variable {k : Type*} [Field k] [Infinite k] {n r d : ℕ}

/-- Take all r pivot indices and one more row or column. -/
private def select (j : Fin d) : Border r → Fin r ⊕ Fin d :=
  Sum.elim Sum.inl (fun _ => Sum.inr j)

private theorem compression {E : Type*} [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    (G : E →ₗ[k] Mat (Fin r ⊕ Fin d) k) (hinj : Function.Injective G)
    (bound : ∀ x, (normal+G x).rank ≤ r) : finrank k E ≤ r*r + r*d := by
  classical
  have small (x : E) (i j : Fin d) :
      (line normal ((G x).submatrix (select i) (select j))).det=0 := by
    apply Polynomial.funext; intro t
    change (evalRingHom t) _ = _
    rw [(evalRingHom t).map_det]; simp only [eval_zero]
    have ev := eval_line (normal : Mat (Border r) k) ((G x).submatrix (select i) (select j)) t
    change ((line normal ((G x).submatrix (select i) (select j))).map (evalRingHom t)).det=0
    rw [ev]
    have b := (rank_submatrix_le (normal+G (t • x)) (select i) (select j)).trans (bound _)
    have eqn : normal+t • (G x).submatrix (select i) (select j)=
        (normal+G (t • x)).submatrix (select i) (select j) := by
      ext a b; cases a <;> cases b <;> simp [normal,select]
    rw [eqn]; by_contra h
    have hh := rank_of_det_ne_zero h
    simp [Border] at hh b
    omega
  have corner (x : E) (i j : Fin d) : G x (.inr i) (.inr j)=0 :=
    corner_zero ((G x).submatrix (select i) (select j)) (by rw [small x i j]; exact dvd_zero _)
  have pair (x : E) (j : Fin d) :
      (∑ i : Fin r,G x (.inr j) (.inl i)*G x (.inl i) (.inr j))=0 :=
    quadratic_null _ (by rw [small x j j]; exact dvd_zero _)
  let u : E →ₗ[k] (Fin d × Fin r → k) := {
    toFun x p := G x (.inr p.1) (.inl p.2)
    map_add' _ _ := by ext; simp
    map_smul' _ _ := by ext; simp }
  let v : E →ₗ[k] (Fin d × Fin r → k) := {
    toFun x p := G x (.inl p.2) (.inr p.1)
    map_add' _ _ := by ext; simp
    map_smul' _ _ := by ext; simp }
  let T := ((dotProductEquiv k _).toLinearMap.comp u).prod v
  have null (x : E) : (T x).1 (T x).2=0 := by
    change ∑ p : Fin d × Fin r, G x (.inr p.1) (.inl p.2)*G x (.inl p.2) (.inr p.1)=0
    rw [Fintype.sum_prod_type]; simp [pair]
  let D : LinearMap.ker T →ₗ[k] Sq r k := {
    toFun x := (G x.val).submatrix Sum.inl Sum.inl
    map_add' _ _ := by ext; simp
    map_smul' _ _ := by ext; simp }
  have injD : Function.Injective D := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro x hx; apply Subtype.ext; apply hinj
    have hker : T x.val=0 := x.property
    have h1 : u x.val=0 := (dotProductEquiv k _).injective (by rw [map_zero]; exact congrArg Prod.fst hker)
    have h2 : v x.val=0 := congrArg Prod.snd hker
    change G x.val=G 0
    rw [map_zero]; ext i j; rcases i with i|i <;> rcases j with j|j
    · exact congrFun (congrFun hx i) j
    · exact congrFun h2 (j,i)
    · exact congrFun h1 (i,j)
    · exact corner x.val i j))
  have c := LinearMap.finrank_le_finrank_of_injective injD
  have b := ModFourDC.row_column_bound T null
  have s := T.finrank_range_add_finrank_ker
  simp [Sq,ModFourDC.Sq,Module.finrank_matrix,Nat.mul_comm d r] at c b
  omega

/-- Bounded-rank square matrix spaces over an infinite field, proved by bordering a
maximal pivot minor. -/
theorem bounded_space (H : Submodule k (Sq n k)) (s : ℕ) (h : ∀ x ∈ H,x.rank ≤ s) :
    finrank k H ≤ n*s := by
  classical
  let ranks := (range (n+1)).filter fun i => ∃ x : H,x.val.rank=i
  have ne : ranks.Nonempty := ⟨0,by simp [ranks]; exact ⟨0,by simp⟩⟩
  let r := ranks.max' ne
  have hr := ranks.max'_mem ne
  obtain ⟨v,hv⟩ := (mem_filter.mp hr).2
  have high (x : H) : x.val.rank ≤ v.val.rank := by
    rw [hv]; apply le_max'; simp [ranks]; exact ⟨x.val.rank_le_width, x.val,x.property,rfl⟩
  obtain ⟨P,Q,e,hP,hQ,base⟩ := v.val.exists_rank_normal_form
  let G : H →ₗ[k] Mat (Fin v.val.rank ⊕ Fin (Fintype.card (Fin n)-v.val.rank)) k := {
    toFun x := (P*x.val*Q).submatrix e.symm e.symm
    map_add' _ _ := by simp [mul_add,add_mul]; rfl
    map_smul' _ _ := by simp; rfl }
  have norm : G v=normal := by change (P*v.val*Q).submatrix _ _=_; rw [base]; ext i j; simp [normal]
  have rg (x : H) : (G x).rank=x.val.rank := by
    change ((P*x.val*Q).submatrix e.symm e.symm).rank=_
    simp only [rank_submatrix,rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hQ),
      rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hP)]
  have inj : Function.Injective G := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro x hx
    have eqn : P*x.val*Q=0 := by
      ext i j; simpa [G] using congrFun (congrFun hx (e i)) (e j)
    have heq := congrArg (fun Z => P⁻¹*Z*Q⁻¹) eqn
    simp only [mul_zero,zero_mul,← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hP),one_mul] at heq
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hQ),mul_one] at heq
    exact Subtype.ext heq))
  have cl := compression G inj (fun x => by rw [← norm,←map_add,rg]; exact high _)
  have le := v.val.rank_le_width
  have lim := h v.val v.property
  simp only [Fintype.card_fin] at cl
  calc finrank k H ≤ v.val.rank*v.val.rank+v.val.rank*(n-v.val.rank) := cl
       _ = n*v.val.rank := by rw [← Nat.mul_add,Nat.add_sub_of_le le,Nat.mul_comm]
       _ ≤ n*s := Nat.mul_le_mul_left n lim

theorem flanders (n : ℕ) : BoundedRank k n := fun H h =>
  bounded_space H (n-2) (fun x hx => by have := h x hx; omega)

theorem size (hn : 3≤n) (A : Sq m k) (F : Sq n k →ₗ[k] Sq m k)
    (rep : ∀ x,(A+F x).det=x.det) (regular : ∀ x,m - (A+F x).rank≤1) :
    2*n+1 ≤ m := theoremA hn (flanders n) A F rep regular

end
end DCAudit
