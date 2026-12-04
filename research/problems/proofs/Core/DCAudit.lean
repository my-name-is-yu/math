import Core.DCAuditJets
namespace DCAudit
noncomputable section
open Matrix Polynomial Module
variable {k : Type*} [Field k] [Infinite k] {n m r : ℕ}
abbrev Sq (n : ℕ) (k : Type*) := ModFourDC.Sq n k

/-- Precisely the bounded-rank space estimate used in the size theorem. -/
def BoundedRank (k : Type*) [Field k] (n : ℕ) :=
  ∀ H : Submodule k (Sq n k), (∀ x ∈ H, 2 ≤ n - x.rank) → finrank k H ≤ n*(n-2)

/-- External geometric dichotomy. This is a proposition, not an axiom of the project. -/
def Dichotomy (k : Type*) [Field k] (n m : ℕ) :=
  ∀ (A : Sq m k) (F : Sq n k →ₗ[k] Sq m k),
    (∀ x,(A+F x).det=x.det) →
    (∀ x,¬ 2 ≤ m - (A+F x).rank) ∨
    (∀ x, (2 ≤ m - (A+F x).rank) ↔ 2 ≤ n - x.rank)

omit [Infinite k] in
private theorem line_eval_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A H : Mat ι k) (t : k) :
    (line A H).det.eval t=(A+t • H).det := by
  change (evalRingHom t) (line A H).det=_
  rw [(evalRingHom t).map_det]; exact congrArg det (eval_line A H t)

theorem rep_lines {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Mat ι k) (F : Sq n k →ₗ[k] Mat ι k) (s : k)
    (rep : ∀ x,(A+F x).det=s*x.det) (x y : Sq n k) :
    (line (A+F x) (F y)).det=C s*(line x y).det := by
  apply Polynomial.funext; intro t
  rw [eval_mul,eval_C,line_eval_det,line_eval_det,←rep]
  simp [add_assoc]

theorem singular_subset (A : Sq m k) (F : Sq n k →ₗ[k] Sq m k) (rep : ∀ x,(A+F x).det=x.det)
    (x : Sq n k) (h : 2 ≤ m - (A+F x).rank) : 2 ≤ n - x.rank := by
  have rs := rep_lines A F 1 (by simpa using rep)
  have all := (rank_order (A+F x) 2).mpr (by simpa using h)
  simpa using (rank_order x 2).mp (fun y => by simpa [rs] using all (F y))

private def pickRow (F : Sq n k →ₗ[k] Mat (Border r) k) : Sq n k →ₗ[k] (Fin r → k) where
  toFun x i := F x edge (.inl i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private def pickCol (F : Sq n k →ₗ[k] Mat (Border r) k) : Sq n k →ₗ[k] (Fin r → k) where
  toFun x i := F x (.inl i) edge
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private theorem normalized_size (hn : 3≤n) (fl : BoundedRank k n)
    (F : Sq n k →ₗ[k] Mat (Border r) k) (s : k) (hs : s≠0)
    (rep : ∀ x,(normal+F x).det=s*x.det) : 2*n+1≤r+1 := by
  classical
  let T := (((dotProductEquiv k (Fin r)).toLinearMap).comp (pickRow F)).prod (pickCol F)
  have lin := rep_lines normal F s rep
  have high (y : Sq n k) : (X:k[X])^3 ∣ (line normal (F y)).det := by
    have ord := (rank_order (0:Sq n k) 3).mpr (by simpa using hn) y
    have eqn := lin 0 y
    simp only [map_zero,add_zero] at eqn
    rw [eqn]; exact dvd_mul_of_dvd_right ord _
  have corner (y : Sq n k) := corner_zero (F y) ((pow_dvd_pow X (by decide : 2≤3)).trans (high y))
  have null (x : Sq n k) : (T x).1 (T x).2=0 := quadratic_null (F x) (high x)
  have low (x : Sq n k) (hx : x ∈ LinearMap.ker T) : 2 ≤ n - x.rank := by
    change T x=0 at hx
    have hr : pickRow F x=0 := (dotProductEquiv k (Fin r)).injective (by
      rw [map_zero]; exact congrArg Prod.fst hx)
    have hc : pickCol F x=0 := congrArg Prod.snd hx
    have row (j : Border r) : ((normal+F x) : Mat (Border r) k) edge j=0 := by
      rcases j with j|j
      · simpa [normal,edge,pickRow] using congrFun hr j
      · fin_cases j; simpa [normal,edge] using corner x
    have col (i : Border r) : ((normal+F x) : Mat (Border r) k) i edge=0 := by
      rcases i with i|i
      · simpa [normal,edge,pickCol] using congrFun hc i
      · fin_cases i; simpa [normal,edge] using corner x
    have ord := (rank_order x 2).mp (fun y => by
      have z := double_factor (normal+F x) (F y) row col (corner y)
      have hd : (X:k[X])^2 ∣ (line (normal+F x) (F y)).det := ⟨_,z⟩
      rw [lin,(isUnit_iff_ne_zero.mpr hs |>.map (C : k →+* k[X])).dvd_mul_left] at hd
      exact hd)
    simpa using ord
  simpa using ModFourDC.regular_size (by omega : 2≤n) T null (fl _ low)

/-- A regular origin suffices. The field need only be infinite. -/
theorem regular_origin (hn : 3≤n) (fl : BoundedRank k n) (A : Sq m k)
    (F : Sq n k →ₗ[k] Sq m k) (rep : ∀ x,(A+F x).det=x.det)
    (hreg : m - A.rank≤1) : 2*n+1 ≤ m := by
  classical
  have hpos : 0<n := by omega
  let : NeZero n := ⟨by omega⟩
  have hz : A.det=0 := by simpa using rep 0
  have one := (rank_order A 1).mp (fun H => by
    rw [pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,line_eval_det]; simpa using hz)
  simp only [Fintype.card_fin] at one
  have hd : Fintype.card (Fin m) - A.rank=1 := by simp only [Fintype.card_fin]; omega
  obtain ⟨P,Q,e,hP,hQ,he⟩ := A.exists_rank_normal_form
  generalize hg : Fintype.card (Fin m) - A.rank=d at e he
  have dd : d=1 := hg.symm.trans hd
  clear hg
  subst d
  let G : Sq n k →ₗ[k] Mat (Border A.rank) k := {
    toFun x := (P*F x*Q).submatrix e.symm e.symm
    map_add' x y := by simp [mul_add,add_mul]; rfl
    map_smul' t x := by simp; rfl }
  have base : (P*A*Q).submatrix e.symm e.symm=normal := by rw [he]; ext i j; simp [normal]
  have hG (x : Sq n k) : (normal+G x).det=(P.det*Q.det)*x.det := by
    have eqn : normal+G x=(P*(A+F x)*Q).submatrix e.symm e.symm := by
      rw [← base]; simp [G,mul_add,add_mul]; rfl
    rw [eqn,det_submatrix_equiv_self,det_mul,det_mul,rep]; ring
  have ans := normalized_size hn fl G _ (mul_ne_zero
    ((isUnit_iff_isUnit_det _).mp hP).ne_zero ((isUnit_iff_isUnit_det _).mp hQ).ne_zero) hG
  omega

theorem theoremA (hn : 3≤n) (fl : BoundedRank k n) (A : Sq m k)
    (F : Sq n k →ₗ[k] Sq m k) (rep : ∀ x,(A+F x).det=x.det)
    (regular : ∀ x, m - (A+F x).rank≤1) : 2*n+1 ≤ m :=
  regular_origin hn fl A F rep (by simpa using regular 0)

end
end DCAudit
