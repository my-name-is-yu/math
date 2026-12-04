import Core.DCLadderInput
import Core.DCLadderSchur
import Core.DCLadderMoments

namespace DCLadder
noncomputable section
open Matrix Polynomial Module LinearMap Finset DCAudit
variable {k : Type*} [Field k] [Infinite k] {n l r : ℕ}

private theorem det_two_sep (x : Sq 2 k) (h : ∀ y,(x+y).det=x.det+y.det) : x=0 := by
  have a := h !![0,0;0,1]
  have b := h !![0,0;1,0]
  have c := h !![0,1;0,0]
  have d := h !![1,0;0,0]
  simp [Matrix.det_fin_two,mul_add,add_mul] at a b c d
  ext i j; fin_cases i <;> fin_cases j <;> first | exact a | exact b | exact c | exact d

private theorem powers {V : Type*} [AddCommGroup V] [Module k V] (D : V →ₗ[k] V)
    (j : ℕ) (w : ModEightLadder.Pair k V) :
    ((ModEightLadder.transferLinear D)^j) w=(w.1.comp (D^j),(D^j) w.2) := by
  induction j generalizing w with
  | zero => ext <;> simp
  | succ j ih =>
    rw [pow_succ,Module.End.mul_apply,ih]
    apply Prod.ext
    · ext; change w.1 (D ((D^j) _))=w.1 ((D^(j+1)) _); rw [pow_succ']; rfl
    · change (D^j) (D w.2)=(D^(j+1)) w.2; rw [pow_succ]; rfl

/-- Dimension consumed by one internal block direction whose first nonzero
mixed polar contains a full two-by-two determinant. -/
theorem jet_bound (a h : Sq n k) (ha : 3 ≤ n-a.rank)
    (G : Sq n k →ₗ[k] Mat (Border r) k) (c : k) (hc : c≠0)
    (rep : ∀ x,(normal+G x).det=c*(a+x).det) (hh : h∈ker (boundary G))
    (J : Jet a h (l+1)) :
    2*finrank k (range (boundary G))+4*l ≤ 2*r := by
  let T := boundary G
  let W := range T
  let A := (G h).submatrix Sum.inl Sum.inl
  let D := A.toLin'
  let S := ModEightLadder.transferLinear D
  let B := dualProd k (Fin r → k)
  let u (y) : Row r k := (G y).submatrix Sum.inr Sum.inl
  let v (y) : Col r k := (G y).submatrix Sum.inl Sum.inr
  obtain ⟨corner,null,low⟩ := boundary_tests a ha G c hc rep
  change boundary G h=0 at hh
  have hr : row G h=0 := (dotProductEquiv k _).injective (by rw [map_zero]; exact congrArg Prod.fst hh)
  have hv : col G h=0 := congrArg Prod.snd hh
  have mom (y) := border_moments A (u y) (v y) (l+1) (c*J.Q y)
  have all (y) (s : k) :
      (fromBlocks (1+s • A) (v y) (u y) (0:Sq 1 k)).det=s^(l+1)*(c*J.Q y) := by
    have line := at_lines a G c rep (s • h) y
    have eqn : normal+G (s • h)=fromBlocks (1+s • A) 0 0 (0:Sq 1 k) := by
      rw [map_smul]; ext i j; rcases i with i|i <;> rcases j with j|j
      · rfl
      · fin_cases j; simp [normal,show G h (.inl i) edge=0 from congrFun hv i,edge] at *
      · fin_cases i; simp [normal,show G h edge (.inl j)=0 from congrFun hr j,edge] at *
      · fin_cases i; fin_cases j; change 0+s*G h edge edge=0; simp [corner]
    have form : G y=fromBlocks ((G y).submatrix Sum.inl Sum.inl) (v y) (u y) 0 := by
      ext i j; rcases i with i|i <;> rcases j with j|j <;> try rfl
      fin_cases i; fin_cases j; exact corner y
    rw [eqn] at line
    have test := congrArg (fun p : k[X] => p.coeff 2) line
    rw [form] at test
    simp only [second_border,coeff_C_mul,J.coeff] at test
    linear_combination test
  let M (j : ℕ) (y : Sq n k) := (T y).1 ((D^j) (T y).2)
  have val (j y) : (u y*A^j*v y) 0 0=M j y := by
    rw [Matrix.mul_assoc]
    dsimp only [M,D]
    rw [←Matrix.toLin'_pow]
    rfl
  have early (j : ℕ) (hj : j<l+1) (y : Sq n k) : M j y=0 := by rw [←val]; exact (mom y (all y)).1 j hj
  let scale := (-1:k)^(l+1+1)*c*J.scale
  have nz : scale≠0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp)) hc) J.nz
  have late (y : Sq 2 k) : M (l+1) (J.embed y)=scale*y.det := by
    rw [←val,(mom _ (all _)).2,J.test]; ring
  have polar (j : ℕ) (x y : Sq n k) :
      B ((S^j) (T x)) (T y)=M j (x+y)-M j x-M j y := by
    simp [B,S,M,powers,dualProd_apply_apply]; ring
  have nondeg : ker B=⊥ := separatingLeft_iff_ker_eq_bot.mp
    ((separatingLeft_dualProd k (Fin r → k)).mpr (Module.Free.chooseBasis k _).eval_injective)
  have count := moment_dimensions W B S (T.comp J.embed) l (fun x => ⟨J.embed x,rfl⟩)
    (fun x y => by simp [B,S,ModEightLadder.transferLinear,dualProd_apply_apply]) (by
      rintro j hj _ ⟨x,rfl⟩ _ ⟨y,rfl⟩; rw [polar]; simp [early j hj]) (by
      intro x hx; apply det_two_sep; intro y
      have hxy := hx y
      change B ((S^(l+1)) (T (J.embed x))) (T (J.embed y))=0 at hxy
      rw [polar,←map_add,late,late,late] at hxy
      apply mul_left_cancel₀ nz
      linear_combination hxy) nondeg
  simpa [W,T,ModEightLadder.Pair,Module.finrank_prod,Subspace.dual_finrank_eq,
    DCAudit.Sq,ModFourDC.Sq,finrank_matrix,Nat.mul_comm l 4,two_mul] using count
end
end DCLadder
