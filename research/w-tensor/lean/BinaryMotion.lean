import BinaryPointCount
import BinaryCritical
open scoped BigOperators Polynomial
open Polynomial
universe u
namespace WTensor.BinaryCover
noncomputable section
open scoped Classical
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]

private theorem ev_image (φ : A →ₐ[K] K) (z : A) (p : K[X]) :
    φ (aeval z p) = p.eval (φ z) := by
  simpa using (Polynomial.aeval_algHom_apply φ z p).symm

/-- A polynomial secant can be evaluated at a ring point even when its
    displacement is a zero divisor. Its residue is the usual derivative. -/
private theorem secant (φ : A →ₐ[K] K) (z : A) (p : K[X]) :
    ∃ D : A, aeval z p - algebraMap K A (φ (aeval z p)) =
      D*(z-algebraMap K A (φ z)) ∧ φ D = p.derivative.eval (φ z) := by
  obtain ⟨b,h⟩ := X_sub_C_dvd_sub_C_eval (a := φ z) (p := p)
  refine ⟨aeval z b,?_,?_⟩
  · have id := congrArg (aeval z) h
    simpa [ev_image,mul_comm] using id
  · have deriv := congrArg (fun f : K[X] => f.derivative.eval (φ z)) h
    simpa [ev_image] using deriv.symm

private def Motion (φ : A →ₐ[K] K) (H t a : A) (d : K) : Prop :=
  ∃ v : A, H*(a-algebraMap K A (φ a)) = v*(t-algebraMap K A (φ t)) ∧ φ v=φ H*d

private theorem motion_mul {φ : A →ₐ[K] K} {H t a b : A} {u v : K}
    (ha : Motion φ H t a u) (hb : Motion φ H t b v) :
    Motion φ H t (a*b) (u*φ b + φ a*v) := by
  obtain ⟨y,hy,ry⟩ := ha
  obtain ⟨w,hw,rw'⟩ := hb
  refine ⟨y*b + algebraMap K A (φ a)*w,?_,?_⟩
  · simp only [map_mul]
    linear_combination b*hy + algebraMap K A (φ a)*hw
  · simp [ry,rw'];ring

private theorem motion_prod {I : Type*} [DecidableEq I] (s : Finset I) {φ : A →ₐ[K] K}
    {H t : A} (f : I → A) (d : I → K) (h : ∀ i ∈ s, Motion φ H t (f i) (d i)) :
    Motion φ H t (∏ i ∈ s, f i) (∑ i ∈ s, d i*∏ j ∈ s.erase i,φ (f j)) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.sum_empty];exact ⟨0,by simp,by simp⟩
  | insert x s hx ih =>
    rw [Finset.prod_insert hx,Finset.sum_insert hx,Finset.erase_insert hx]
    have e := motion_mul (h x (Finset.mem_insert_self ..)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
    rw [map_prod,Finset.mul_sum] at e
    convert e using 1
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have ne : i ≠ x := fun h => hx (h ▸ hi)
    rw [Finset.erase_insert_of_ne ne.symm,Finset.prod_insert (fun h => hx (Finset.mem_of_mem_erase h))]
    ring

private theorem motion_poly {φ : A →ₐ[K] K} {H t z : A} {d : K}
    (hz : Motion φ H t z d) (p : K[X]) :
    Motion φ H t (aeval z p) (p.derivative.eval (φ z)*d) := by
  obtain ⟨D,e,r⟩ := secant φ z p
  obtain ⟨v,hv,rv⟩ := hz
  refine ⟨D*v,?_,?_⟩
  · rw [e];linear_combination D*hv
  · simp [map_mul,r,rv];ring

private theorem pencil_secant (φ : A →ₐ[K] K) (t z : A) (g q : K[X])
    (loc : aeval z g = t*aeval z q) :
    ∃ D : A, D*(z-algebraMap K A (φ z))=aeval z q*(t-algebraMap K A (φ t)) ∧
      φ D = g.derivative.eval (φ z)-φ t*q.derivative.eval (φ z) := by
  obtain ⟨G,hg,rg⟩ := secant φ z g
  obtain ⟨Q,hq,rq⟩ := secant φ z q
  refine ⟨G-algebraMap K A (φ t)*Q,?_,?_⟩
  · rw [loc,map_mul,map_mul] at hg
    linear_combination -hg + algebraMap K A (φ t)*hq
  · simp [rg,rq]

/-- Full rank of the scalar cut along the pencil sheets forces reducedness
    in a finite generated fiber. The secant denominators are multiplied,
    never divided by an element of the coordinate ring. -/
theorem reduced_transverse_cut {I : Type u} [Fintype I] [IsAlgClosed K] [FiniteDimensional K A]
    (g q L P : I → K[X]) (e : K) (t : A) (z : I → A)
    (generate : Algebra.adjoin K (Set.range (fun v : Option I => v.elim t z))=⊤)
    (pencils : ∀ i, aeval (z i) (g i) = t*aeval (z i) (q i))
    (cut : (∏ i, aeval (z i) (L i)) = algebraMap K A e*t*∏ i,aeval (z i) (P i))
    (regular : ∀ φ : A →ₐ[K] K,
      let ev := fun i (h : K[X]) => h.eval (φ (z i))
      let dp := fun i => ev i (g i).derivative - φ t*ev i (q i).derivative
      let dir := fun i => ev i (q i)/dp i
      let along := fun a : I → K[X] => ∑ i, (ev i (a i).derivative*dir i) *
        ∏ j ∈ Finset.univ.erase i, ev j (a j)
      (∀ i, dp i ≠ 0) ∧ along L - e*((∏ i,ev i (P i))+φ t*along P) ≠ 0) : IsReduced A := by
  classical
  apply reduced_of_point_matrices _ generate
  intro φ
  let ev := fun i (p : K[X]) => p.eval (φ (z i))
  let dp := fun i => ev i (g i).derivative-φ t*ev i (q i).derivative
  let dir := fun i => ev i (q i)/dp i
  let along := fun a : I → K[X] => ∑ i, (ev i (a i).derivative*dir i) *
        ∏ j ∈ Finset.univ.erase i, ev j (a j)
  obtain ⟨nd,reg⟩ := regular φ
  choose D disp rd using fun i => pencil_secant φ t (z i) (g i) (q i) (pencils i)
  let H := ∏ i,D i
  let H' (i : I) := ∏ j ∈ Finset.univ.erase i,D j
  have split (i : I) : H = H' i*D i := (Finset.prod_erase_mul _ _ (Finset.mem_univ _)).symm
  have hn : φ H ≠ 0 := by
    change φ (∏ i,D i) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => rd i ▸ nd i
  have mz (i : I) : Motion φ H t (z i) (dir i) := by
    refine ⟨H' i*aeval (z i) (q i),?_,?_⟩
    · rw [split i,mul_assoc,disp i,mul_assoc]
    · rw [split i,map_mul,map_mul,ev_image,rd i]
      change _ = _*(dp i)*(ev i (q i)/dp i)
      have hi : dp i ≠ 0 := nd i
      field_simp [hi];dsimp only [ev];ring
  let prodA := fun a : I → K[X] => ∏ i,aeval (z i) (a i)
  let prodK := fun a : I → K[X] => ∏ i,ev i (a i)
  have prodφ (a : I → K[X]) : φ (prodA a)=prodK a := by simp [prodA,prodK,ev,ev_image]
  have mp (a : I → K[X]) : Motion φ H t (prodA a) (along a) := by
    have h := motion_prod Finset.univ (fun i => aeval (z i) (a i))
      (fun i => ev i (a i).derivative * dir i) (fun i _ => motion_poly (mz i) (a i))
    simpa only [ev_image,prodA,along,ev] using h
  have mt : Motion φ H t t 1 := ⟨H,rfl,by simp⟩
  obtain ⟨v,hv,rv⟩ := mp L
  obtain ⟨w,hw,rw'⟩ := motion_mul mt (mp P)
  let J := v-algebraMap K A e*w
  have jkill : J*(t-algebraMap K A (φ t))=0 := by
    change prodA L=algebraMap K A e*t*prodA P at cut
    rw [cut] at hv
    simp only [map_mul,φ.commutes] at hv
    simp only [map_mul] at hw
    change (v-algebraMap K A e*w)*_=0
    change H*(_-((algebraMap K A) e*(algebraMap K A) (φ t))*(algebraMap K A) (φ (prodA P)))=_ at hv
    linear_combination -hv + algebraMap K A e*hw
  have jn : φ J ≠ 0 := by
    have e : φ J=φ H*(along L-e*(prodK P+φ t*along P)) := by
      simp [J,rv,rw',prodφ];ring
    rw [e];exact mul_ne_zero hn reg
  let x := fun v : Option I => v.elim t z
  let M : Matrix (Option I) (Option I) A := Matrix.diagonal fun _ => H*J
  refine ⟨M,?_,?_⟩
  · ext i
    rw [Matrix.mulVec_diagonal]
    cases i with
    | none => change H*J*(t-algebraMap K A (φ t))=0;rw [mul_assoc,jkill,mul_zero]
    | some i =>
      obtain ⟨v,hv,_⟩ := mz i
      change H*J*(z i-algebraMap K A (φ (z i)))=0
      linear_combination J*hv + v*jkill
  · simp only [M,Matrix.det_diagonal,map_prod,map_mul]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => mul_ne_zero hn jn

#print axioms reduced_transverse_cut
end
end WTensor.BinaryCover
