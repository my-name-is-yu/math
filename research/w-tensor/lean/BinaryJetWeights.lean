import BinaryCyclicRank

open scoped BigOperators Polynomial
open Polynomial

namespace WTensor.BinaryCover
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

omit [IsAlgClosed K] [CharZero K] in
private theorem rot_nonzero {c : ℕ} (hc : 0<c) (s : rotations K c) : s.val≠0 :=
  fun e => by simpa [e,zero_pow hc.ne'] using rotation_pow s

/-- Fourier coefficient on the c distinct rotations. The proof uses the
    cardinality of the roots to deduce the annihilator of this character. -/
theorem rotation_average {c : ℕ} (hc : 0<c) (k : ℤ) :
    (c : K)⁻¹ * ∑ z : rotations K c, z.val ^ k = if (c : ℤ) ∣ k then 1 else 0 := by
  classical
  split_ifs with divides
  · obtain ⟨l,rfl⟩ := divides
    simp only [zpow_mul,zpow_natCast,rotation_pow,one_zpow,Finset.sum_const,Finset.card_univ,
      rotations_card hc,nsmul_eq_mul,mul_one]
    exact inv_mul_cancel₀ (by exact_mod_cast hc.ne')
  · suffices sumzero : (∑ z : rotations K c, z.val ^k) = 0 by simp [sumzero]
    apply Classical.byContradiction
    intro nz
    apply divides <| dvd_of_all_rotations (K := K) hc k (fun z h => ?_)
    have zn : z ≠ 0 := fun hz => by simp [hz,zero_pow hc.ne'] at h
    have pn : ((X:K[X])^c-C 1) ≠ 0 := by
      intro e;have dd := congrArg natDegree e; rw [natDegree_X_pow_sub_C,natDegree_zero] at dd;omega
    let move (a : rotations K c) : rotations K c := ⟨z*a.val,
      (mem_rootSet_of_ne pn).mpr (by simp [mul_pow,h,rotation_pow])⟩
    have inj : Function.Injective move := fun _ _ eq => by
      apply Subtype.ext
      exact mul_left_cancel₀ zn (congrArg Subtype.val eq)
    let e := Equiv.ofBijective move ⟨inj,Finite.surjective_of_injective inj⟩
    have hh := Fintype.sum_equiv e (fun a => z^k * a.val^k) (fun a => a.val^k)
      (fun a => (mul_zpow z a.val k).symm)
    rw [← Finset.mul_sum] at hh
    exact mul_right_cancel₀ nz (hh.trans (one_mul _).symm)

def rotate (z : K) (P : K[X]) := P.comp (C z*X)

omit [IsAlgClosed K] [CharZero K] in
theorem rotate_coeff (z : K) (P : K[X]) (k : ℕ) : (rotate z P).coeff k = P.coeff k*z^k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [rotate,add_comp,coeff_add] at *;rw [hp,hq,add_mul]
  | monomial j a =>
    rw [rotate,← C_mul_X_pow_eq_monomial, mul_comp,C_comp,pow_comp,X_comp,mul_pow,← C_pow,
      ← mul_assoc,← C_mul,C_mul_X_pow_eq_monomial,coeff_monomial,coeff_C_mul,coeff_X_pow]
    split_ifs with h <;> simp_all

/-- Only the middle pair of coefficients survives at total degree 2n. -/
theorem diagonal_average (n : ℕ) (P Q : K[X]) :
    ((n+1 : ℕ) : K)⁻¹ * ∑ s : rotations K (n+1),
      s.val ^ (-(n : ℤ)) * (P * rotate s.val Q).coeff (2*n) = P.coeff n * Q.coeff n := by
  classical
  let c := n+1
  have nz (s : rotations K c) := rot_nonzero (Nat.succ_pos n) s
  simp only [coeff_mul,rotate_coeff]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have one (r : ℕ × ℕ) (hr : r ∈ Finset.antidiagonal (2*n)) :
      ((c : K)⁻¹ * ∑ s : rotations K c,
        s.val^(-(n : ℤ)) * (P.coeff r.1*(Q.coeff r.2*s.val^r.2))) =
      if r=(n,n) then P.coeff n * Q.coeff n else 0 := by
    have h (s : rotations K c) : s.val^(-(n : ℤ))*(P.coeff r.1*(Q.coeff r.2*s.val^r.2)) =
        P.coeff r.1 * Q.coeff r.2 * s.val ^ ((r.2 : ℤ)-n) := by
      rw [sub_eq_neg_add,zpow_add₀ (nz s),zpow_natCast];ring
    simp_rw [h,← Finset.mul_sum]
    rw [mul_left_comm,rotation_average (Nat.succ_pos n)]
    obtain ⟨i,j⟩ := r
    have sum : i+j=2*n := Finset.mem_antidiagonal.mp hr
    split_ifs with d eq eq
    · cases eq; simp
    · exfalso;apply eq
      change ((n+1 : ℕ) : ℤ) ∣ (j : ℤ)-n at d
      obtain ⟨k,hk⟩ := d
      have : k=0 := by
        by_contra ne
        rcases lt_or_gt_of_ne ne with lt|gt
        · have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show (0 : ℤ) ≤ n+1 by positivity)
          push_cast at hk;linarith
        · have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show (0 : ℤ) ≤ n+1 by positivity)
          push_cast at hk;omega
      simp [this] at hk
      congr 1 <;> omega
    · cases eq; simp at d
    · simp
  conv_lhs => enter [2,r]; rw [← Finset.mul_sum]
  change (∑ r ∈ Finset.antidiagonal (2*n), (c : K)⁻¹ * _) = _
  rw [Finset.sum_congr rfl one,Finset.sum_ite_eq']
  simp [Finset.mem_antidiagonal,two_mul]

omit [IsAlgClosed K] [CharZero K] in
/-- Divide a monomial by a sheet equation. Under the two-block degree
    budget, the coefficient at 2n in its quotient comes solely from the
    leading power of the divisor. -/
theorem sheet_quotient_coeff {n δ h : ℕ} (A : K[X]) (da : A.natDegree ≤ δ)
    (hh : h ≤ 4*n+δ) :
    let D := n+1+δ
    let f := X^D + A
    ((X^h)/ₘ f).coeff (2*n) = if h=D+2*n then 1 else 0 := by
  classical
  let D := n+1+δ
  let f := X^D + A
  have deg : A.natDegree < D := by dsimp [D];omega
  have mon : f.Monic := (monic_X_pow D).add_of_left
    (by rw [degree_X_pow];exact degree_le_natDegree.trans_lt (by exact_mod_cast deg))
  have df : f.natDegree=D := by dsimp only [f];rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow];exact deg),natDegree_X_pow]
  let p := (X:K[X])^h
  let q := p /ₘ f
  let r := p %ₘ f
  have dq : q.natDegree = h-D := by dsimp only [q,p];rw [natDegree_divByMonic _ mon,natDegree_X_pow,df]
  have low : (A*q).natDegree < D+2*n := (natDegree_mul_le ..).trans_lt (by dsimp [D] at *;omega)
  have rem : r.coeff (D+2*n)=0 := coeff_eq_zero_of_degree_lt
    ((degree_modByMonic_lt _ mon).trans_le (by rw [degree_eq_natDegree mon.ne_zero,df];exact_mod_cast Nat.le_add_right D (2*n)))
  have ident : r + (X^D*q + A*q) = p := by simpa [f,add_mul] using modByMonic_add_div p mon
  have co := congrArg (fun g : K[X] => g.coeff (D+2*n)) ident
  simp only [coeff_add,rem,coeff_eq_zero_of_natDegree_lt low,add_zero,zero_add] at co
  rw [Nat.add_comm D (2*n),coeff_X_pow_mul] at co
  change q.coeff (2*n)=if h=D+2*n then 1 else 0
  rw [co]
  simp only [p,coeff_X_pow];split_ifs <;> first | rfl | omega

/-- If H(0) is a unit, build a polynomial inverse through the requested jet
    order by Bezout and monic division. H can have arbitrary repeated roots. -/
theorem jet_inverse (H : K[X]) (nonzero : H.eval 0 ≠ 0) (T : ℕ) :
    ∃ L : K[X], L.natDegree ≤ T ∧ L.eval 0 ≠ 0 ∧ X^(T+1) ∣ H*L-1 := by
  have cop : IsCoprime (X^(T+1) : K[X]) H := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mpr
    intro x
    by_cases h : x=0 <;> simp [h,nonzero,pow_ne_zero]
  obtain ⟨u,v,b⟩ := cop
  let m : K[X] := X^(T+1)
  let L := v %ₘ m
  have low : L.natDegree ≤ T := by
    by_cases eq : L=0
    · simp [eq]
    · have lt := degree_modByMonic_lt v (monic_X_pow (R := K) (T+1))
      change L.degree < m.degree at lt
      rw [degree_eq_natDegree eq] at lt
      simp only [m,degree_X_pow,Nat.cast_lt] at lt
      omega
  have inv : m ∣ H*L-1 := by
    refine ⟨-u - H*(v /ₘ m), ?_⟩
    have div := modByMonic_add_div v (monic_X_pow (R := K) (T+1))
    change L + m*(v /ₘ m)=v at div
    change u*m+v*H=1 at b
    linear_combination H*div + b
  obtain ⟨q,hq⟩ := inv
  have ev := congrArg (Polynomial.eval (0:K)) hq
  simp only [eval_sub,eval_mul,eval_one,m,eval_pow,eval_X,zero_pow (Nat.succ_ne_zero _),zero_mul] at ev
  refine ⟨L,low,fun hz => ?_,q,hq⟩
  simp [hz] at ev

/-- The remainder interpolates on the simple nodes. There is one explicit
    leading-coefficient correction, independent of the lower coefficients
    of the monic sheet equation. -/
theorem jet_sheet_rule {n δ h : ℕ} (A H : K[X]) (k : K) (da : A.natDegree≤δ)
    (hh : h≤4*n+δ) (unitJet : X^(2*n+1) ∣ H*(X^(n+1+δ)+A)-C k)
    (sep : (X^(n+1+δ)+A).Separable) :
    let D := n+1+δ
    let f := X^D+A
    let nodes := f.rootSet K
    ((X^h)*H).coeff (2*n) =
      (∑ x : nodes, x.val^h * (Lagrange.basis Finset.univ (fun y : nodes => y.val) x * H).coeff (2*n))
      + k * (if h=D+2*n then 1 else 0) := by
  classical
  let D := n+1+δ
  let f : K[X] := X^D+A
  let nodes := f.rootSet K
  let p := (X:K[X])^h
  let q := p /ₘ f
  let r := p %ₘ f
  have deg : A.natDegree<D := by dsimp [D];omega
  have mon : f.Monic := (monic_X_pow _).add_of_left (by
    rw [degree_X_pow];exact degree_le_natDegree.trans_lt (by exact_mod_cast deg))
  have card : Fintype.card nodes=f.natDegree := card_rootSet_eq_natDegree sep (IsAlgClosed.splits_domain _)
  have interp := Lagrange.eq_interpolate (f := r) (s := Finset.univ)
    (v := fun x : nodes => x.val) Subtype.val_injective.injOn (by
      rw [Finset.card_univ,card,← degree_eq_natDegree mon.ne_zero];exact degree_modByMonic_lt p mon)
  have ev (x : nodes) : r.eval x.val=x.val^h := by
    have hx := (mem_rootSet_of_ne mon.ne_zero).mp x.property
    have hv := eval₂_modByMonic_eq_self_of_root (f := RingHom.id K) (p := p) mon
      (show eval₂ (RingHom.id K) x.val f=0 by simpa using hx)
    simpa [r,p] using hv
  have rc : (r*H).coeff (2*n)=∑ x : nodes, x.val^h *
      (Lagrange.basis Finset.univ (fun y : nodes => y.val) x * H).coeff (2*n) := by
    conv_lhs => rw [interp,Lagrange.interpolate_apply]
    simp only [ev,smul_eq_C_mul,Finset.sum_mul,mul_assoc,finset_sum_coeff,coeff_C_mul]
  have d : X^(2*n+1) ∣ (H*f-C k)*q := dvd_mul_of_dvd_left unitJet q
  have c0 := X_pow_dvd_iff.mp d (2*n) (Nat.lt_succ_self _)
  simp only [sub_mul,coeff_sub,mul_assoc,coeff_C_mul,sub_eq_zero] at c0
  have divided := modByMonic_add_div p mon
  change r + f*q=p at divided
  have piece : (p*H).coeff (2*n)=(r*H).coeff (2*n)+k*q.coeff (2*n) := by
    rw [← divided,add_mul,coeff_add,mul_comm (f*q) H,c0]
  exact piece.trans (by rw [rc];rw [show q.coeff (2*n)=_ from sheet_quotient_coeff A da hh])

omit [IsAlgClosed K] [CharZero K] in
private theorem rotate_dvd {m : ℕ} {P : K[X]} (z : K) (h : X^m ∣ P) :
    X^m ∣ rotate z P := by
  obtain ⟨q,rfl⟩ := h
  refine ⟨(C z)^m*rotate z q,?_⟩
  simp only [rotate,mul_comp,pow_comp,X_comp,mul_pow]
  ring

omit [IsAlgClosed K] [CharZero K] in
private theorem jet_on_sheet {T D : ℕ} (hg : T<D) (H J L M : K[X]) (z k : K)
    (u : X^(T+1) ∣ H*L-1) (v : X^(T+1) ∣ J*M-1) :
    X^(T+1) ∣ (H*rotate z J)*(X^D+C k*(L*rotate z M))-C k := by
  have vz := rotate_dvd z v
  simp only [rotate,sub_comp,one_comp,mul_comp] at vz
  change X^(T+1) ∣ rotate z J * rotate z M - 1 at vz
  have d : (X^(T+1) : K[X]) ∣ X^D := pow_dvd_pow X hg
  convert dvd_add (dvd_mul_of_dvd_right d (H*rotate z J))
    (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left u (rotate z J*rotate z M)) vz) (C k)) using 1; ring

omit [IsAlgClosed K] [CharZero K] in
private theorem rotate_scale (H J : K[X]) (z : K) (j l : ℕ) :
    (X^j*H)*rotate z (X^l*J) = C (z^l)*(X^(j+l)*(H*rotate z J)) := by
  simp only [rotate,mul_comp,pow_comp,X_comp,mul_pow,pow_add,map_pow];ring

/-- The inverse of the input jet is needed only through n to choose L.
    Extend the input jet through 2n using this L; all original coefficients
    of the binary form are preserved. -/
private theorem jet_chart (H : K[X]) (nh : H.eval 0≠0) (n : ℕ) :
    ∃ L H' : K[X], L.natDegree≤n ∧ L.eval 0≠0 ∧ X^(2*n+1) ∣ H'*L-1 ∧
      ∀ j : ℕ, (X^j*H).coeff n = (X^j*H').coeff n := by
  obtain ⟨L,dl,nl,lo⟩ := jet_inverse H nh n
  obtain ⟨H',_,_,hi⟩ := jet_inverse L nl (2*n)
  rw [mul_comm L H'] at hi
  have small := (pow_dvd_pow (X : K[X]) (show n+1≤2*n+1 by omega)).trans hi
  have diff : X^(n+1) ∣ H-H' := by
    convert dvd_sub (dvd_mul_of_dvd_right lo H') (dvd_mul_of_dvd_right small H) using 1; ring
  refine ⟨L,H',dl,nl,hi,fun j => ?_⟩
  have h := X_pow_dvd_iff.mp (dvd_mul_of_dvd_right diff (X^j)) n (Nat.lt_succ_self _)
  simpa only [mul_sub,coeff_sub,sub_eq_zero] using h
/-- Two arbitrary jets, specified by their input polynomials H and J. At
    weight j their entries are the n-th coefficients of X^j H and X^j J.
    Every node has a single weight shared by the whole degree rectangle. -/
theorem jet_pair_weights (n d₁ d₂ : ℕ) (dH : n≤d₁) (dJ : n≤d₂)
    (H₀ J₀ : K[X]) (hH : H₀.eval 0 ≠ 0) (hJ : J₀.eval 0 ≠ 0) :
    let N := (n+1)*(n+1+(d₁+d₂))
    ∃ (x y w : Fin N → K), Function.Injective (fun s => (x s,y s)) ∧
      ∀ j l, j≤2*n+d₁ → l≤2*n+d₂ →
        (X^j*H₀).coeff n * (X^l*J₀).coeff n = ∑ s, w s*x s^j*y s^l := by
  classical
  let c := n+1
  let T := 2*n
  let δ := d₁+d₂
  let D := c+δ
  have hc : 0<c := Nat.succ_pos n
  have hD : T<D := by dsimp [T,D,c,δ];omega
  obtain ⟨L,H,dL,L0,u,matchH⟩ := jet_chart H₀ hH n
  obtain ⟨M,J,dM,M0,v,matchJ⟩ := jet_chart J₀ hJ n
  let S := rotations K c
  let denom (s : S) := (s.val^d₂)⁻¹
  let U (s : S) := C (denom s)*(L*rotate s.val M)
  have zn (s : S) := rot_nonzero hc s
  have ub (s : S) : (U s).natDegree≤δ := by
    apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_mul_le ..).trans
    have dr : (rotate s.val M).natDegree ≤ M.natDegree := natDegree_comp_le.trans (by
      have := natDegree_C_mul_le s.val (X : K[X])
      rw [natDegree_X] at this
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left M.natDegree this)
    dsimp [δ,T] at *;omega
  have un (s : S) : (U s).eval 0≠0 := by simp [U,denom,rotate,eval_comp,zn s,L0,M0]
  have cop (s : S) : IsCoprime ((X : K[X])^D) (U s) := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mpr
    intro a;by_cases h : a=0 <;> simp [h,un s,pow_ne_zero]
  obtain ⟨bad,good⟩ := simultaneous_sheet_roots (fun _ : S => (X : K[X])^D) U cop
    (fun s => by rw [natDegree_X_pow];exact (ub s).trans_lt (by dsimp [δ,D,c];omega)) (fun _ => {0})
  obtain ⟨a,ha⟩ := Infinite.exists_not_mem_finset bad
  let κ (s : S) := a*denom s
  let A (s : S) := C a*U s
  let f (s : S) := X^D + A s
  let Node (s : S) := (f s).rootSet K
  let hloc (s : S) := H*rotate s.val J
  let value (s : S) (x : Node s) := (Lagrange.basis Finset.univ (fun r : Node s => r.val) x * hloc s).coeff T
  have card : Fintype.card ((s : S) × Node s)=c*D := by
    rw [Fintype.card_sigma]
    simp only [Node,f,A,(good a ha _).2.1,natDegree_X_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [show Fintype.card S=c from rotations_card hc]
    rfl
  let e := (Fintype.equivFinOfCardEq card).symm
  let pair (p : (s : S) × Node s) : K × K := (p.2.val,p.1.val*p.2.val)
  have inj : Function.Injective pair := by
    rintro ⟨s,x⟩ ⟨t,y⟩ eq
    have hx : x.val=y.val := congrArg Prod.fst eq
    have nx : x.val ≠ 0 := by
      intro z
      have he := (mem_rootSet.mp x.property).2
      have no := (good a ha s).2.2 0 (by simp)
      exact no (by simpa [z,Node,f,A] using he)
    have hs : s=t := Subtype.ext (mul_right_cancel₀ nx
      (show s.val*x.val=t.val*x.val by simpa only [pair,←hx] using congrArg Prod.snd eq))
    subst t
    exact congrArg (Sigma.mk s) (Subtype.ext hx)
  let weight (p : (s : S) × Node s) := (c:K)⁻¹ * p.1.val^(-(n:ℤ)) * value p.1 p.2
  refine ⟨fun i => (pair (e i)).1,fun i => (pair (e i)).2,fun i => weight (e i),
    inj.comp e.injective,fun j l hj hl => ?_⟩
  rw [matchH,matchJ]
  have corr : (c : K)⁻¹ * (∑ s : S, s.val^(-(n:ℤ))*s.val^l * (κ s * (if j+l=D+T then 1 else 0))) = 0 := by
    by_cases hit : j+l=D+T
    · let k : ℤ := (l:ℤ)-n-d₂
      have range : 0<k ∧ k<c := by dsimp [k,c];dsimp [D,c,δ,T] at hit;omega
      have nd : ¬ (c:ℤ) ∣ k := fun h => (not_le_of_gt range.2) (Int.le_of_dvd range.1 h)
      have simpTerm (s : S) : s.val^(-(n:ℤ))*s.val^l*(κ s*(if j+l=D+T then 1 else 0)) = a*s.val^k := by
        rw [if_pos hit,mul_one]
        simp only [κ,denom,k,zpow_sub₀ (zn s),zpow_natCast,zpow_neg,div_eq_mul_inv];ring
      simp_rw [simpTerm,← Finset.mul_sum]
      rw [mul_left_comm,rotation_average hc,if_neg nd,mul_zero]
    · simp [hit]
  have nodeFormula (s : S) :
      (((X^j)*H)*rotate s.val (X^l*J)).coeff T =
      s.val^l * (∑ x : Node s, x.val^(j+l)*value s x + κ s * (if j+l=D+T then 1 else 0)) := by
    rw [rotate_scale,coeff_C_mul]
    congr 1
    have bound : (A s).natDegree≤δ := (natDegree_C_mul_le ..).trans (ub s)
    apply jet_sheet_rule (A s) (hloc s) (κ s) bound (by dsimp [δ];omega) _ (good a ha s).1
    have eqA : A s = C (κ s)*(L*rotate s.val M) := by simp [A,U,κ,mul_assoc]
    rw [eqA]
    exact jet_on_sheet hD H J L M s.val (κ s) u v
  have eq := (diagonal_average n (X^j*H) (X^l*J)).symm
  change _ = (c:K)⁻¹ * ∑ s : S, s.val^(-(n:ℤ))*(((X^j)*H)*rotate s.val (X^l*J)).coeff T at eq
  simp_rw [nodeFormula,← mul_assoc,mul_add] at eq
  rw [Finset.sum_add_distrib,mul_add,corr,add_zero] at eq
  rw [eq,Fintype.sum_equiv e _ (fun s => weight s*(pair s).1^j*(pair s).2^l) (fun _ => rfl),
    Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [weight,pair,mul_pow,pow_add];ring

#print axioms jet_pair_weights

#print axioms jet_sheet_rule

#print axioms diagonal_average
#print axioms sheet_quotient_coeff
end
end WTensor.BinaryCover
