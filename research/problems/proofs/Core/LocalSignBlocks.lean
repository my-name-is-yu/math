import Core.Principle
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace LocalSign
open Equiv Finset
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
abbrev signZ (p : Perm α) : ℤ := p.sign

/-- A finite sum of unrestricted integer functions of at most r row images.
The divisibility is pointwise, over the integers. -/
def HasApprox (α : Type*) [Fintype α] [DecidableEq α] (r K : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → Finset α) (g : ι → Perm α → ℤ),
    (∀ i,(S i).card≤r) ∧ (∀ i p q,(∀ x∈S i,p x=q x) → g i p=g i q) ∧
    ∀ p,(2:ℤ)^K ∣ signZ p-∑ i,g i p

private theorem square (p : Perm α) : signZ p*signZ p=1 := by
  rcases Int.units_eq_one_or p.sign with e|e <;> simp [signZ,e]

/-- A negative local symmetry annihilates an integer marginal, so there
is no need for an integral saturation assumption on the cylinder lattice. -/
theorem alternating_test {G : Type*} [Fintype G] [Group G] (act : G → Perm α)
    {r K : ℕ} (locality : HasApprox α r K)
    (avoid : ∀ s : Finset α,s.card≤r → ∃ u:G,∀ g,
      signZ (act (g*u))= -signZ (act g) ∧ ∀ x∈s,act (g*u) x=act g x) :
    (2:ℤ)^K ∣ (Fintype.card G:ℤ) := by
  classical
  obtain ⟨ι,fi,S,g,size,loc,agree⟩ := locality
  let := fi
  have ann (i : ι) : (∑ z:G,signZ (act z)*g i (act z))=0 := by
    obtain ⟨u,hu⟩ := avoid (S i) (size i)
    have eqn := Equiv.sum_comp (Equiv.mulRight u) (fun z:G => signZ (act z)*g i (act z))
    change (∑ z:G,signZ (act (z*u))*g i (act (z*u)))=_ at eqn
    simp_rw [fun z => (hu z).1,fun z => loc i _ _ (hu z).2,neg_mul,Finset.sum_neg_distrib] at eqn
    omega
  have dv : (2:ℤ)^K ∣ ∑ z:G,signZ (act z)*(signZ (act z)-∑ i,g i (act z)) :=
    dvd_sum (fun z _ => dvd_mul_of_dvd_right (agree _) _)
  simp_rw [mul_sub,square,Finset.mul_sum] at dv
  rw [sum_sub_distrib,sum_comm (s:=univ) (t:=univ) (f:=fun z i => signZ (act z)*g i (act z))] at dv
  simpa [ann] using dv

/-- Block rows represented by their colors. All color-preserving permutations
are parametrized by independent permutations of the fibers. -/
private def act {I : Type*} {b : I → ℕ} (e : (Σ i,Fin (b i)) ≃ α)
    (g : ∀ i,Perm (Fin (b i))) := e.permCongr (Equiv.sigmaCongrRight g)

private theorem block_avoid {I : Type*} [Fintype I] [DecidableEq I] {b : I → ℕ}
    (e : (Σ i, Fin (b i)) ≃ α) {s : Finset α} (small : s.card+Fintype.card I < ∑ i,b i) :
    ∃ (u : ∀ i,Perm (Fin (b i))),∀ g,signZ (act e (g*u))= -signZ (act e g) ∧
      ∀ x∈s,act e (g*u) x=act e g x := by
  classical
  let color (x : α) := (e.symm x).1
  let free := univ \ s
  have big : Fintype.card I<free.card := by
    have tot := card_sdiff_add_card_eq_card (subset_univ s)
    have card := Fintype.card_congr e
    simp only [Fintype.card_sigma,Fintype.card_fin] at card
    change Fintype.card I < (univ \ s).card
    simp only [card_univ] at tot; omega
  have bad : ¬Set.InjOn color free := by
    intro inj
    have eqn := card_image_of_injOn inj
    have lim := card_le_univ (free.image color)
    omega
  unfold Set.InjOn at bad; push Not at bad
  obtain ⟨x,hx,y,hy,same,diff⟩ := bad
  obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨j,b'⟩,rfl⟩ := e.surjective y
  simp [color] at same; subst j
  let x := e ⟨i,a⟩
  let y := e ⟨i,b'⟩
  let sw := Equiv.swap x y
  let u : ∀ j,Perm (Fin (b j)) := Function.update 1 i (Equiv.swap a b')
  have hu : act e u=sw := by
    ext z; obtain ⟨⟨j,t⟩,rfl⟩ := e.surjective z
    by_cases hi : j=i
    · subst j
      by_cases h:t=a
      · subst t; simp [act,u,sw,permCongr_def,Equiv.sigmaCongrRight,x,y]
      by_cases l:t=b'
      · subst t; simp [act,u,sw,permCongr_def,Equiv.sigmaCongrRight,x,y]
      have ax : e ⟨i,t⟩≠x := fun eq => h (by simpa [x] using e.injective eq)
      have by' : e ⟨i,t⟩≠y := fun eq => l (by simpa [y] using e.injective eq)
      simp [act,u,sw,permCongr_def,Equiv.sigmaCongrRight,swap_apply_of_ne_of_ne h l,
        swap_apply_of_ne_of_ne ax by']
    · have ax : e ⟨j,t⟩≠x := fun eq => hi (congrArg Sigma.fst (e.injective eq))
      have by' : e ⟨j,t⟩≠y := fun eq => hi (congrArg Sigma.fst (e.injective eq))
      simp [act,u,sw,permCongr_def,Equiv.sigmaCongrRight,Function.update_of_ne hi,
        swap_apply_of_ne_of_ne ax by']
  refine ⟨u,fun g => ?_⟩
  have blockmul : (Equiv.sigmaCongrRight (g*u))=(Equiv.sigmaCongrRight g)*(Equiv.sigmaCongrRight u) := by
    apply Equiv.ext; rintro ⟨j,v⟩; rfl
  have mul : act e (g*u)=act e g*act e u := by unfold act; rw [blockmul,e.permCongr_mul]
  rw [mul,hu]
  have xy : x≠y := diff
  refine ⟨by simp [signZ,sw,xy],?_⟩
  intro z hz
  have zx : z≠x := fun eq => (mem_sdiff.mp (show x∈free from hx)).2 (eq ▸ hz)
  have zy : z≠y := fun eq => (mem_sdiff.mp (show y∈free from hy)).2 (eq ▸ hz)
  simp [sw,Perm.mul_apply,swap_apply_of_ne_of_ne zx zy]

theorem block_bound {I : Type*} [Fintype I] [DecidableEq I] (b : I → ℕ)
    (e : (Σ i,Fin (b i)) ≃ α) {r K : ℕ}
    (small : r+Fintype.card I<∑ i,b i) (h : HasApprox α r K) :
    (2:ℤ)^K ∣ ∏ i,(Nat.factorial (b i):ℤ) := by
  have H := alternating_test (act e) h (fun s hs => block_avoid e (by omega))
  simpa [Fintype.card_pi,Fintype.card_perm] using H
/-- The unlisted rows are singleton blocks. -/
theorem padded_bound {I : Type*} [Fintype I] [DecidableEq I] (b : I → ℕ)
    {N r K : ℕ} (fit : ∑ i,b i ≤ N) (small : r+Fintype.card I<∑ i,b i)
    (h : HasApprox (Fin N) r K) : 2^K ∣ ∏ i, (b i).factorial := by
  classical
  let t := N-∑ i,b i
  let sizes : I ⊕ Fin t → ℕ := Sum.elim b (fun _ => 1)
  have count : (∑ i,sizes i)=N := by simp [sizes,Fintype.sum_sum_type,t]; omega
  let e : (Σ i,Fin (sizes i)) ≃ Fin N := Fintype.equivOfCardEq (by simpa [Fintype.card_sigma] using count)
  have z := block_bound sizes e (r:=r) (K:=K) (by rw [count]; simp [t,Fintype.card_sum]; omega) h
  have zn : (2:ℤ)^K ∣ (∏ i,(b i).factorial:ℕ) := by simpa [sizes,Fintype.prod_sum_type] using z
  exact_mod_cast zn

theorem factorial_bound {N r K : ℕ} (fit : r+2≤N) (h : HasApprox (Fin N) r K) :
    2^K ∣ (r+2).factorial := by
  simpa using padded_bound (I:=Fin 1) (fun _ => r+2) (N:=N) (by simpa using fit)
    (by simp) h

theorem mixed_bound {N r K a b : ℕ} (fit : 3*a+2*b≤N) (small : r<2*a+b)
    (h : HasApprox (Fin N) r K) : 2^K ∣ 6^a*2^b := by
  let sizes : Fin a ⊕ Fin b → ℕ := Sum.elim (fun _ => 3) (fun _ => 2)
  have count : (∑ i,sizes i)=3*a+2*b := by simp [sizes,Fintype.sum_sum_type,Nat.mul_comm]
  have z := padded_bound sizes (count ▸ fit) (by simp [count]; omega) h
  simpa [sizes,Fintype.prod_sum_type,Nat.factorial] using z

theorem cube_bound {N r K : ℕ} (fit : 2*(r+1)≤N) (h : HasApprox (Fin N) r K) : K≤r+1 := by
  apply (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp
  simpa using mixed_bound (a:=0) (b:=r+1) (by simpa using fit) (by simp) h

#print axioms alternating_test
#print axioms padded_bound
#print axioms factorial_bound
#print axioms mixed_bound
#print axioms cube_bound
end
end LocalSign
