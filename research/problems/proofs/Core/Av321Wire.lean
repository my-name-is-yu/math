import Core.Av321Trajectory
namespace Av321Compiler
open Finset Equiv AvoidanceClasses
open Classical
noncomputable section
variable {R : Type*} [CommRing R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {v : History A} (D : Trace A v)

lemma inactive_key {f : Slot v → Index A} {k : Index A → ℕ} (inj : Function.Injective k) (z : ℕ) :
    z ∈ (active f)ᶜ.image k ↔ (∃ x, k x=z) ∧ ¬∃ s, k (f s)=z := by
  constructor
  · intro hz; obtain ⟨x,hx,eq⟩ := mem_image.mp hz
    refine ⟨⟨x,eq⟩,?_⟩
    rintro ⟨s,h⟩; exact (mem_compl.mp hx) (inj (h.trans eq.symm) ▸ mem_image_of_mem f (mem_univ s))
  · rintro ⟨⟨x,eq⟩,h⟩; refine mem_image.mpr ⟨x,mem_compl.mpr ?_,eq⟩
    intro hx; obtain ⟨s,_,rfl⟩ := mem_image.mp hx; exact h ⟨s,eq⟩

lemma packed_equal {b t u i j : ℕ} (hi : i<b+1) (hj : j<b+1) :
    t*(b+1)+i=u*(b+1)+j ↔ t=u ∧ i=j := by
  constructor
  · intro eq; have h := key_time (t:=t) hi; have k := key_time (t:=u) hj
    rw [eq] at h; exact ⟨h.1.symm.trans k.1,h.2.symm.trans k.2⟩
  · rintro ⟨rfl,rfl⟩; rfl

lemma exists_rout (q i : ℕ) (hi : i<stride n) :
    (∃ z : Slot v, rk A (rout z)=q*stride n+i) ↔
      ∃ t : T A, t.val+1=q ∧ i∈(v t).val := by
  constructor
  · rintro ⟨⟨t,j⟩,he⟩; change rk A (ri A t _)=_ at he
    rw [rk_ri] at he
    obtain ⟨eq,hm⟩ := (packed_equal (Nat.lt_succ_of_lt (maskLt _ j.property)) hi).1 he
    exact ⟨t,eq,hm ▸ j.property⟩
  · rintro ⟨t,he,hm⟩; exact ⟨⟨t,⟨i,hm⟩⟩,by change rk A (ri A t _)=_; rw [rk_ri,he]⟩

lemma exists_cin (q i : ℕ) (hi : i<stride n) :
    (∃ z : Slot v, ck A (cin D z)=q*stride n+i) ↔
      ∃ t : T A, t.val=q ∧ i∈(D.input t).val := by
  constructor
  · rintro ⟨⟨t,j⟩,he⟩; change ck A (ci A t _)=_ at he
    rw [ck_ci] at he
    obtain ⟨eq,hm⟩ := (packed_equal (Nat.lt_succ_of_lt (maskLt _ (D.iso t j).property)) hi).1 he
    exact ⟨t,eq,hm ▸ (D.iso t j).property⟩
  · rintro ⟨t,he,hm⟩; refine ⟨⟨t,(D.iso t).symm ⟨i,hm⟩⟩,?_⟩
    change ck A (ci A t _)=_; rw [ck_ci,he]; simp

theorem wire_balance : (active (@rout R _ n A v))ᶜ.image (rk A)=(active (cin D))ᶜ.image (ck A) := by
  ext z
  rw [inactive_key (rk_mono A).injective,inactive_key (ck_mono A).injective,rk_image,ck_image]
  generalize h : z/stride n=q
  let i := z%stride n
  have hi : i<stride n := Nat.mod_lt _ (Nat.zero_lt_succ _)
  have repr : q*stride n+i=z := by simpa only [←h] using Nat.div_add_mod' z (stride n)
  rw [←repr,exists_rout _ _ hi,exists_cin D _ _ hi]
  clear h repr
  let Tm := timeCount A
  change (_ ∧ _) ∧ _ ↔ (_ ∧ _) ∧ _
  by_cases bound : q*stride n+i < Tm*stride n+width n
  · have qle : q≤Tm := by
      by_contra! gt
      have bl := block_lt gt (show width n<width n+1 by omega)
      change Tm*stride n+width n<q*stride n at bl; omega
    by_cases zero : q=0
    · subst q; simp only [Nat.zero_mul,Nat.zero_add]
      have cap : i<Tm*stride n := by
        have bl := block_lt (positive_time A) hi
        simpa [Tm] using bl
      have endFalse : ¬timeCount A*stride n ≤ i := Nat.not_le.mpr cap
      have src : (∃ t : T A,t.val=0 ∧ i∈(D.input t).val) ↔ i∈home n n := by
        constructor
        · rintro ⟨t,ht,hm⟩; rw [D.first t ht] at hm; exact hm
        · intro hm; let t : T A := ⟨0,positive_time A⟩; exact ⟨t,rfl,by rw [D.first t rfl]; exact hm⟩
      simp only [src,Nat.succ_ne_zero,false_and,exists_false,not_false_eq_true,and_true,endFalse,false_and]
    · have nohome : q*stride n+i∉home n n := by
        intro hz; have y := (home_iff.mp hz).1
        have bl := block_lt (Nat.pos_of_ne_zero zero) (show width n<width n+1 by omega)
        change 0*stride n+width n<q*stride n at bl; change _<width n at y; omega
      by_cases final : q=Tm
      · subst q
        have src : (∃ t : T A,t.val+1=Tm ∧ i∈(v t).val) ↔ i∈home n n := by
          constructor
          · rintro ⟨t,ht,hm⟩; rw [D.last t ht] at hm; exact hm
          · intro hm; have pos := positive_time A
            let t : T A := ⟨Tm-1,by change _<Tm; change 0<Tm at pos; omega⟩
            have ht : t.val+1=Tm := by dsimp [t]; change 0<Tm at pos; omega
            exact ⟨t,ht,by rw [D.last t ht]; exact hm⟩
        have none : ¬∃ t : T A, t.val=Tm ∧ i∈(D.input t).val := by
          rintro ⟨t,ht,_⟩; have := t.isLt; change _<Tm at this; omega
        change (_ ∧ _) ∧ _ ↔ (_ ∧ ¬(Tm*stride n≤Tm*stride n+i ∧ Tm*stride n+i-Tm*stride n∈home n n)) ∧ _
        simp [src,none,nohome]
      · have lt : q<Tm := by omega
        have cap := block_lt lt hi
        change q*stride n+i<Tm*stride n at cap
        have same : (∃ t : T A,t.val+1=q ∧ i∈(v t).val) ↔
            ∃ u : T A,u.val=q ∧ i∈(D.input u).val := by
          constructor
          · rintro ⟨t,ht,hm⟩; let u : T A := ⟨q,lt⟩
            exact ⟨u,rfl,by rw [←D.next t u ht]; exact hm⟩
          · rintro ⟨u,hu,hm⟩; let t : T A := ⟨q-1,by change _<Tm; omega⟩
            have ht : t.val+1=q := by dsimp [t]; omega
            exact ⟨t,ht,by rw [D.next t u (ht.trans hu.symm)]; exact hm⟩
        have zcap : ¬timeCount A*stride n≤q*stride n+i := Nat.not_le.mpr cap
        simp [nohome,zcap,same]
  · have bad : ¬q*stride n+i<timeCount A*stride n+width n := bound
    simp [bad]
end
end Av321Compiler
