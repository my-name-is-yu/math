import Core.ModEightLadder
namespace DCLadder
noncomputable section
open Module LinearMap Finset
variable {k V E : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup E] [Module k E] [FiniteDimensional k E]

/-- Powers of a transfer operator give independent subspaces until the first
nonzero moment. The leading moment is tested on a nondegenerate slice E. -/
theorem moment_dimensions (W : Submodule k V) (B : LinearMap.BilinForm k V)
    (S : V →ₗ[k] V) (I : E →ₗ[k] V) (l : ℕ)
    (inside : ∀ x,I x∈W) (self : ∀ x y,B (S x) y=B x (S y))
    (early : ∀ j, j<l+1 → ∀ w∈W,∀ z∈W,B ((S^j) w) z=0)
    (lead : ∀ x, (∀ y,B ((S^(l+1)) (I x)) (I y)=0) → x=0)
    (nondeg : LinearMap.ker B=⊥) :
    2*finrank k W+l*finrank k E ≤ finrank k V := by
  classical
  let O := B.orthogonal W
  have move (a b : ℕ) (x y : V) : B ((S^a) x) ((S^b) y)=B ((S^(b+a)) x) y := by
    induction b generalizing a with
    | zero => simp
    | succ b ih =>
      rw [pow_succ',Module.End.mul_apply,←self,←Module.End.mul_apply,←pow_succ',ih]
      rw [show b+(a+1)=b+1+a by omega]
  let T : (W × (Fin l → E)) →ₗ[k] V := {
    toFun z := z.1.val + ∑ i : Fin l,(S^(i.val+1)) (I (z.2 i))
    map_add' x y := by simp [map_add,sum_add_distrib]; abel
    map_smul' c x := by simp [smul_add,Finset.smul_sum] }
  have ker : ∀ z,T z=0 → z=0 := by
    rintro ⟨w,f⟩ hz
    have van : ∀ i,f i=0 := by
      by_contra! bad
      let J := univ.filter (fun i : Fin l => f i≠0)
      have ne : J.Nonempty := by obtain ⟨i,hi⟩ := bad; exact ⟨i,by simp [J,hi]⟩
      let i := J.max' ne
      have hi : f i≠0 := (mem_filter.mp (max'_mem J ne)).2
      apply hi
      apply lead
      intro y
      let b := l-i.val
      let target := (S^b) (I y)
      have test := congrArg (fun z => B z target) hz
      change B (w.val + ∑ j : Fin l,(S^(j.val+1)) (I (f j))) target=B 0 target at test
      simp only [map_add,LinearMap.add_apply,map_sum,LinearMap.sum_apply,map_zero,LinearMap.zero_apply] at test
      have wb : B w.val target=0 := by
        have h := move 0 b w.val (I y)
        simpa [target,h, b] using (by
          simpa only [pow_zero,Module.End.one_apply,Nat.add_zero] using
            h.trans (early b (by dsimp [b]; omega) _ w.property _ (inside _)) :
          B w.val ((S^b) (I y))=0)
      rw [wb,zero_add,sum_eq_single i] at test
      · change B ((S^(i.val+1)) (I (f i))) ((S^b) (I y))=0 at test
        rw [move,show b+(i.val+1)=l+1 by dsimp [b]; have := i.isLt; omega] at test
        exact test
      · intro j _ ji
        by_cases hj : f j=0
        · simp [hj]
        · have le := le_max' J j (by simp [J,hj])
          have lt : j.val < i.val := (show j < i from lt_of_le_of_ne le ji)
          change B ((S^(j.val+1)) (I (f j))) ((S^b) (I y))=0
          rw [move]; exact early _ (by dsimp [b]; have := i.isLt; omega) _ (inside _) _ (inside _)
      · simp
    have ff : f=0 := funext van
    subst f
    simp [T] at hz
    exact Prod.ext hz rfl
  have lands (z) : T z∈O := by
    intro w hw
    change B w (z.1.val+∑ i : Fin l,(S^(i.val+1)) (I (z.2 i)))=0
    rw [map_add,map_sum]
    have zero (u : W) : B w u.val=0 := by simpa using early 0 (by omega) _ hw _ u.property
    rw [zero,zero_add]
    apply sum_eq_zero; intro i _
    have eqn := move 0 (i.val+1) w (I (z.2 i))
    simpa using eqn.trans (by simpa using early (i.val+1) (by have := i.isLt; omega) _ hw _ (inside _))
  let U := T.codRestrict O lands
  have inj : Function.Injective U := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro x hx; apply ker x; exact congrArg Subtype.val hx))
  have le := LinearMap.finrank_le_finrank_of_injective inj
  have dim := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B:=B) W
  rw [nondeg,inf_bot_eq] at dim
  simp at dim
  simp [Module.finrank_prod,Module.finrank_pi_fintype] at le
  change finrank k W + finrank k O=finrank k V at dim
  omega
end
end DCLadder
