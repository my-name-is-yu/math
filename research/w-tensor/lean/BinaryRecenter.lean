import BinaryWeightKernel
open scoped BigOperators Polynomial
open Polynomial
universe u
namespace WTensor.BinaryCover
noncomputable section
open scoped Classical
variable {K : Type u} [Field K]

def AffineBlock.shiftBy (b : AffineBlock K) (a : K) (h : b.q.eval a ≠ 0) : AffineBlock K where
  n := b.n
  δ := b.δ
  g := b.g.comp (X+C a)
  q := b.q.comp (X+C a)
  L := b.L.comp (X+C a)
  monic := b.monic.comp_X_add_C a
  dg := by simpa [natDegree_comp] using b.dg
  dq := by simpa [natDegree_comp] using b.dq
  dl := by simpa [natDegree_comp] using b.dl
  hq := by simpa [coeff_zero_eq_eval_zero,eval_comp] using h
  cop := b.cop.map (compRingHom (X+C a))

private structure Recenter (bs : List (AffineBlock K)) (a : Slots bs → K) where
  data : List (AffineBlock K)
  idx : Slots data ≃ Slots bs
  shape : data.map (fun b => (b.n,b.δ))=bs.map (fun b => (b.n,b.δ))
  δeq : ∀ i, (slotBlock data i).δ=(slotBlock bs (idx i)).δ
  equation : ∀ i,
    let b := slotBlock bs (idx i)
    let sh := fun f : K[X] => f.comp (X+C (a (idx i)))
    (slotBlock data i).g=sh b.g ∧ (slotBlock data i).q=sh b.q ∧ (slotBlock data i).L=sh b.L

private def recenter (bs : List (AffineBlock K)) (a : Slots bs → K)
    (h : ∀ i,(slotBlock bs i).q.eval (a i) ≠ 0) : Recenter bs a := by
  induction bs with
  | nil => exact ⟨[],Equiv.refl _,rfl,fun i => i.elim,fun i => i.elim⟩
  | cons b bs ih =>
    let tail := ih (fun i => a (some i)) (fun i => h (some i))
    let head := b.shiftBy (a none) (h none)
    refine ⟨head::tail.data,Equiv.optionCongr tail.idx,?_,?_,?_⟩
    · simp only [List.map_cons,tail.shape];rfl
    · intro i;cases i with
      | none => rfl
      | some j => exact tail.δeq j
    · intro i;cases i with
      | none => exact ⟨rfl,rfl,rfl⟩
      | some j => exact tail.equation j

private theorem size_shape {a b : List (AffineBlock K)}
    (h : a.map (fun b => (b.n,b.δ))=b.map (fun b => (b.n,b.δ))) : cutSize a=cutSize b := by
  let size := fun xs : List (ℕ × ℕ) =>
    let c := (xs.map fun p => p.1+1).prod
    c+(xs.map fun p => p.2*(c/(p.1+1))).sum
  simpa [size,cutSize,dimension,List.map_map,Function.comp_def,AffineBlock.pencil,pencilOf,Pencil.dim] using congrArg size h

/-- The ordered points in the original affine coordinates. Pole locations
    are chosen from the input polynomials, before any cut or node is chosen.
    Distinct nodes may have identical base parameters. -/
theorem pencil_family_points [IsAlgClosed K] [CharZero K]
    (bs : List (AffineBlock K)) [Nonempty (Slots bs)]
    (copL : ∀ i, IsCoprime (slotBlock bs i).g (slotBlock bs i).L)
    (ln : ∀ i,(slotBlock bs i).L ≠ 0) :
    ∃ (b : Slots bs → K) (bad : Finset K), ∀ e ∉ bad,
      ∃ (t : Fin (cutSize bs) → K) (z : Fin (cutSize bs) → Slots bs → K),
      Function.Injective z ∧
      (∀ s i,(slotBlock bs i).g.eval (z s i)=t s*(slotBlock bs i).q.eval (z s i)) ∧
      ∀ s,(∏ i,(slotBlock bs i).L.eval (z s i))=
        e*t s*∏ i,(z s i-b i)^(slotBlock bs i).δ := by
  classical
  let B := slotBlock bs
  obtain ⟨b,hq,free⟩ := choose_poles (fun i => (B i).g) (fun i => (B i).q) (fun i => (B i).L)
    (fun i => (B i).δ) (fun i => by dsimp only;rw [(B i).dg];exact Nat.lt_succ_of_le (B i).dq)
    (fun i => (B i).cop) copL
    (fun i h => (B i).hq (by change (B i).q=0 at h;rw [h,coeff_zero])) ln
  let R := recenter bs b hq
  let back (w : Slots R.data → K) := fun i => w (R.idx.symm i)+b i
  have eqs (w : Slots R.data → K) (i : Slots R.data) :
      (slotBlock R.data i).g.eval (w i)=(B (R.idx i)).g.eval (back w (R.idx i)) ∧
      (slotBlock R.data i).q.eval (w i)=(B (R.idx i)).q.eval (back w (R.idx i)) ∧
      (slotBlock R.data i).L.eval (w i)=(B (R.idx i)).L.eval (back w (R.idx i)) := by
    obtain ⟨g,q,l⟩ := R.equation i
    simp only [g,q,l,eval_comp,eval_add,eval_X,eval_C,back,Equiv.symm_apply_apply,B,and_self]
  have loc (w : Slots R.data → K) (t : K)
      (hw : ∀ i,(slotBlock R.data i).g.eval (w i)=t*(slotBlock R.data i).q.eval (w i)) :
      ∀ i,(B i).g.eval (back w i)=t*(B i).q.eval (back w i) := by
    intro j;obtain ⟨i,rfl⟩ := R.idx.surjective j
    rw [← (eqs w i).1,← (eqs w i).2.1,hw i]
  have prodL (w : Slots R.data → K) : (∏ i,(slotBlock R.data i).L.eval (w i))=
      ∏ i,(B i).L.eval (back w i) := by
    simp_rw [(fun i => (eqs w i).2.2)]
    exact R.idx.prod_comp (fun i => (B i).L.eval (back w i))
  have prodP (w : Slots R.data → K) : (∏ i,w i^(slotBlock R.data i).δ)=
      ∏ i,(back w i-b i)^(B i).δ := by
    rw [← R.idx.prod_comp (fun i => (back w i-b i)^(B i).δ)]
    simp [back,R.δeq,B]
  have base : BaseFree R.data := by
    intro t w hw hz
    rw [prodL]
    apply free t (back w) (loc w t hw)
    simpa only [eval_pow,eval_sub,eval_X,eval_C,← prodP] using hz
  letI : Nonempty (Slots R.data) := ⟨R.idx.symm (Classical.choice (inferInstance : Nonempty (Slots bs)))⟩
  obtain ⟨bad,nodes⟩ := normalized_distinct_tuples R.data base
  refine ⟨b,bad,fun e he => ?_⟩
  obtain ⟨t,w,inj,localEq,final⟩ := nodes e he
  let reindex := finCongr (size_shape R.shape).symm
  refine ⟨fun s => t (reindex s),fun s => back (w (reindex s)),?_,
    fun s => loc _ _ (localEq (reindex s)),?_⟩
  · intro s r h
    apply reindex.injective
    apply inj
    funext i
    have hh := congrFun h (R.idx i)
    simpa [back] using hh
  · intro s
    rw [← prodL,← prodP,final]

#print axioms pencil_family_points
end
end WTensor.BinaryCover
