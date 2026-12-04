import Core.GridHostCover
namespace CyclicGrid.HostMarks
open Equiv Finset Pins GridCycleWalls AvoidanceClasses HostGraph
noncomputable section
open Classical
universe u
variable {a b q : ℕ} {M : Fin a → Fin b → Option Bool}

abbrev Vertex (a b : ℕ) := Fin a ⊕ Fin b
def incidence (M : Fin a → Fin b → Option Bool) : Vertex a b → Vertex a b → Option Bool
  | .inl r,.inr c => M r c
  | .inr c,.inl r => M r c
  | _,_ => none

theorem incidence_sym (u v : Vertex a b) : incidence M u v=incidence M v u := by
  cases u <;> cases v <;> rfl

def Trace.vmap (T : Trace M) : Vertex a b × Bool → Vertex a b × Bool
  | (.inl r,s) => (.inl (T.f r s),s)
  | (.inr c,s) => (.inr (T.g c s),s)

private theorem lifted_edge (T : Trace M) {r c s t} (h : M r c=some (s ^^ t)) :
    M (T.f r s) (T.g c t)=some (s ^^ t) := by
  let e : Cell M:=⟨(r,c),by rw [h];rfl⟩
  have v : sign M e=(s ^^ t) := by change (M r c).getD false=(s ^^ t);rw [h];rfl
  have z:=T.edge e s
  change M (T.f r s) (T.g c (s ^^ sign M e))=some (sign M e) at z
  simpa [v] using z

theorem Trace.preserves (T : Trace M) : Preserves (Up (incidence M)) T.vmap := by
  rintro ⟨r|c,s⟩ ⟨r'|c',t⟩ h
  · cases h
  · exact lifted_edge T h
  · change M r' c=some (s ^^ t) at h
    change M (T.f r' t) (T.g c s)=some (s ^^ t)
    rw [Bool.xor_comm] at h ⊢;exact lifted_edge T h
  · cases h

private theorem localCols (T : Trace M) {r c d} {s t w : Bool}
    (left : M r c=some (s ^^ t)) (right : M r d=some (s ^^ w))
    (eq : T.g c t=T.g d w) : c=d := by
  let e : Cell M:=⟨(r,c),by rw [left];rfl⟩
  let e' : Cell M:=⟨(r,d),by rw [right];rfl⟩
  by_contra ne
  have z:=T.diffCol e e' rfl ne s
  change T.g c (s ^^ (M r c).getD false)≠T.g d (s ^^ (M r d).getD false) at z
  simp [left,right,eq] at z
private theorem localRows (T : Trace M) {r c d} {s t w : Bool}
    (left : M c r=some (s ^^ t)) (right : M d r=some (s ^^ w))
    (eq : T.f c t=T.f d w) : c=d := by
  let e : Cell M:=⟨(c,r),by rw [left];rfl⟩
  let e' : Cell M:=⟨(d,r),by rw [right];rfl⟩
  by_contra ne
  have z:=T.diffRow e e' rfl ne s
  change T.f c (s ^^ (M c r).getD false)≠T.f d (s ^^ (M d r).getD false) at z
  simp [left,right,eq] at z

theorem Trace.locally_injective (T : Trace M) : Local (Up (incidence M)) T.vmap := by
  rintro ⟨r|c,s⟩ ⟨p|v,t⟩ ⟨z|w,h⟩ u d eq <;> first | cases u | cases d | skip
  all_goals simp only [Trace.vmap,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq] at eq ⊢
  · exact ⟨localCols T u d eq.1,eq.2⟩
  · exact ⟨localRows T u d eq.1,eq.2⟩

theorem row_card (T : Trace M) (r : Fin a) :
    count T.vmap (.inl r)=CyclicGrid.Frame.fiber (fun e=>T.f e.1 e.2) r := by
  unfold count CyclicGrid.Frame.fiber
  simp only [← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact {
    toFun := fun ⟨⟨v,s⟩,h⟩=>by cases v with
      | inl z => exact ⟨(z,s),Sum.inl.inj h⟩
      | inr z => cases h
    invFun := fun ⟨⟨z,s⟩,h⟩=>⟨(.inl z,s),congrArg Sum.inl h⟩
    left_inv := by rintro ⟨⟨z|z,s⟩,h⟩;rfl;cases h
    right_inv := by rintro ⟨⟨z,s⟩,h⟩;rfl }
theorem col_card (T : Trace M) (c : Fin b) :
    count T.vmap (.inr c)=CyclicGrid.Frame.fiber (fun e=>T.g e.1 e.2) c := by
  unfold count CyclicGrid.Frame.fiber
  simp only [← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact {
    toFun := fun ⟨⟨v,s⟩,h⟩=>by cases v with
      | inr z => exact ⟨(z,s),Sum.inr.inj h⟩
      | inl z => cases h
    invFun := fun ⟨⟨z,s⟩,h⟩=>⟨(.inr z,s),congrArg Sum.inr h⟩
    left_inv := by rintro ⟨⟨z|z,s⟩,h⟩;cases h;rfl
    right_inv := by rintro ⟨⟨z,s⟩,h⟩;rfl }

private theorem two {k : ℕ} (f : CyclicGrid.Frame.Ends k → Fin k)
    (equal : ∀ i j,CyclicGrid.Frame.fiber f i=CyclicGrid.Frame.fiber f j) :
    ∀ i,CyclicGrid.Frame.fiber f i=2 := by
  intro i
  have hc : ∑ j,CyclicGrid.Frame.fiber f j=k*2 := by
    change (∑ j,Fintype.card {x // f x=j})=_
    rw [←Fintype.card_sigma]
    simpa [CyclicGrid.Frame.Ends] using Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  have z : k*CyclicGrid.Frame.fiber f i=k*2 := by simpa [fun j=>equal j i] using hc
  exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt i.isLt) z

def Trace.Rigid (T : Trace M) := (∀ r s,T.f r s=r) ∧ (∀ c s,T.g c s=c)
theorem Trace.rigid_connected (T : Trace M) (conn : Connected (incidence M)) : T.Rigid := by
  have eq:=equal_count (incidence_sym (M:=M)) conn _ T.preserves T.locally_injective
  exact ⟨CyclicGrid.Frame.pin_ends _ (two _ (fun i j=>by simpa only [row_card] using eq (.inl i) (.inl j))) (fun _ _ h=>T.rowOrd h),
    CyclicGrid.Frame.pin_ends _ (two _ (fun i j=>by simpa only [col_card] using eq (.inr i) (.inr j))) (fun _ _ h=>T.colOrd h)⟩

end
end CyclicGrid.HostMarks
