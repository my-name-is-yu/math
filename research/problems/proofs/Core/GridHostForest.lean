import Core.GridHostPartial

namespace CyclicGrid.HostGraph
open Equiv Function Relation
noncomputable section
open Classical
variable {V : Type*} [Fintype V] {S : V → V → Option Bool}

/-- Every vertex of this subgraph has two distinct neighbors in it. -/
def TwoNeighbors (S : V → V → Option Bool) (W : Set V) : Prop :=
  ∀ x∈W,∃ y∈W,∃ z∈W,y≠z ∧ Adj S x y ∧ Adj S x z

/-- Finite forest criterion: every nonempty vertex subset has a vertex of degree at most one. -/
def ForestOutside (S : V → V → Option Bool) (I : Set V) : Prop :=
  ∀ W : Set V,W ⊆ Iᶜ → TwoNeighbors S W → W=∅

theorem recurrent_images_inside (sym : ∀ u v,S u v=S v u) (I W : Set V)
    (closed : ∀ {x y}, x∈I → Adj S x y → y∈I)
    (forest : ForestOutside S I) (two : TwoNeighbors S W)
    (F : V × Bool → V × Bool) (edge : Preserves (Up S) F) (inj : Local (Up S) F) :
    ∀ x∈W,∀ s,(F (x,s)).1∈I := by
  let U : Set V := {v | v∉I ∧ ∃ x∈W,∃ s,(F (x,s)).1=v}
  have out : U⊆Iᶜ := fun _ h=>h.1
  have lift {x y} (s : Bool) (h : Adj S x y) : ∃ t,Up S (x,s) (y,t) := by
    obtain ⟨d,hd⟩:=Option.isSome_iff_exists.mp h
    exact ⟨s ^^ d,by simpa [Up] using hd⟩
  have R : TwoNeighbors S U := by
    rintro v ⟨outside,x,hx,s,rfl⟩
    obtain ⟨y,hy,z,hz,ne,xy,xz⟩:=two x hx
    obtain ⟨t,et⟩:=lift s xy
    obtain ⟨w,ew⟩:=lift s xz
    have ey:=edge et
    have ez:=edge ew
    have base {x y : V × Bool} (h : Up S x y) : Adj S x.1 y.1 := Option.isSome_iff_exists.mpr ⟨_,h⟩
    have away {j} (p : Adj S (F (x,s)).1 j) : j∉I := fun mem=>outside (closed mem (by unfold Adj at p ⊢;rwa [sym]))
    refine ⟨_,⟨away (base ey),y,hy,t,rfl⟩,_,⟨away (base ez),z,hz,w,rfl⟩,?_,base ey,base ez⟩
    intro same
    unfold Up at ey ez
    rw [same] at ey
    have k:=Option.some.inj (ey.symm.trans ez)
    have bits : (F (y,t)).2=(F (z,w)).2 := by simpa using k
    exact ne (congrArg Prod.fst (inj et ew (Prod.ext same bits)))
  have empty:=forest U out R
  intro x hx s;by_contra outside
  have mem : (F (x,s)).1∈U := ⟨outside,x,hx,s,rfl⟩
  rw [empty] at mem;exact mem

theorem propagate_inside {I : Set V} (closed : ∀ {x y},x∈I → Adj S x y → y∈I)
    (F : V × Bool → V × Bool) (edge : Preserves (Up S) F) {x y : V}
    (sym : ∀ u v,S u v=S v u) (p : Reach (Adj S) x y) (hy : ∀ t,(F (y,t)).1∈I) :
    ∀ s,(F (x,s)).1∈I := by
  intro s
  obtain ⟨t,path⟩:=lift_walk s p
  have q := path.lift F (fun _ _ h=>edge h)
  have back {z w : V × Bool} (q : Reach (Up S) z w) : w.1∈I → z.1∈I := by
    induction q with
    | refl => exact id
    | tail _ h ih =>
      exact fun mem=>ih (closed mem (by unfold Adj;rw [sym];exact Option.isSome_iff_exists.mpr ⟨_,h⟩))
  exact back q (hy t)
end
end CyclicGrid.HostGraph

namespace CyclicGrid.HostMarks
open Equiv Finset Pins GridCycleWalls AvoidanceClasses HostGraph
noncomputable section
open Classical
universe u
variable {a b u v : ℕ} {M : Fin a → Fin b → Option Bool}

def fromCycle (C : Cycle M) : Set (Vertex a b) :=
  Sum.elim (fun r => r∈Set.range C.rows) (fun c => c∈Set.range C.cols)

theorem cycle_two (C : Cycle M) : TwoNeighbors (incidence M) (fromCycle C) := by
  have step (i : Fin C.k) : finRotate C.k i≠i := by
    letI : NeZero C.k := ⟨by have := C.two;omega⟩
    intro h
    have z:=congrArg Fin.val h
    rw [finRotate_apply,Fin.val_add] at z
    have k:=C.two
    have one : (1 : Fin C.k).val=1 := by simp [Fin.val_one, Nat.mod_eq_of_lt (show 1<C.k by omega)]
    rw [one] at z
    by_cases lt : i.val+1<C.k
    · rw [Nat.mod_eq_of_lt lt] at z;omega
    · have eq : i.val+1=C.k := by omega
      rw [eq,Nat.mod_self] at z;omega
  rintro (r|c) ⟨i,rfl⟩
  · let j := (finRotate C.k).symm i
    have ji : finRotate C.k j=i := (finRotate C.k).apply_symm_apply i
    exact ⟨.inr (C.cols i),⟨i,rfl⟩,.inr (C.cols j),⟨j,rfl⟩,
      fun h=>step j (ji.trans (C.cols.injective (Sum.inr.inj h))),C.cell i,
      by change (M (C.rows i) (C.cols j)).isSome = true;simpa only [ji] using C.nextCell j⟩
  · exact ⟨.inl (C.rows i),⟨i,rfl⟩,.inl (C.rows (finRotate C.k i)),⟨_,rfl⟩,
      fun h=>step i (C.rows.injective (Sum.inl.inj h)).symm,C.cell i,C.nextCell i⟩

def embedVertex (r : Fin u ↪o Fin a) (c : Fin v ↪o Fin b) : Vertex u v → Vertex a b :=
  Sum.map r c

/-- A single distinguished vertex with both images in its home component suffices. -/
theorem anchored_target (r : Fin u ↪o Fin a) (c : Fin v ↪o Fin b)
    (C : Cycle (fun i j => M (r i) (c j))) (conn : Connected (incidence (fun i j => M (r i) (c j))))
    (closed : ∀ {x y},x∈Set.range (embedVertex r c) → Adj (incidence M) x y → y∈Set.range (embedVertex r c))
    (root : Vertex u v)
    (anchor : ∀ T : Trace M,∀ s,(T.vmap (embedVertex r c root,s)).1∈Set.range (embedVertex r c))
    (H : OccupiedBands M) (n : ℕ) : BoardTarget.{u} M n := by
  let D : Cycle M := {
    k:=C.k, two:=C.two, rows:=C.rows.trans r.toEmbedding
    cols:=C.cols.trans c.toEmbedding, cell:=C.cell, nextCell:=C.nextCell }
  apply cycle_trace_target D H _ n
  intro T
  let E := embedVertex r c
  have base (x : Vertex u v) : ∀ s,(T.vmap (E x,s)).1∈Set.range E := by
    have lifts {i j : Vertex u v} (h : Adj (incidence (fun i j=>M (r i) (c j))) i j) : Adj (incidence M) (E i) (E j) := by
      cases i <;> cases j <;> exact h
    have path := (conn x root).lift E (fun _ _ h=>lifts h)
    exact propagate_inside closed T.vmap T.preserves incidence_sym path (anchor T)
  have hr (i : Fin u) (s : Bool) : ∃ j,r j=T.f (r i) s := by
    obtain ⟨j|j,h⟩:=base (.inl i) s
    · exact ⟨j,Sum.inl.inj h⟩
    · cases h
  have hc (i : Fin v) (s : Bool) : ∃ j,c j=T.g (c i) s := by
    obtain ⟨j|j,h⟩:=base (.inr i) s
    · cases h
    · exact ⟨j,Sum.inr.inj h⟩
  obtain ⟨f,g⟩:=fixed_subgrid r c conn T hr hc
  exact ⟨fun i s=>f (C.rows i) s,fun i s=>g (C.cols i) s⟩

/-- The connected component containing the chosen cycle is the sole cyclic component.
All remaining components can be arbitrarily large forests, interleaved on either axis. -/
theorem forest_extras_target (r : Fin u ↪o Fin a) (c : Fin v ↪o Fin b)
    (C : Cycle (fun i j => M (r i) (c j))) (conn : Connected (incidence (fun i j => M (r i) (c j))))
    (closed : ∀ {x y},x∈Set.range (embedVertex r c) → Adj (incidence M) x y → y∈Set.range (embedVertex r c))
    (forest : ForestOutside (incidence M) (Set.range (embedVertex r c))) (H : OccupiedBands M) (n : ℕ) :
    BoardTarget.{u} M n := by
  let D : Cycle M := {
    k:=C.k, two:=C.two, rows:=C.rows.trans r.toEmbedding
    cols:=C.cols.trans c.toEmbedding, cell:=C.cell, nextCell:=C.nextCell }
  let z : Fin C.k := ⟨0,by have := C.two;omega⟩
  apply anchored_target r c C conn closed (.inl (C.rows z)) _ H n
  intro T
  exact recurrent_images_inside (incidence_sym (M:=M)) _ (fromCycle D)
    closed forest (cycle_two D) T.vmap T.preserves T.locally_injective (.inl (D.rows z)) ⟨z,rfl⟩

def degree (S : Vertex a b → Vertex a b → Option Bool) (x : Vertex a b) :=
  Fintype.card {y // Adj S x y}

theorem degree_mono (T : Trace M) (x : Vertex a b) (s : Bool) :
    degree (incidence M) x ≤ degree (incidence M) (T.vmap (x,s)).1 := by
  let S := incidence M
  let tr (y : {y // Adj S x y}) := (y.val,s ^^ (S x y.val).getD false)
  have adj (y : {y // Adj S x y}) : Up S (x,s) (tr y) := by
    obtain ⟨d,hd⟩:=Option.isSome_iff_exists.mp y.property
    simp [Up,tr,hd]
  let dest (y : {y // Adj S x y}) : {z // Adj S (T.vmap (x,s)).1 z} :=
    ⟨(T.vmap (tr y)).1, Option.isSome_iff_exists.mpr ⟨_,T.preserves (adj y)⟩⟩
  apply Fintype.card_le_of_injective dest
  intro y z eq
  have a:=T.preserves (adj y)
  have b:=T.preserves (adj z)
  have pr : (T.vmap (tr y)).1=(T.vmap (tr z)).1 := congrArg Subtype.val eq
  unfold Up at a b
  rw [pr] at a
  have bits : (T.vmap (tr y)).2=(T.vmap (tr z)).2 := by simpa using Option.some.inj (a.symm.trans b)
  exact Subtype.ext (congrArg Prod.fst (T.locally_injective (adj y) (adj z) (Prod.ext pr bits)))

/-- Several distinct cyclic components are permitted if one contains a vertex
whose degree strictly exceeds every degree outside it. -/
theorem peak_target (r : Fin u ↪o Fin a) (c : Fin v ↪o Fin b)
    (C : Cycle (fun i j => M (r i) (c j))) (conn : Connected (incidence (fun i j => M (r i) (c j))))
    (closed : ∀ {x y},x∈Set.range (embedVertex r c) → Adj (incidence M) x y → y∈Set.range (embedVertex r c))
    (root : Vertex u v)
    (peak : ∀ z,z∉Set.range (embedVertex r c) → degree (incidence M) z < degree (incidence M) (embedVertex r c root))
    (H : OccupiedBands M) (n : ℕ) : BoardTarget.{u} M n := by
  apply anchored_target r c C conn closed root _ H n
  intro T s;by_contra outside
  exact (peak _ outside).not_ge (degree_mono T _ s)

/-- Arbitrary empty bands can be restored after any of the component tests. -/
theorem padded_target {a' b' : ℕ} {N : Fin a' → Fin b' → Option Bool}
    (r : Fin a ↪o Fin a') (c : Fin b ↪o Fin b') (keep : ∀ i j,N (r i) (c j)=M i j)
    (only : ∀ i j s,N i j=some s → (∃ u,r u=i) ∧ (∃ v,c v=j)) {n : ℕ}
    (p : BoardTarget.{u} M n) : BoardTarget.{u} N n := by
  obtain ⟨d,sz,B,D,ev⟩ := p
  have ra := Fintype.card_le_of_injective r r.injective
  have cb := Fintype.card_le_of_injective c c.injective
  simp only [Fintype.card_fin] at ra cb
  refine ⟨d,sz.trans (by gcongr),B,D,?_⟩
  rw [trim r c keep only];exact ev

end
end CyclicGrid.HostMarks
