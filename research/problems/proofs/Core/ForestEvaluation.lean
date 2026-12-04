import Core.ForestCanonical
import Core.ForestDirection
namespace ForestGrid
open Finset Equiv EasyGrid AvoidanceClasses GridCycleWalls
open CyclicGrid.HostMarks (Vertex incidence incidence_sym)
open CyclicGrid.HostGraph (ForestOutside)
variable {a b n : ℕ} {R : Type*} [CommRing R]
abbrev Counts (a b n : ℕ) := Cell a b → Fin (n+1)
def values (H : Counts a b n) (c : Cell a b) := (H c).val
def inc (u : Counts a b n) (c : Cell a b) : Counts a b n :=
  fun v=>Fin.ofNat (n+1) (u v + if c=v then 1 else 0 : ℕ)
def next (M : Fin a → Fin b → Option Bool) (s : Vertex a b → Bool)
    (q : Machine a b × Counts a b n) (c : Cell a b) :=
  (transition M s q.1 c,inc q.2 c)
noncomputable section
open Classical
def forestValue (M : Fin a → Fin b → Option Bool) (s : Vertex a b → Bool) (signed : Bool)
    (A : Matrix (Fin n) (Fin n) R) : R :=
  ∑ H : Counts a b n,transfer (next (n:=n) M s)
    (fun q=>edgeValue signed (rowAx s) (colAx s) (values H) A (q.1,values q.2))
    (fun q=>finalValue (values H) {z | finalTest M s z=true} (q.1,values q.2)) n (start,0)

theorem transfer_bounded (M : Fin a → Fin b → Option Bool) (s : Vertex a b → Bool) (signed : Bool)
    (A : Matrix (Fin n) (Fin n) R) (H : Counts a b n) (m : ℕ)
    (q : Machine a b) (u : Counts a b n) (room : ∀ c,values u c+m≤n) :
    transfer (next (n:=n) M s)
      (fun z=>edgeValue signed (rowAx s) (colAx s) (values H) A (z.1,values z.2))
      (fun z=>finalValue (values H) {z | finalTest M s z=true} (z.1,values z.2)) m (q,u) =
    transfer (gridStep (transition M s)) (edgeValue signed (rowAx s) (colAx s) (values H) A)
      (finalValue (values H) {z | finalTest M s z=true}) m (q,values u) := by
  induction m generalizing q u with
  | zero => rfl
  | succ m ih =>
    simp only [transfer];apply sum_congr rfl;intro c _
    have eq: values (inc u c)=advance (values u) c := by
      funext v;change (_ % (n+1))=_
      rw [Nat.mod_eq_of_lt];rfl
      have hv:=room v;unfold values at hv;split_ifs <;> omega
    have fits (v) : values (inc u c) v+m≤n := by
      rw [eq];have hv:=room v;unfold advance;split_ifs <;> omega
    have h:=ih (transition M s q c) (inc u c) fits
    rw [eq] at h;exact congrArg (_ * ·) h

abbrev TableIndex (a b n : ℕ) := Fin (n+1) × Machine a b × Counts a b n × Counts a b n

theorem table_size (a b n : ℕ) : Fintype.card (TableIndex a b n)=
    Fintype.card (Machine a b)*(n+1)^(2*(a*b)+1) := by
  change Fintype.card (_ × _ × (_ → _) × (_ → _))=_
  simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_fun,pow_succ,two_mul,pow_add];ring

theorem oriented_evaluation (M : Fin a → Fin b → Option Bool) (s : Vertex a b → Bool)
    (dir : Direction M s) (tree : Peel (incidence M) univ) (signed : Bool)
    (A : Matrix (Fin n) (Fin n) R) :
    forestValue M s signed A=if signed then detC (grid M n) A else perC (grid M n) A := by
  let C:=univ.image (values (a:=a) (b:=b) (n:=n))
  have covers (w : Fin n → Cell a b) : used w n ∈ C := by
    have le (c) : used w n c≤n := by
      calc used w n c ≤ ∑ _i : Fin n,1 := sum_le_sum (fun i _=>by split_ifs <;> omega)
           _ = n := by simp
    exact mem_image.mpr ⟨fun c=>⟨used w n c,Nat.lt_succ_of_le (le c)⟩,mem_univ _,rfl⟩
  have inj : Function.Injective (values (a:=a) (b:=b) (n:=n)) :=
    fun _ _ h=> funext (fun c=>Fin.ext (congrFun h c))
  unfold forestValue
  simp_rw [transfer_bounded M s signed A _ n start 0 (fun _=>by simp [values])]
  have z:=grid_evaluation signed (rowAx s) (colAx s) (rx_ok _) (cy_ok _) A (transition M s)
    start {z | finalTest M s z=true} C (fun w _=>covers w) (grid M n)
    (forest_image M s dir tree n) (forest_unique M s dir)
  unfold C at z;rw [sum_image (fun _ _ _ _ eq=>inj eq)] at z;exact z

/-- A deterministic direction search, independent of both ring and input size.
The table includes remaining length, recognizer, final content and prefix content. -/
theorem forest_evaluation (M : Fin a → Fin b → Option Bool) (forest : ForestOutside (incidence M) ∅) :
    (∀ n,Fintype.card (TableIndex a b n)=Fintype.card (Machine a b)*(n+1)^(2*(a*b)+1)) ∧
    ∀ {R : Type*} [CommRing R] {n : ℕ} (signed : Bool) (A : Matrix (Fin n) (Fin n) R),
      forestValue M (directionFor M) signed A=if signed then detC (grid M n) A else perC (grid M n) A := by
  have tr:=peel_of_forest forest univ
  exact ⟨table_size a b,fun signed A=>oriented_evaluation M _ (directionFor_ok M tr) tr signed A⟩
end
end ForestGrid
