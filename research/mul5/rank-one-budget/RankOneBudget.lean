import WeightBudget

/-! Local simulation when a single higher direction is represented by the
first product of two available quadratic wires. All averages are ordinary
integer support counts of Boolean functions. -/
namespace EightInputLifts.RankOneBudget
open SevenInputLifts.Semantic
open WeightBudget

private theorem swap4 (p q r s : Bool) : ((p ^^ q) ^^ (r ^^ s)) = ((p ^^ r) ^^ (q ^^ s)) := by decide +revert
private theorem ac (b : Bool) : Affine (fun _ : Cube n => b) := by intro u x; rfl
private theorem aq {f : Fn n} (h : Affine f) : Quadratic f := by
  intro u; rw [show delta u f = fun _ => delta u f (origin n) from funext (h u)]; exact ac _
private theorem qa {f g : Fn n} (h : Quadratic f) (k : Quadratic g) : Quadratic (plus f g) := by
  intro u; rw [show delta u (plus f g) = plus (delta u f) (delta u g) from funext fun x => swap4 ..]
  exact affine_plus (h u) (k u)
private theorem wire_quad {ds : List (Fn n)} (h : Circuit true ds) {f : Fn n} (hf : Available ds f) :
    Quadratic f := by
  have all : ∀ a ∈ ds, Quadratic a := by
    clear hf
    induction h with
    | empty => simp
    | step _ _ _ fac ih =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact affine_product_quadratic (fac rfl).1 (fac rfl).2
      · exact ih _ ha
  induction hf with
  | affine h => exact aq h
  | gate h => exact all _ h
  | add _ _ ih jh => exact qa ih jh

private theorem tadd (d : Nat) (f g : Cube d → Nat) :
    total d (fun x => f x+g x) = total d f + total d g := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [total]; rw [ih,ih]; omega
private theorem tconst (d b : Nat) : total d (fun _ => b) = 2^d*b := by
  induction d with
  | zero => simp [total]
  | succ d ih => simp only [total,ih,Nat.pow_succ,Nat.mul_comm (2^d) 2,Nat.mul_assoc]; omega
private theorem inter (d n : Nat) (f : Cube d → Cube n → Nat) :
    total d (fun j => total n (f j)) = total n (fun x => total d (fun j => f j x)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change total d (fun j => total n (f (false,j))) + total d (fun j => total n (f (true,j))) =
      total n (fun x => total d (fun j => f (false,j) x) + total d (fun j => f (true,j) x))
    rw [tadd,ih,ih]
private theorem min_avg (d : Nat) (f : Cube d → Nat) : ∃ j, 2^d*f j ≤ total d f := by
  induction d with
  | zero => exact ⟨(),by simp [total]⟩
  | succ d ih =>
    obtain ⟨a,ha⟩ := ih (fun j => f (false,j))
    obtain ⟨b,hb⟩ := ih (fun j => f (true,j))
    change 2^d*f (false,a) ≤ _ at ha
    change 2^d*f (true,b) ≤ _ at hb
    by_cases cmp : 2^d*f (false,a) ≤ 2^d*f (true,b)
    · exact ⟨(false,a),by simp only [total,Nat.pow_succ,Nat.mul_comm (2^d) 2,Nat.mul_assoc]; omega⟩
    · exact ⟨(true,b),by simp only [total,Nat.pow_succ,Nat.mul_comm (2^d) 2,Nat.mul_assoc]; omega⟩
private theorem wt_le (f : Fn n) : wt f ≤ 2^n := by
  induction n with
  | zero => cases h : f () <;> simp [wt,total,h]
  | succ n ih =>
    have l := ih (fun j => f (false,j))
    have r := ih (fun j => f (true,j))
    change wt (fun j => f (false,j)) + wt (fun j => f (true,j)) ≤ _
    rw [Nat.pow_succ]; omega
private theorem wt_lt {f : Fn n} (x : Cube n) (h : f x = false) : wt f < 2^n := by
  induction n with
  | zero => cases x; simp [wt,total,h]
  | succ n ih =>
    rcases x with ⟨b,x⟩
    change wt (fun j => f (false,j)) + wt (fun j => f (true,j)) < _
    rw [Nat.pow_succ]
    cases b
    · have hl := ih (f := fun j => f (false,j)) x h
      have hr := wt_le (fun j => f (true,j))
      omega
    · have hl := wt_le (fun j => f (false,j))
      have hr := ih (f := fun j => f (true,j)) x h
      omega

def toggle (p q : Fn n) (a b : Bool) : Fn n := fun x => ((a && q x) ^^ (b && p x)) ^^ (a && b)
private theorem toggle_old {ds : List (Fn n)} (hp : Available ds p) (hq : Available ds q)
    (a b : Bool) : Available ds (toggle p q a b) := by
  unfold toggle
  cases a <;> cases b <;> simp only [Bool.false_and,Bool.true_and,Bool.false_xor,
    Bool.xor_false] <;> first | exact hp | exact hq | exact .affine (ac false) |
    exact Available.add (.add hq hp) (.affine (ac true))

def Affordable (ds : List (Fn n)) (cost : Nat) (f : Fn n) : Prop :=
  ∃ r : Fn n, Available ds r ∧ Realizable cost (plus f r)

/-- Pick the lightest of 16 affine corrections. -/
private theorem lightest (z : Fn n) (fix : Cube 4 → Fn n) :
    ∃ j, 16 * wt (plus z (fix j)) ≤ total n (fun x => total 4 (fun j => ((plus z (fix j)) x).toNat)) := by
  obtain ⟨j,h⟩ := min_avg 4 (fun j => wt (plus z (fix j)))
  refine ⟨j,?_⟩
  rw [← inter 4 n (fun j x => ((plus z (fix j)) x).toNat)]
  exact h

private theorem affordable_low {ds : List (Fn n)} (built : Circuit true ds) {u v p q : Fn n}
    (hu : Available ds u) (hv : Available ds v) (hp : Available ds p) (hq : Available ds q)
    (c : Bool) (z : Fn n) (he : ∀ x, z x = ((p x && q x) ^^ (c && (u x && v x))))
    (hz : Quadratic z) : Affordable ds (if c then 2 else 1) z := by
  let fix (j : Cube 4) := plus (toggle p q j.1 j.2.1)
    (if c then toggle u v j.2.2.1 j.2.2.2.1 else fun _ => false)
  have known (j) : Available ds (fix j) := by
    apply Available.add (toggle_old hp hq ..)
    cases c <;> first | exact .affine (ac false) | exact toggle_old hu hv ..
  have identity (a b d e t : Bool) :
      total 4 (fun j : Cube 4 =>
        ((((a && b) ^^ (t && (d && e))) ^^
          (((j.1 && b) ^^ (j.2.1 && a) ^^ (j.1 && j.2.1)) ^^
            (if t then ((j.2.2.1 && e) ^^ (j.2.2.2.1 && d) ^^ (j.2.2.1 && j.2.2.2.1)) else false)))).toNat)
        = (if t then 6 else 4) := by decide +revert
  obtain ⟨j,light⟩ := lightest z fix
  have eq : (fun x => total 4 (fun j => ((plus z (fix j)) x).toNat)) = fun _ => (if c then 6 else 4) := by
    funext x
    have id := identity (p x) (q x) (u x) (v x) c
    cases c <;> simpa [plus,he,fix,toggle] using id
  rw [eq,tconst] at light
  refine ⟨fix j,known j,?_⟩
  have quad := qa hz (wire_quad built (known j))
  cases c
  · apply one_of_strict_three_eighths quad
    have pos := Nat.two_pow_pos n
    simp at light
    omega
  · apply flat_of_weight 2 quad
    simp at light ⊢
    omega

/-- When the high representative occurs as a factor, the four birth fibers
partition the support of the other factor. Averaging over all sixteen
corrected products gives a strict bound as soon as that factor has a zero. -/
private theorem affordable_feedback {ds : List (Fn n)} (built : Circuit true ds) {u v p y : Fn n}
    (hu : Available ds u) (hv : Available ds v) (hp : Available ds p) (hy : Available ds y)
    (nonquad : ¬ Quadratic (prod u v)) (z : Fn n)
    (he : ∀ x, z x = ((p x ^^ (u x && v x)) && y x)) (hz : Quadratic z) : Affordable ds 1 z := by
  classical
  have nonunit : ∃ x, y x = false := by
    apply Classical.byContradiction
    intro bad
    have yes (x) : y x = true := by cases h : y x <;> first | rfl | exact (bad ⟨x,h⟩).elim
    have eq : plus z p = prod u v := by funext x; simp [plus,prod,he,yes,Bool.xor_comm]
    exact nonquad (eq ▸ qa hz (wire_quad built hp))
  let fix (j : Cube 4) := toggle (plus p (toggle u v j.1 j.2.1)) y j.2.2.1 j.2.2.2.1
  have known (j) : Available ds (fix j) :=
    toggle_old (.add hp (toggle_old hu hv ..)) hy ..
  have identity (a b d e : Bool) :
      total 4 (fun j : Cube 4 =>
        ((((a ^^ (d && e)) && b) ^^ ((j.2.2.1 && b) ^^
          (j.2.2.2.1 && (a ^^ ((j.1 && e) ^^ (j.2.1 && d) ^^ (j.1 && j.2.1)))) ^^
          (j.2.2.1 && j.2.2.2.1)))).toNat) = 4 + b.toNat + b.toNat := by decide +revert
  obtain ⟨j,light⟩ := lightest z fix
  have eq : (fun x => total 4 (fun j => ((plus z (fix j)) x).toNat)) =
      fun x => 4 + (y x).toNat + (y x).toNat := by
    funext x; simpa only [plus,he,fix,toggle] using identity (p x) (y x) (u x) (v x)
  rw [eq,tadd,tadd,tconst] at light
  obtain ⟨x,hx⟩ := nonunit
  have lt := wt_lt x hx
  refine ⟨fix j,known j,one_of_strict_three_eighths (qa hz (wire_quad built (known j))) ?_⟩
  change 16 * wt (plus z (fix j)) ≤ 2^n*4 + wt y + wt y at light
  omega

private def scaled (t : Bool) (p : Fn n) : Fn n := fun x => t && p x
private theorem scaled_old {ds : List (Fn n)} (t : Bool) (h : Available ds p) :
    Available ds (scaled t p) := by
  unfold scaled
  cases t <;> simp only [Bool.false_and,Bool.true_and]
  · exact .affine (ac false)
  · exact h
private theorem shifted {ds : List (Fn n)} {z t : Fn n} (ht : Available ds t)
    (h : Affordable ds k (plus z t)) : Affordable ds k z := by
  obtain ⟨f,hf,fit⟩ := h
  refine ⟨plus t f,.add ht hf,?_⟩
  have eq : plus (plus z t) f = plus z (plus t f) := by funext x; simp [plus]
  exact eq ▸ fit

private theorem feedback_normalize {ds : List (Fn n)} (hd : Circuit true ds) {u v p q : Fn n}
    (hu : Available ds u) (hv : Available ds v) (hp : Available ds p) (hq : Available ds q)
    (nonquad : ¬ Quadratic (prod u v)) (b c : Bool) {z : Fn n} (hz : Quadratic z)
    (he : ∀ x, let h := u x && v x
      z x = (((p x ^^ h) && (q x ^^ (b && h))) ^^ (c && h))) : Affordable ds 1 z := by
  let y := plus (plus q (scaled b p)) (fun _ => c ^^ b)
  let t := scaled c p
  have hy : Available ds y := .add (.add hq (scaled_old b hp)) (.affine (ac _))
  have ht : Available ds t := scaled_old c hp
  apply shifted ht
  apply affordable_feedback hd hu hv hp hy nonquad _ _ (qa hz (wire_quad hd ht))
  intro x
  have norm (l r h b c : Bool) :
      ((((l ^^ h) && (r ^^ (b && h))) ^^ (c && h)) ^^ (c && l)) =
        ((l ^^ h) && ((r ^^ (b && l)) ^^ (c ^^ b))) := by decide +revert
  simpa only [plus,y,t,scaled,he] using norm (p x) (q x) (u x && v x) b c

/-- Only a new high-valued product with two low factors can incur the
second product in the flat simulation. Feedback through the high class costs
one regardless of the polarity of the returned high part. -/
theorem step_budget {ds : List (Fn n)} (hd : Circuit true ds) {u v p q : Fn n}
    (hu : Available ds u) (hv : Available ds v) (hp : Available ds p) (hq : Available ds q)
    (nonquad : ¬ Quadratic (prod u v)) (a b c : Bool) {z : Fn n} (hz : Quadratic z)
    (he : ∀ x, let h := u x && v x
      z x = (((p x ^^ (a && h)) && (q x ^^ (b && h))) ^^ (c && h))) :
    Affordable ds (if (!a && !b && c) then 2 else 1) z := by
  cases a
  · cases b
    · simpa using affordable_low hd hu hv hp hq c z (by simpa using he) hz
    · apply feedback_normalize hd hu hv hq hp nonquad false c hz
      simpa [Bool.and_comm] using he
  · apply feedback_normalize hd hu hv hp hq nonquad b c hz
    simpa using he

private theorem include_wire {ds es : List (Fn n)} (inc : ∀ g ∈ ds, g ∈ es) (h : Available ds f) :
    Available es f := by
  induction h with
  | affine h => exact .affine h
  | gate h => exact .gate (inc _ h)
  | add _ _ ih jh => exact .add ih jh
private theorem join_flat {xs ys : List (Fn n)} (hx : Circuit true xs) (hy : Circuit true ys) :
    Circuit true (xs++ys) := by
  induction hx with
  | empty => exact hy
  | step _ _ _ h ih =>
    exact .step ih (.affine (h rfl).1) (.affine (h rfl).2) h

private theorem materialize {ds : List (Fn n)} (built : Circuit true ds) {z : Fn n}
    (h : Affordable ds k z) : ∃ es : List (Fn n), Circuit true es ∧ es.length ≤ ds.length+k ∧
      Available es z ∧ ∀ f, Available ds f → Available es f := by
  obtain ⟨r,hr,extra,he,len,hs⟩ := h
  have keep : ∀ f, Available ds f → Available (extra++ds) f :=
    fun _ h => include_wire (by intros; simp_all) h
  have small : Available (extra++ds) (plus z r) := include_wire (by intros; simp_all) hs
  refine ⟨extra++ds,join_flat he built,by simp; omega,?_,keep⟩
  have eq : plus (plus z r) r = z := by funext x; simp [plus]
  exact eq ▸ Available.add small (keep r hr)

/-- Every pair of nonquadratic gate values has quadratic difference.
For a history with a high value this is exactly higher rank one. -/
def Aligned (xs : List (Fn n)) := ∀ f ∈ xs, ∀ g ∈ xs,
  ¬ Quadratic f → ¬ Quadratic g → Quadratic (plus f g)

noncomputable def highCount {n} (xs : List (Fn n)) : Nat := by
  classical
  exact (xs.filter (fun g => decide (¬ Quadratic g))).length

private def Models (h : Fn n) (ds : List (Fn n)) (f : Fn n) :=
  ∃ r : Fn n, ∃ c : Bool, Available ds r ∧ ∀ x, f x = (r x ^^ (c && h x))

private theorem models_wires {h : Fn n} {xs ds : List (Fn n)}
    (cover : ∀ g ∈ xs, Models h ds g) {f} (hf : Available xs f) : Models h ds f := by
  induction hf with
  | affine ha => exact ⟨_,false,.affine ha,by simp⟩
  | gate hg => exact cover _ hg
  | add _ _ ih jh =>
    obtain ⟨r,a,hr,er⟩ := ih
    obtain ⟨s,b,hs,es⟩ := jh
    refine ⟨plus r s,a ^^ b,.add hr hs,?_⟩
    intro x
    simp only [plus,er,es]
    have eq (l r a b v : Bool) : ((l ^^ (a && v)) ^^ (r ^^ (b && v))) =
        ((l ^^ r) ^^ ((a ^^ b) && v)) := by decide +revert
    exact eq ..

/-- Count only products of two quadratic operands that produce a high value.
This statistic belongs to the chronological choice of operands. -/
noncomputable def charge (p q : Fn n) : Nat := by
  classical
  exact if Quadratic p ∧ Quadratic q ∧ ¬ Quadratic (prod p q) then 1 else 0

inductive History {n : Nat} : List (Fn n) → Nat → Prop where
  | empty : History [] 0
  | step {xs : List (Fn n)} {paid : Nat} {p q : Fn n} : History xs paid →
      Available xs p → Available xs q → History (prod p q :: xs) (paid + charge p q)

private theorem physical {xs : List (Fn n)} (h : History xs paid) : Circuit false xs := by
  induction h with
  | empty => exact .empty
  | step _ p q ih => exact .step ih p q (by intro e; cases e)

private theorem exists_history {xs : List (Fn n)} (h : Circuit false xs) :
    ∃ paid, History xs paid ∧ paid ≤ highCount xs := by
  classical
  induction h with
  | empty => exact ⟨0,.empty,by simp [highCount]⟩
  | @step old p q prev hp hq _ ih =>
    obtain ⟨paid,h,le⟩ := ih
    refine ⟨paid+charge p q,.step h hp hq,?_⟩
    by_cases low : Quadratic (prod p q)
    · simpa [charge,highCount,low] using le
    · simp [highCount,low,charge] at *
      split <;> omega

private theorem all_wire {xs : List (Fn n)} (h : ∀ g ∈ xs, Quadratic g) {f} (hf : Available xs f) :
    Quadratic f := by
  induction hf with
  | affine ha => exact aq ha
  | gate hg => exact h _ hg
  | add _ _ ih jh => exact qa ih jh

private structure Simulation (xs : List (Fn n)) (paid : Nat) where
  u : Fn n
  v : Fn n
  born : prod u v ∈ xs
  high : ¬ Quadratic (prod u v)
  flat : List (Fn n)
  built : Circuit true flat
  oldU : Available flat u
  oldV : Available flat v
  cover : ∀ f ∈ xs, Models (prod u v) flat f
  budget : flat.length + 2 ≤ xs.length + paid

private theorem simulate {xs : List (Fn n)} {paid : Nat} (build : History xs paid)
    (aligned : Aligned xs) :
    (∀ g ∈ xs, Quadratic g) ∨ Nonempty (Simulation xs paid) := by
  classical
  induction build with
  | empty => left; simp
  | @step old paid P Q prev hp hq ih =>
    have olds : Aligned old := fun a ha b hb =>
      aligned a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    rcases ih olds with all | hs
    · by_cases low : Quadratic (prod P Q)
      · left; intro g hg; rcases List.mem_cons.mp hg with rfl | hg
        · exact low
        · exact all _ hg
      · right
        obtain ⟨ds,dBuilt,dLen,keep⟩ := flatten (physical prev) all
        refine ⟨⟨P,Q,List.mem_cons_self,low,ds,dBuilt,keep P hp,keep Q hq,?_,?_⟩⟩
        · intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact ⟨fun _ => false,true,.affine (ac false),by simp⟩
          · exact ⟨g,false,keep g (.gate hg),by simp⟩
        · simp [charge,low,all_wire all hp,all_wire all hq,dLen]; omega
    · right
      let s := Classical.choice hs
      obtain ⟨p,a,pa,ep⟩ := models_wires s.cover hp
      obtain ⟨q,b,qb,eq⟩ := models_wires s.cover hq
      let g := prod P Q
      let c := decide (¬ Quadratic g)
      let z := plus g (scaled c (prod s.u s.v))
      have hz : Quadratic z := by
        by_cases lo : Quadratic g
        · have e : z = g := by funext x; simp [z,c,lo,plus,scaled]
          exact e ▸ lo
        · have alg := aligned g List.mem_cons_self (prod s.u s.v)
            (List.mem_cons_of_mem _ s.born) lo s.high
          have e : z = plus g (prod s.u s.v) := by funext x; simp [z,c,lo,plus,scaled]
          exact e ▸ alg
      have productEq (x) : z x =
          (((p x ^^ (a && (s.u x && s.v x))) && (q x ^^ (b && (s.u x && s.v x)))) ^^
            (c && (s.u x && s.v x))) := by
        simp only [z,plus,scaled,g,prod,ep,eq]
      obtain ⟨ds,dBuilt,dLen,new,keep⟩ := materialize s.built
        (step_budget s.built s.oldU s.oldV pa qb s.high a b c hz productEq)
      refine ⟨⟨s.u,s.v,List.mem_cons_of_mem _ s.born,s.high,ds,dBuilt,keep _ s.oldU,
        keep _ s.oldV,?_,?_⟩⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨z,c,new,by intro x; simp only [z,plus,scaled,g]; simp⟩
        · obtain ⟨r,t,hr,er⟩ := s.cover w hw
          exact ⟨r,t,keep _ hr,er⟩
      · have oldbound := s.budget
        change ds.length+2 ≤ old.length+1+(paid+charge P Q)
        by_cases expensive : (!a && !b && c) = true
        · have aa : a = false := by cases a <;> simp_all
          have bb : b = false := by cases b <;> simp_all
          have cc : c = true := by simpa [aa,bb] using expensive
          have hP : P = p := funext fun x => by simpa [aa] using ep x
          have hQ : Q = q := funext fun x => by simpa [bb] using eq x
          have lP : Quadratic P := hP ▸ wire_quad s.built pa
          have lQ : Quadratic Q := hQ ▸ wire_quad s.built qb
          have non : ¬ Quadratic (prod P Q) := of_decide_eq_true cc
          have fee : charge P Q = 1 := by simp [charge,lP,lQ,non]
          simp only [expensive,ite_true] at dLen
          rw [fee]; omega
        · simp [expensive] at dLen
          omega

/-- Single-direction simulation charges one extra flat product only for
a high output formed from two quadratic operand values, after using the
first such product as a free symbolic direction. -/
theorem low_birth_bound {xs : List (Fn n)} (history : History xs paid) (aligned : Aligned xs)
    (nonzero : ∃ g ∈ xs, ¬ Quadratic g) :
    ∃ ds : List (Fn n), Circuit true ds ∧ ds.length+2 ≤ xs.length+paid ∧
      ∀ f, Available xs f → Quadratic f → Available ds f := by
  rcases simulate history aligned with low | hs
  · obtain ⟨g,hg,h⟩ := nonzero
    exact (h (low _ hg)).elim
  · let s := Classical.choice hs
    refine ⟨s.flat,s.built,s.budget,?_⟩
    intro f hf qf
    obtain ⟨r,c,hr,e⟩ := models_wires s.cover hf
    cases c
    · have eq : f = r := funext fun x => by simpa using e x
      exact eq ▸ hr
    · have eq : plus f r = prod s.u s.v := by
        funext x
        simp [plus,e,Bool.xor_comm]
      exact (s.high (eq ▸ qa qf (wire_quad s.built hr))).elim

theorem transfer_of_two_low_births {xs : List (Fn n)} (h : History xs paid) (aligned : Aligned xs)
    (few : paid ≤ 2) :
    ∃ ds : List (Fn n), Circuit true ds ∧ ds.length ≤ xs.length ∧
      ∀ f, Available xs f → Quadratic f → Available ds f := by
  classical
  by_cases high : ∃ g ∈ xs, ¬ Quadratic g
  · obtain ⟨ds,hd,len,outputs⟩ := low_birth_bound h aligned high
    exact ⟨ds,hd,by omega,outputs⟩
  · obtain ⟨ds,hd,len,keep⟩ := flatten (physical h) (fun g hg =>
        Classical.byContradiction (fun bad => high ⟨g,hg,bad⟩))
    exact ⟨ds,hd,by omega,fun f hf _ => keep f hf⟩

/-- Every quadratic output of a higher-rank-one circuit is simultaneously
available in one flat circuit. Beyond the first two high-valued gates, this
bound charges at most one extra flat gate per high-valued gate. -/
theorem high_count_bound {xs : List (Fn n)} (build : Circuit false xs) (aligned : Aligned xs)
    (nonzero : ∃ g ∈ xs, ¬ Quadratic g) :
    ∃ ds : List (Fn n), Circuit true ds ∧ ds.length+2 ≤ xs.length+highCount xs ∧
      ∀ f, Available xs f → Quadratic f → Available ds f := by
  obtain ⟨paid,h,hle⟩ := exists_history build
  obtain ⟨ds,hd,len,outputs⟩ := low_birth_bound h aligned nonzero
  exact ⟨ds,hd,by omega,outputs⟩

theorem two_high_gates_transfer {xs : List (Fn n)} (build : Circuit false xs)
    (aligned : Aligned xs) (few : highCount xs ≤ 2) :
    ∃ ds : List (Fn n), Circuit true ds ∧ ds.length ≤ xs.length ∧
      ∀ f, Available xs f → Quadratic f → Available ds f := by
  classical
  by_cases high : ∃ g ∈ xs, ¬ Quadratic g
  · obtain ⟨ds,hd,len,outputs⟩ := high_count_bound build aligned high
    exact ⟨ds,hd,by omega,outputs⟩
  · obtain ⟨ds,hd,len,keep⟩ := flatten build (fun g hg =>
        Classical.byContradiction (fun h => high ⟨g,hg,h⟩))
    exact ⟨ds,hd,by omega,fun f hf _ => keep f hf⟩

#print axioms step_budget
#print axioms low_birth_bound
#print axioms transfer_of_two_low_births
#print axioms high_count_bound
#print axioms two_high_gates_transfer
end EightInputLifts.RankOneBudget
