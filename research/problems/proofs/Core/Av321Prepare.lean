import Core.Av321Circuit
namespace Av321Compiler
open Finset Equiv
open Classical
noncomputable section
variable {R : Type*} [CommRing R]

def fan (x l : ℕ) : List (Op R) :=
  (List.range l).map fun j => .two (x+j) 1 0 1 1

theorem fan_succ (x l : ℕ) : fan (R:=R) x (l+1) = .two x 1 0 1 1 :: fan (x+1) l := by
  simp [fan,List.range_succ_eq_map,Function.comp_def,Nat.add_left_comm,Nat.add_comm]

theorem fan_empty (x l : ℕ) (f : Mask → R) (s : Mask)
    (h : ∀ j ≤ l, x+j ∉ s) : run (fan x l) f s = f s := by
  induction l generalizing x with
  | zero => rfl
  | succ l ih =>
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    simp only [Nat.add_zero] at h0
    rw [fan_succ,run]
    simp only [Op.pull,if_neg h0,if_neg h1]
    apply ih
    intro j hj; simpa only [Nat.add_assoc] using h (1+j) (by omega)

lemma flip_one (x : ℕ) (s : Mask) (a : x∉s) (b : x+1∉s) :
    flip x (insert x s) = insert (x+1) s := by
  unfold flip
  rw [map_insert]
  change insert (swap x (x+1) x) (flip x s) = _
  rw [swap_apply_left,flip_same _ _ (iff_of_false a b)]

theorem fan_one (x l : ℕ) (f : Mask → R) (s : Mask)
    (h : ∀ j ≤ l, x+j ∉ s) :
    run (fan x l) f (insert x s) = ∑ j ∈ range (l+1), f (insert (x+j) s) := by
  induction l generalizing x with
  | zero => simp [fan,run]
  | succ l ih =>
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    simp only [Nat.add_zero] at h0
    have hb : x+1 ∉ insert x s := by simp [h1]
    rw [fan_succ,run]
    simp only [Op.pull,mem_insert_self,if_true,if_neg hb,one_mul,flip_one _ _ h0 h1]
    rw [fan_empty,ih, sum_range_succ' (fun j => f (insert (x+j) s)) (l+1)]
    · simp [Nat.add_left_comm,add_comm]
    · intro j hj; simpa only [Nat.add_assoc] using h (1+j) (by omega)
    · intro j hj
      rw [mem_insert,not_or]
      exact ⟨by omega,by simpa only [Nat.add_assoc] using h (1+j) (by omega)⟩

def home (n k : ℕ) : Mask := (range k).image (·*n)
def chosen {n k : ℕ} (v : Fin k → Fin n) : Mask :=
  univ.image fun i => i.val*n+(v i).val

def prep (n k : ℕ) : List (Op R) :=
  (List.range k).flatMap fun i => fan (i*n) (n-1)

theorem prep_succ (n k : ℕ) : prep (R:=R) n (k+1) = prep n k ++ fan (k*n) (n-1) := by
  simp [prep,List.range_succ]

theorem chosen_lt {n k : ℕ} (v : Fin k → Fin n) {z : ℕ} (hz : z∈chosen v) :
    z<k*n := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  calc
    i.val*n+(v i).val < (i.val+1)*n := by rw [Nat.add_mul]; simp
    _ ≤ k*n := Nat.mul_le_mul_right _ i.isLt

theorem chosen_snoc {n k : ℕ} (f : Fin k → Fin n) (j : Fin n) :
    chosen (Fin.snoc f j) = insert (k*n+j.val) (chosen f) := by
  ext a
  simp only [chosen,mem_image,mem_univ,true_and,mem_insert]
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · exact Or.inr ⟨i,by simp⟩
  · rintro (rfl|⟨i,rfl⟩)
    · exact ⟨Fin.last k,by simp⟩
    · exact ⟨i.castSucc,by simp⟩

theorem prepare_all {n : ℕ} (hn : 0<n) (k : ℕ) (f : Mask → R) (s : Mask)
    (hs : ∀ z ∈ s, k*n ≤ z) :
    run (prep n k) f (home n k ∪ s) = ∑ v : Fin k → Fin n, f (chosen v ∪ s) := by
  induction k generalizing f s with
  | zero => simp [prep,home,chosen,run]
  | succ k ih =>
    have hhome : home n (k+1) ∪ s = home n k ∪ insert (k*n) s := by
      ext; simp [home,range_add_one,or_comm]
    rw [hhome,prep_succ,run_append,ih]
    · rw [← (Fin.snocEquiv (fun _ : Fin (k+1) => Fin n)).sum_comp]
      simp only [Fintype.sum_prod_type]
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [show chosen v ∪ insert (k*n) s = insert (k*n) (chosen v ∪ s) by ext; simp [or_left_comm,or_assoc,or_comm]]
      rw [fan_one]
      · rw [show n-1+1=n by omega,←Fin.sum_univ_eq_sum_range]
        apply sum_congr rfl
        intro j _
        change _ = f (chosen (Fin.snoc v j) ∪ s)
        rw [chosen_snoc,insert_union]
      · intro a ha hx
        rcases mem_union.mp hx with hl|hr
        · have := chosen_lt v hl; omega
        · have p := hs _ hr; rw [Nat.succ_mul] at p; omega
    · intro z hz; rcases mem_insert.mp hz with rfl|hz
      · rfl
      · have p := hs _ hz; rw [Nat.succ_mul] at p; omega
end
end Av321Compiler
