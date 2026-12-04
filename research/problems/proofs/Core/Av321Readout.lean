import Core.Av321Prepare
import Core.Av321Adjoint
namespace Av321Compiler
open Finset Equiv
open Classical
noncomputable section
variable {R : Type*} [CommRing R]

def packed {n k : ℕ} (i : Fin k) (j : Fin n) := i.val*n+j.val

lemma packed_div {n k : ℕ} (i : Fin k) (j : Fin n) :
    packed i j / n = i.val := by
  have hn : n>0 := Nat.zero_lt_of_lt j.isLt
  simp [packed,Nat.add_comm (i.val*n),Nat.add_mul_div_right _ _ hn,Nat.div_eq_of_lt j.isLt]

lemma packed_mod {n k : ℕ} (i : Fin k) (j : Fin n) :
    packed i j % n = j.val := by simp [packed,Nat.add_mod,Nat.mod_eq_of_lt j.isLt]

lemma mem_chosen {n k : ℕ} (v : Fin k → Fin n) (i : Fin k) (j : Fin n) :
    packed i j ∈ chosen v ↔ v i=j := by
  constructor
  · rintro hy
    obtain ⟨r,_,h⟩ := mem_image.mp hy
    change packed r (v r)=packed i j at h
    have h1 := congrArg (· / n) h
    simp only [packed_div] at h1
    have e : r=i := Fin.ext h1; subst r
    exact Fin.ext (by simpa only [packed_mod] using congrArg (· % n) h)
  · rintro rfl; exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

lemma chosen_injective {n k : ℕ} : Function.Injective (@chosen n k) := by
  intro v u eq
  funext i
  exact (mem_chosen v i (u i)).mp (by rw [eq]; simp [mem_chosen])

def Good (s : Mask) (qs : List (ℕ×ℕ)) := ∀ xy∈qs, ¬ (xy.1∈s ∧ xy.2∈s)

lemma pairs_spec {n x y : ℕ} : (x,y)∈pairs n ↔
    ∃ (j i k : Fin n), i<k ∧ x=packed i j ∧ y=packed k j := by
  simp only [pairs,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨j,hj,i,hi,k,⟨hk,hik⟩,hx,hy⟩
    exact ⟨⟨j,hj⟩,⟨i,hi⟩,⟨k,hk⟩,hik,hx.symm,hy.symm⟩
  · rintro ⟨j,i,k,hik,rfl,rfl⟩
    exact ⟨j,j.isLt,i,i.isLt,k,⟨k.isLt,hik⟩,rfl,rfl⟩

lemma good_chosen {n : ℕ} (v : Fin n → Fin n) :
    Good (chosen v) (pairs n) ↔ Function.Injective v := by
  constructor
  · intro h i k e
    by_contra ne
    rcases lt_or_gt_of_ne ne with l|l
    · exact h _ (pairs_spec.mpr ⟨v i,i,k,l,rfl,rfl⟩) ⟨(mem_chosen ..).mpr rfl,(mem_chosen ..).mpr e.symm⟩
    · exact h _ (pairs_spec.mpr ⟨v i,k,i,l,rfl,rfl⟩) ⟨(mem_chosen ..).mpr e.symm,(mem_chosen ..).mpr rfl⟩
  · intro h xy hm both
    obtain ⟨j,i,k,l,eq1,eq2⟩ := pairs_spec.mp (by simpa using hm)
    rw [eq1,eq2] at both
    exact l.ne (h (((mem_chosen ..).mp both.1).trans ((mem_chosen ..).mp both.2).symm))

theorem run_exclusions (qs : List (ℕ×ℕ)) (h : ∀ z∈qs, z.1<z.2)
    (f : Mask → R) (s : Mask) :
    run (qs.flatMap (fun z => exclude z.1 z.2)) f s = if Good s qs then f s else 0 := by
  induction qs with
  | nil => simp [Good,run]
  | cons z qs ih =>
    rw [List.flatMap_cons,run_append,exclude_action _ _ (h _ (by simp)),ih (by simpa using fun u hu => h u (List.mem_cons_of_mem _ hu))]
    by_cases g : z.1∈s ∧ z.2∈s <;> by_cases q : Good s qs <;> simp_all [Good]

lemma injective_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    (∑ v : Fin n → Fin n, if Function.Injective v then ∏ i, A i (v i) else 0) = A.permanent := by
  let e : {v : Fin n → Fin n // Function.Injective v} ≃ Perm (Fin n) :=
    { toFun := fun v => Equiv.ofBijective v.val (Finite.injective_iff_bijective.mp v.property)
      invFun := fun σ => ⟨σ,σ.injective⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Equiv.ext (fun _ => rfl) }
  rw [← sum_filter, sum_subtype _ (fun x => by simp : ∀ x : Fin n → Fin n, x ∈ univ.filter Function.Injective ↔ Function.Injective x),
    ← Matrix.permanent_transpose A,Matrix.permanent]
  apply Fintype.sum_equiv e
  intro v; rfl

lemma prep_entries {n : ℕ} :
    (preparation n).map (fun i => Op.two (R:=R) i 1 0 1 1) = prep n n := by
  simp [preparation,prep,fan,List.map_flatMap,Function.comp_def]

theorem program_exact {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    run (program A) (delta (home n n)) (home n n) = A.permanent := by
  by_cases hn : n=0
  · subst n; simp [program,preparation,pairs,run,Op.pull,home,delta,Matrix.permanent_isEmpty]
  have pos : 0<n := by omega
  let read : ℕ → R := fun s => if h : s/n < n ∧ s%n < n then A ⟨_,h.1⟩ ⟨_,h.2⟩ else 0
  have hd (v : Fin n → Fin n) : (∏ j ∈ chosen v,read j)=∏ i,A i (v i) := by
    unfold chosen
    rw [prod_image]
    · apply prod_congr rfl; intro i _
      change read (packed i (v i)) = _
      simp [read,packed_div,packed_mod,i.isLt,(v i).isLt]
    · intro i _ j _ eq
      exact Fin.ext (by simpa only [packed_div] using congrArg (· / n) (show packed i (v i)=packed j (v j) from eq))
  have one (v : Fin n → Fin n) :
      run ((prep (R:=R) n n).reverse.map Op.adj) (delta (home n n)) (chosen v) = 1 := by
    rw [reverse_entry, ← union_empty (home n n),prepare_all pos _ _ _ (by simp)]
    simp [delta,chosen_injective.eq_iff]
  have rev : (preparation n).reverse.map (fun i => Op.two (R:=R) i 1 1 0 1) =
      (prep n n).reverse.map Op.adj := by
    rw [←prep_entries,←List.map_reverse,List.map_map]; rfl
  change run (((preparation n).map (fun i => Op.two i 1 0 1 1) ++ [.diag read] ++ (pairs n).flatMap (fun xy => exclude xy.1 xy.2)) ++ (preparation n).reverse.map (fun i => .two i 1 1 0 1)) (delta (home n n)) (home n n) = _
  rw [prep_entries,rev,List.append_assoc,List.append_assoc,run_append,←union_empty (home n n),
    prepare_all pos _ _ _ (by simp)]
  simp only [union_empty,List.singleton_append,run,Op.pull,run_append]
  rw [←injective_sum A]
  apply sum_congr rfl; intro v _
  rw [run_exclusions,hd,good_chosen,one]
  · split <;> simp
  · intro xy hm
    obtain ⟨j,i,k,hik,hx,hy⟩ := pairs_spec.mp (by simpa using hm)
    rw [hx,hy]; unfold packed
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hik pos) _
end
end Av321Compiler
