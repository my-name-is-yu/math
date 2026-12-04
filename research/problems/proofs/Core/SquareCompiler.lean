import Core.Av321Reduction
import Core.Av321Entries
import Core.SquarePadding
import Core.EasyGridWords
namespace SquareCompiler
open Equiv Finset AvoidanceClasses MonotoneSquare
noncomputable section
open Classical
variable {R : Type*} [CommRing R] {n m : ℕ}

def axis : EasyGrid.Axis (Fin 2) := ⟨Fin.val,fun _ => false⟩
theorem coherent : EasyGrid.Coherent axis := fun _ _ _ => rfl
def stable (g : Fin m → Fin 2) := EasyGrid.axisRank axis g
def cut (g : Fin m → Fin 2) := (univ.filter fun i => g i=0).card
theorem cut_le (g : Fin m → Fin 2) : cut g ≤ m := by
  simpa [cut] using card_le_card (filter_subset (fun i => g i=0) (univ : Finset (Fin m)))

theorem below (g : Fin m → Fin 2) (i : Fin m) : (stable g i).val < cut g ↔ g i=0 := by
  unfold stable cut
  rw [EasyGrid.coordinate_counts axis coherent]
  change (univ.filter (fun j => (g j).val < (g i).val)).card +
    (univ.filter (fun j => (g j).val = (g i).val ∧ j < i)).card < _ ↔ _
  by_cases h : g i=0
  · rw [h]; simp only [Fin.val_zero,Nat.not_lt_zero,filter_false,card_empty,zero_add,iff_true]
    apply card_lt_card
    apply (ssubset_iff_of_subset ?_).mpr
    · exact ⟨i,by simp [h],by simp⟩
    · intro j hj; exact mem_filter.mpr ⟨mem_univ _,Fin.ext ((mem_filter.mp hj).2.1)⟩
  · have val : (g i).val=1 := by have lim := (g i).isLt; have z : (g i).val≠0 := fun e => h (Fin.ext e); omega
    have same : (univ.filter (fun j => (g j).val < (g i).val)) = univ.filter (fun j => g j=0) := by
      ext j; simp only [mem_filter,mem_univ,true_and,val,Nat.lt_one_iff,Fin.ext_iff,Fin.val_zero]
    rw [same]; omega

theorem within (g : Fin m → Fin 2) {i j : Fin m} (h : g i=g j) :
    stable g i<stable g j ↔ i<j := by
  unfold stable; rw [EasyGrid.rank_lt axis coherent]
  simp [EasyGrid.key,axis,h]

def bucket (k : ℕ) : Fin 2 := ⟨k%2, Nat.mod_lt _ (by decide)⟩
def rg (A : Matrix (Fin n) (Fin n) R) (i : Fin (Av321Compiler.boardSize A)) :=
  bucket (Av321Compiler.rk A i / (n*n+1))
def cg (A : Matrix (Fin n) (Fin n) R) (i : Fin (Av321Compiler.boardSize A)) :=
  bucket (Av321Compiler.ck A i / (n*n+1))

private theorem equal_colors (a b : Fin 2) : (a=0 ↔ b=0) ↔ a=b := by
  fin_cases a <;> fin_cases b <;> decide

theorem stable_fits (g h : Fin m → Fin 2) (p : PermN m) :
    Fits (fun i => ((reindex (stable g) (stable h) p) i).val) (cut g) (cut h) ↔
    ∀ i j, i<j → g i=g j → h (p i)=h (p j) → p i<p j := by
  rw [cells_iff]
  have atRow (i : Fin m) : (reindex (stable g) (stable h) p) (stable g i) = stable h (p i) := by
    change stable h (p ((stable g).symm ((stable g) i))) = _
    simp
  constructor
  · intro H i j ij row col
    have k := H (stable g i) (stable g j) ((within _ row).mpr ij)
    simp only [atRow,below,equal_colors] at k
    exact (within _ col).mp (lt_of_le_of_ne (k row col) ((stable h).injective.ne (p.injective.ne ij.ne)))
  · intro H x y; obtain ⟨i,rfl⟩ := (stable g).surjective x; obtain ⟨j,rfl⟩ := (stable g).surjective y
    simp only [atRow,below,equal_colors]
    intro ij row col
    exact le_of_lt ((within _ col).mpr (H i j ((within _ row).mp ij) row col))

open Av321Compiler in
theorem compiled_fits (A : Matrix (Fin n) (Fin n) R) (p : PermN (boardSize A))
    (supp : ∀ i, Av321Compiler.board A i (p i) ≠ 0) :
    Fits (fun i => ((reindex (stable (rg A)) (stable (cg A)) p) i).val)
       (cut (rg A)) (cut (cg A)) ↔ p ∈ av _ := by
  rw [stable_fits,supported_iff_sorted A p supp]
  let rt := fun i => rk A i/(n*n+1)
  let ct := fun i => ck A (p i)/(n*n+1)
  have shape (i) (h : i∈locals A p) : rt i=ct i+1 :=
    (local_shape (supp i) h).1
  have wire (i) (h : i∉locals A p) : rk A i=ck A (p i) := by
    by_contra bad; exact h bad
  have ri {i j} (lt : i<j) : rt i≤rt j := Nat.div_le_div_right ((rk_mono A).monotone lt.le)
  have ci {i j} (lt : p j<p i) : ct j≤ct i := Nat.div_le_div_right ((ck_mono A).monotone lt.le)
  have rc {i j} (e : rg A i=rg A j) : rt i%2=rt j%2 := congrArg Fin.val e
  have cc {i j} (e : cg A (p i)=cg A (p j)) : ct i%2=ct j%2 := congrArg Fin.val e
  constructor
  · intro H i hi j hj lt
    by_contra! v
    have inv : p j<p i := lt_of_le_of_ne v (p.injective.ne lt.ne')
    have a := ri lt; have b := ci inv; have x := shape i hi; have y := shape j hj
    have er : rg A i=rg A j := Fin.ext (congrArg (·%2) (show rt i=rt j by omega))
    have ec : cg A (p i)=cg A (p j) := Fin.ext (congrArg (·%2) (show ct i=ct j by omega))
    exact inv.not_gt (H i j lt er ec)
  · intro H i j ij er ec
    have x := rc er; have y := cc ec
    by_cases hi : i∈locals A p <;> by_cases hj : j∈locals A p
    · exact H hi hj ij
    · have a := shape i hi; have eq : rt j=ct j := congrArg (·/(n*n+1)) (wire j hj)
      omega
    · have a := shape j hj; have eq : rt i=ct i := congrArg (·/(n*n+1)) (wire i hi)
      omega
    · apply (ck_mono A).lt_iff_lt.mp; rw [←wire i hi,←wire j hj]; exact rk_mono A ij

end
end SquareCompiler

namespace SquareCompiler
open Equiv Finset AvoidanceClasses MonotoneSquare
noncomputable section
open Classical
variable {R : Type*} [CommRing R] {m n : ℕ}

def moved (A : Matrix (Fin n) (Fin n) R)
    (B : Matrix (Fin (Av321Compiler.boardSize A)) (Fin (Av321Compiler.boardSize A)) R) :=
  B.submatrix (stable (rg A)).symm (stable (cg A)).symm

def compiled (A : Matrix (Fin n) (Fin n) R) :=
  board (cut_le (rg A)) (cut_le (cg A)) (moved A (Av321Compiler.board A))

def compiledSigned (A : Matrix (Fin n) (Fin n) R) :=
  board (cut_le (rg A)) (cut_le (cg A)) (moved A (twist (Av321Compiler.board A)))

def phase (A : Matrix (Fin n) (Fin n) R) : ℤˣ :=
  padSign (cut_le (rg A)) (cut_le (cg A)) * (stable (rg A)).sign * (stable (cg A)).sign

private theorem supported_same (A : Matrix (Fin n) (Fin n) R)
    (q : PermN (Av321Compiler.boardSize A)) (h : ∀ i, moved A (Av321Compiler.board A) i (q i)≠0) :
    q ∈ fixed _ (cut (rg A)) (cut (cg A)) ↔
      q ∈ (Av321Compiler.av _).map (reindex (stable (rg A)) (stable (cg A))) := by
  let r := stable (rg A); let c := stable (cg A)
  let p := c⁻¹ * q * r
  have eq : reindex r c p=q := by change c*(c⁻¹*q*r)*r⁻¹=q; group
  have supp (i) : Av321Compiler.board A i (p i)≠0 := by
    have hh := h (r i)
    change Av321Compiler.board A (r.symm (r i)) (c.symm (q (r i)))≠0 at hh
    simpa [p,Perm.mul_apply] using hh
  change q∈fixed _ _ _ ↔ q∈(Av321Compiler.av _).map (reindex r c)
  rw [←eq]
  simp only [fixed,mem_filter,mem_univ,true_and,mem_map]
  exact (compiled_fits A p supp).trans ⟨fun hp => ⟨p,hp,rfl⟩,
      fun ⟨z,hz,e⟩ => (reindex r c).injective e ▸ hz⟩

private theorem sum_support {ι : Type*} [Fintype ι] (X Y : Finset ι) (f : ι → R)
    (h : ∀ i, f i≠0 → (i∈X ↔ i∈Y)) : ∑ i∈X, f i = ∑ i∈Y, f i := by
  calc
    _ = ∑ i : ι, if i∈X then f i else 0 := by rw [←sum_filter]; simp
    _ = ∑ i : ι, if i∈Y then f i else 0 := by
      apply sum_congr rfl; intro i _; by_cases e : f i=0
      · simp [e]
      · simp only [h i e]
    _ = _ := by rw [←sum_filter]; simp

/-- Fixed-cut instance. The ordering is a stable binary sort of each axis. -/
theorem fixed_reduction (A : Matrix (Fin n) (Fin n) R) :
    perC (fixed _ (cut (rg A)) (cut (cg A))) (moved A (Av321Compiler.board A)) = A.permanent ∧
    detC (fixed _ (cut (rg A)) (cut (cg A))) (moved A (twist (Av321Compiler.board A))) =
      (((stable (rg A)).sign : ℤ) : R) * (((stable (cg A)).sign : ℤ) : R) * A.permanent := by
  let r := stable (rg A); let c := stable (cg A)
  let C := Av321Compiler.av (Av321Compiler.boardSize A)
  let D := fixed (Av321Compiler.boardSize A) (cut (rg A)) (cut (cg A))
  have eqP : perC D (moved A (Av321Compiler.board A)) =
        perC (C.map (reindex r c)) (moved A (Av321Compiler.board A)) := by
    apply sum_support; intro q nz; apply supported_same; intro i h
    exact nz (prod_eq_zero (mem_univ i) h)
  have eqD : detC D (moved A (twist (Av321Compiler.board A))) =
        detC (C.map (reindex r c)) (moved A (twist (Av321Compiler.board A))) := by
    apply sum_support; intro q nz; apply supported_same; intro i h
    let B := moved A (twist (Av321Compiler.board A))
    have z : B i (q i)=0 := by
      change Av321Compiler.board A (r.symm i) (c.symm (q i))=0 at h
      change (-1:R)^_ * Av321Compiler.board A (r.symm i) (c.symm (q i))=0
      rw [h,mul_zero]
    exact nz (by change (((q.sign : ℤ) : R) * ∏ j,B j (q j))=0
                 rw [prod_eq_zero (f:=fun j => B j (q j)) (mem_univ i) z,mul_zero])
  obtain ⟨p,d⟩ := Av321Compiler.reduction A
  constructor
  · exact eqP.trans ((reorder_per C _ r c).trans p.symm)
  · exact eqD.trans ((reorder_det C _ r c).trans (by rw [←d]))

/-- A single explicit unsigned and signed board for every sandwich class,
over every commutative ring. The signed answer carries a known unit. -/
theorem sandwich_reduction (A : Matrix (Fin n) (Fin n) R)
    (C : Finset (PermN (Av321Compiler.boardSize A+8)))
    (lo : family _ ⊆ C) (hi : C ⊆ twoBasis _) :
    perC C (compiled A) = A.permanent ∧
      detC C (compiledSigned A) = ((phase A : ℤ) : R) * A.permanent := by
  obtain ⟨p,d⟩ := fixed_reduction A
  constructor
  · exact (per_sandwich _ _ C lo hi _).trans p
  · unfold compiledSigned; rw [det_sandwich _ _ C lo hi,d]
    simp [phase,mul_assoc]

end
end SquareCompiler

namespace SquareCompiler
open Equiv Finset AvoidanceClasses MonotoneSquare
noncomputable section
open Classical
variable {R : Type*} [CommRing R] {m n : ℕ}

def normalize (s : R) (i₀ : Fin m) (B : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m) (Fin m) R := fun i j => (if i=i₀ then s else 1)*B i j

theorem normalized_det (s : R) (i₀ : Fin m) (B : Matrix (Fin m) (Fin m) R)
    (C : Finset (PermN m)) : detC C (normalize s i₀ B) = s * detC C B := by
  unfold detC; rw [mul_sum]; apply sum_congr rfl; intro p _
  simp only [PosetDet.term,normalize,prod_mul_distrib]
  simp [mul_left_comm]

def signedBoard (A : Matrix (Fin n) (Fin n) R) :=
  normalize ((phase A : ℤ) : R) ⟨0,by omega⟩ (compiledSigned A)

theorem exact_reduction (A : Matrix (Fin n) (Fin n) R)
    (C : Finset (PermN (Av321Compiler.boardSize A+8)))
    (lo : family _ ⊆ C) (hi : C ⊆ twoBasis _) :
    perC C (compiled A) = A.permanent ∧ detC C (signedBoard A) = A.permanent := by
  obtain ⟨x,y⟩ := sandwich_reduction A C lo hi
  refine ⟨x,?_⟩; unfold signedBoard
  rw [normalized_det,y,←mul_assoc]
  rcases Int.units_eq_one_or (phase A) with h|h <;> simp [h]

theorem square_subset (n : ℕ) : family n ⊆ twoBasis n :=
  fun _ h => mem_filter.mpr ⟨mem_univ _,avoids_two ((mem_filter.mp h).2)⟩

/-- The two concrete *ungridded* targets on the very same pair of boards. -/
theorem both_targets (A : Matrix (Fin n) (Fin n) R) :
    (perC (family _) (compiled A) = A.permanent ∧ detC (family _) (signedBoard A) = A.permanent) ∧
    (perC (twoBasis _) (compiled A) = A.permanent ∧ detC (twoBasis _) (signedBoard A) = A.permanent) :=
    ⟨exact_reduction A _ (fun _ h => h) (square_subset _),
     exact_reduction A _ (square_subset _) (fun _ h => h)⟩

end
end SquareCompiler

namespace SquareCompiler
open Finset Equiv MonotoneSquare AvoidanceClasses
noncomputable section
open Classical
variable {R : Type*} [CommRing R] {n : ℕ}

private theorem pad_mem {n r c : ℕ} (hr : r≤n) (hc : c≤n) (B : Matrix (Fin n) (Fin n) R)
    (z : ∀ i j, B i j∈({0,1,-1} : Set R)) (i j) :
    board hr hc B i j∈({0,1,-1} : Set R) := by
  change block B ((place hr).symm i) ((place hc).symm j) ∈ _
  cases (place hr).symm i <;> cases (place hc).symm j <;> simp only [block]
  · apply z
  · simp
  · simp
  · split <;> simp

theorem ternary_boards (A : Matrix (Fin n) (Fin n) R) (bits : ∀ i j,A i j=0 ∨ A i j=1) (i j) :
    compiled A i j∈({0,1,-1} : Set R) ∧ signedBoard A i j∈({0,1,-1} : Set R) := by
  have u (a b) := (Av321Compiler.ternary_targets A bits a b).1
  have s (a b) := (Av321Compiler.ternary_targets A bits a b).2
  have k : compiledSigned A i j∈({0,1,-1} : Set R) :=
    pad_mem _ _ _ (fun a b => s _ _) i j
  refine ⟨pad_mem _ _ _ (fun a b => u _ _) i j,?_⟩
  unfold signedBoard normalize
  split
  · rcases Int.units_eq_one_or (phase A) with h|h
    · simpa [h] using k
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at k
      rcases k with k|k|k <;> simp [h,k]
  · simpa using k

/-- Agreement with the project's pattern occurrence counts. -/
def pairPattern : PermN 6 := swap 0 1 * swap 2 3 * swap 4 5
theorem twoBasis_occ (p : PermN n) : p ∈ twoBasis n ↔
    PatternLayers.occ (@Fin.revPerm 4) p=0 ∧ PatternLayers.occ pairPattern p=0 := by
  have a : pat4 = fun i => (Fin.revPerm i).val := by funext i; fin_cases i <;> rfl
  have b : pat6 = fun i => (pairPattern i).val := by funext i; fin_cases i <;> rfl
  simp only [twoBasis,mem_filter,mem_univ,true_and,a,b,ClassCellAudit.perm_occurs_iff]
  omega
end
end SquareCompiler
