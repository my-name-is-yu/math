import Core.SignedSquareSort
import Core.SignedSquareBoards
import Core.Av321Size

namespace SignedSquare
open Finset Equiv AvoidanceClasses
noncomputable section
open Classical
variable {R : Type*} [CommRing R] {n : ℕ}

def band (t : ℕ) := decide (t%2=1)
def residue (t : ℕ) : Fin 4 := ⟨t%4,by omega⟩

/-- Row sheet reached after zero, one, two or three pairs of boundaries. -/
def rSheet (m : Fin 16) (t : Fin 4) : Bool :=
  let a := signAt m false false ^^ signAt m true false
  let b := signAt m true true ^^ signAt m false true
  ![false,a,a ^^ b,b] t
def right (m : Fin 16) (t : ℕ) : Color := (band t,rSheet m (residue t))
def left (m : Fin 16) (t : ℕ) : Color :=
  (band t,rSheet m (residue t) ^^ signAt m (band t) (band t))

private theorem finite_step : ∀ (m : Fin 16) (i : Fin 4),
    (left m i.val).2 = ((right m (i.val+1)).2 ^^ signAt m (band (i.val+1)) (band i.val)) := by decide

private theorem step (m : Fin 16) (t : ℕ) :
    (left m t).2 = ((right m (t+1)).2 ^^ signAt m (band (t+1)) (band t)) := by
  have h := finite_step m (residue t)
  unfold left right band at *; simp only [residue,Fin.val_mk] at *
  have a : t%4%2=t%2 := by omega
  have b : (t%4+1)%2=(t+1)%2 := by omega
  have c : (t%4+1)%4=(t+1)%4 := by omega
  simpa only [a,b,c,Nat.mod_mod] using h

def rowTime (A : Matrix (Fin n) (Fin n) R) (i) := Av321Compiler.rk A i / (n*n+1)
def colTime (A : Matrix (Fin n) (Fin n) R) (j) := Av321Compiler.ck A j / (n*n+1)
def row (m : Fin 16) (A : Matrix (Fin n) (Fin n) R) (i) := right m (rowTime A i)
def col (m : Fin 16) (A : Matrix (Fin n) (Fin n) R) (j) := left m (colTime A j)

private theorem bucket_eq {s t : ℕ} : band s=band t ↔ SquareCompiler.bucket s=SquareCompiler.bucket t := by
  simp only [band,decide_eq_decide,SquareCompiler.bucket,Fin.ext_iff]; omega

open Av321Compiler in
theorem support_iff (m : Fin 16) (A : Matrix (Fin n) (Fin n) R) (p : PermN (boardSize A))
    (nz : ∀ i,Av321Compiler.board A i (p i)≠0) :
    fits m (reindex (rank (row m A)) (rank (col m A)) p) (splitAt (row m A)) (splitAt (col m A)) ↔ p∈av _ := by
  have localT (i) (h : i∈locals A p) : rowTime A i=colTime A (p i)+1 := (local_shape (nz i) h).1
  have wireT (i) (h : i∉locals A p) : rowTime A i=colTime A (p i) := by
    have eq : rk A i=ck A (p i) := by by_contra e; exact h e
    exact congrArg (·/(n*n+1)) eq
  have comp (i) : (col m A (p i)).2=((row m A i).2 ^^ signAt m (row m A i).1 (col m A (p i)).1) := by
    by_cases h : i∈locals A p
    · unfold row col; rw [localT i h]; exact step m _
    · unfold row col; rw [wireT i h]; rfl
  rw [sorted_iff _ _ _ _ comp]
  constructor
  · intro h; apply (supported_iff_sorted A p nz).mpr
    intro i hi j hj lt
    by_contra! v
    have ri : rowTime A i ≤ rowTime A j := Nat.div_le_div_right ((rk_mono A).monotone lt.le)
    have ci : colTime A (p j) ≤ colTime A (p i) := Nat.div_le_div_right ((ck_mono A).monotone v)
    have a := localT i hi; have b := localT j hj
    have rr : rowTime A i=rowTime A j := by omega
    have cc : colTime A (p i)=colTime A (p j) := by omega
    have er : row m A i=row m A j := congrArg (right m) rr
    have ec : col m A (p i)=col m A (p j) := congrArg (left m) cc
    have e := h i j lt.ne (congrArg Prod.fst er) (congrArg Prod.fst ec) (congrArg Prod.snd er)
    simp [lt,not_lt_of_ge v] at e
  · intro h i j ne a b _
    have rr : SquareCompiler.rg A i=SquareCompiler.rg A j := bucket_eq.mp a
    have cc : SquareCompiler.cg A (p i)=SquareCompiler.cg A (p j) := bucket_eq.mp b
    have ord := (SquareCompiler.stable_fits _ _ p).mp ((SquareCompiler.compiled_fits A p nz).mpr h)
    rcases lt_or_gt_of_ne ne with lt|gt
    · simp [lt,ord _ _ lt rr cc]
    · simp [gt.not_gt,(ord _ _ gt rr.symm cc.symm).not_gt]

def moved (m : Fin 16) (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin (Av321Compiler.boardSize A)) _ R) :=
  B.submatrix (rank (row m A)).symm (rank (col m A)).symm

private theorem supported_same (m : Fin 16) (A : Matrix (Fin n) (Fin n) R)
    (q : PermN (Av321Compiler.boardSize A)) (h : ∀ i, moved m A (Av321Compiler.board A) i (q i)≠0) :
    q ∈ fixed m (splitAt (row m A)) (splitAt (col m A)) ↔
      q ∈ (Av321Compiler.av _).map (reindex (rank (row m A)) (rank (col m A))) := by
  let r := rank (row m A); let c := rank (col m A)
  let p := c⁻¹ * q * r
  have eq : reindex r c p=q := by change c*(c⁻¹*q*r)*r⁻¹=q; group
  have supp (i) : Av321Compiler.board A i (p i)≠0 := by
    have hh := h (r i)
    change Av321Compiler.board A (r.symm (r i)) (c.symm (q (r i)))≠0 at hh
    simpa [p,Perm.mul_apply] using hh
  change q∈fixed _ _ _ ↔ q∈(Av321Compiler.av _).map (reindex r c)
  rw [←eq]
  simp only [fixed,mem_filter,mem_univ,true_and,mem_map]
  exact (support_iff m A p supp).trans ⟨fun hp => ⟨p,hp,rfl⟩,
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
theorem fixed_reduction (m : Fin 16) (A : Matrix (Fin n) (Fin n) R) :
    perC (fixed m (splitAt (row m A)) (splitAt (col m A))) (moved m A (Av321Compiler.board A)) = A.permanent ∧
    detC (fixed m (splitAt (row m A)) (splitAt (col m A))) (moved m A (twist (Av321Compiler.board A))) =
      (((rank (row m A)).sign : ℤ) : R) * (((rank (col m A)).sign : ℤ) : R) * A.permanent := by
  let r := rank (row m A); let c := rank (col m A)
  let C := Av321Compiler.av (Av321Compiler.boardSize A)
  let D := fixed (n:=Av321Compiler.boardSize A) m (splitAt (row m A)) (splitAt (col m A))
  have eqP : perC D (moved m A (Av321Compiler.board A)) =
        perC (C.map (reindex r c)) (moved m A (Av321Compiler.board A)) := by
    apply sum_support; intro q nz; apply supported_same m; intro i h
    exact nz (prod_eq_zero (mem_univ i) h)
  have eqD : detC D (moved m A (twist (Av321Compiler.board A))) =
        detC (C.map (reindex r c)) (moved m A (twist (Av321Compiler.board A))) := by
    apply sum_support; intro q nz; apply supported_same m; intro i h
    let B := moved m A (twist (Av321Compiler.board A))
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

def compiled (m : Fin 16) (A : Matrix (Fin n) (Fin n) R) :=
  board (split_le (row m A)) (split_le (col m A)) m (moved m A (Av321Compiler.board A))
def phase (m : Fin 16) (A : Matrix (Fin n) (Fin n) R) : ℤˣ :=
  padPhase (split_le (row m A)) (split_le (col m A)) m *
    (rank (row m A)).sign * (rank (col m A)).sign
def signedBoard (m : Fin 16) (A : Matrix (Fin n) (Fin n) R) :=
  SquareCompiler.normalize ((phase m A : ℤ) : R) ⟨0,by omega⟩
    (board (split_le (row m A)) (split_le (col m A)) m (moved m A (twist (Av321Compiler.board A))))

/-- A single exact value-preserving reduction for each of the sixteen ungridded squares. -/
theorem all_squares (m : Fin 16) (A : Matrix (Fin n) (Fin n) R) :
    perC (family m _) (compiled m A)=A.permanent ∧ detC (family m _) (signedBoard m A)=A.permanent := by
  obtain ⟨u,v⟩ := fixed_reduction m A
  constructor
  · rw [compiled,board_per,u]
  · rw [signedBoard,SquareCompiler.normalized_det,board_det,v]
    have sq : ((phase m A : ℤ) : R)*((phase m A : ℤ) : R)=1 := by
      rcases Int.units_eq_one_or (phase m A) with h|h <;> simp [h]
    change _ * (_ * (_ * _ * _)) = _
    calc
      _ = (((phase m A : ℤ) : R)*((phase m A : ℤ) : R))*A.permanent := by
        simp [phase]; ring
      _ = _ := by rw [sq,one_mul]

open MonotoneSquare (place)
private theorem pad_mem {n r c : ℕ} (hr : r≤n) (hc : c≤n) (m : Fin 16) (B : Matrix (Fin n) (Fin n) R)
    (z : ∀ i j, B i j∈({0,1,-1} : Set R)) (i j) :
    board hr hc m B i j∈({0,1,-1} : Set R) := by
  change block m B ((place hr).symm i) ((place hc).symm j) ∈ _
  cases (place hr).symm i <;> cases (place hc).symm j <;> simp only [block]
  · apply z
  · simp
  · simp
  · split <;> simp

theorem ternary_boards (m : Fin 16) (A : Matrix (Fin n) (Fin n) R) (bits : ∀ i j,A i j=0 ∨ A i j=1) (i j) :
    compiled m A i j∈({0,1,-1} : Set R) ∧ signedBoard m A i j∈({0,1,-1} : Set R) := by
  have u (a b) := (Av321Compiler.ternary_targets A bits a b).1
  have s (a b) := (Av321Compiler.ternary_targets A bits a b).2
  have k : board (split_le (row m A)) (split_le (col m A)) m (moved m A (twist (Av321Compiler.board A))) i j∈({0,1,-1} : Set R) :=
    pad_mem _ _ m _ (fun a b => s _ _) i j
  refine ⟨pad_mem _ _ m _ (fun a b => u _ _) i j,?_⟩
  unfold signedBoard SquareCompiler.normalize
  split
  · rcases Int.units_eq_one_or (phase m A) with h|h
    · simpa [h] using k
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at k
      rcases k with k|k|k <;> simp [h,k]
  · simpa using k

end
end SignedSquare
