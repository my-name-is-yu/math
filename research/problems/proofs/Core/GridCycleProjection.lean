import Core.GridCycleAssembly
import Mathlib.Algebra.MvPolynomial.Eval

namespace CyclicGrid
open Equiv Finset AvoidanceClasses GridCycleWalls Layout
noncomputable section
open Classical
universe u

abbrev Poly (n : ℕ) := MvPolynomial (Fin n × Fin n) ℤ
def inputVars (n : ℕ) : Matrix (Fin n) (Fin n) (Poly n) := fun i j => MvPolynomial.X (i,j)
def literals (n : ℕ) := Set.range (Entry.eval (inputVars n))

theorem zero_lit (n : ℕ) : (0:Poly n)∈literals n := ⟨.zero,rfl⟩
theorem unit_lit (n : ℕ) (s : Bool) : (if s then -1 else 1 : Poly n)∈literals n := ⟨.unit s,rfl⟩
theorem var_lit {n : ℕ} (i j : Fin n) : inputVars n i j∈literals n := ⟨.var false i j,rfl⟩
theorem neg_lit {n : ℕ} {x : Poly n} (hx : x∈literals n) : -x∈literals n := by
  obtain ⟨e,rfl⟩ := hx; cases e with
  | zero => simpa [Entry.eval] using zero_lit n
  | unit s => exact ⟨.unit (!s),by cases s <;> simp [Entry.eval]⟩
  | var s i j => exact ⟨.var (!s) i j,by cases s <;> simp [Entry.eval]⟩

theorem base_lit (n : ℕ) (i j) : Av321Compiler.board (inputVars n) i j∈literals n :=
  Av321Compiler.board_mem _ _ (zero_lit n) (unit_lit n false) (unit_lit n true) var_lit i j

theorem twist_lit {n s : ℕ} (B : Matrix (Fin s) (Fin s) (Poly n)) (lit : ∀ i j,B i j∈literals n) (i j) :
    twist B i j∈literals n := by
  change (-1:Poly n)^_ * B i j∈_
  have hu := neg_one_pow_eq_or (R:=Poly n) (j.val-i.val)
  rcases hu with v|v <;> simp only [v,one_mul,neg_one_mul] <;> first | exact lit i j | exact neg_lit (lit i j)

theorem normalize_lit {n d : ℕ} (B : Matrix (Fin d) (Fin d) (Poly n)) (i₀ : Fin d) (u : ℤˣ)
    (lit : ∀ i j,B i j∈literals n) (i j) :
    SquareCompiler.normalize ((u:ℤ):Poly n) i₀ B i j∈literals n := by
  unfold SquareCompiler.normalize
  split
  · rcases Int.units_eq_one_or u with eq|eq <;> simp [eq,lit,neg_lit]
  · simpa using lit i j

theorem project {n d : ℕ} (C : Finset (PermN d)) (B D : Matrix (Fin d) (Fin d) (Poly n))
    (lit : ∀ i j,B i j∈literals n) (lit' : ∀ i j,D i j∈literals n)
    (ep : perC C B=(inputVars n).permanent) (ed : detC C D=(inputVars n).permanent) :
    ∃ P Q : Matrix (Fin d) (Fin d) (Entry n),∀ (R : Type u) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
      perC C (P.map (Entry.eval A))=A.permanent ∧ detC C (Q.map (Entry.eval A))=A.permanent := by
  choose P hp using lit
  choose Q hq using lit'
  refine ⟨P,Q,?_⟩;intro R _ A
  let φ : Poly n →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun ij => A ij.1 ij.2)
  have var (i j) : φ (inputVars n i j)=A i j := by simp [inputVars,φ]
  have entry (v : Entry n) : φ (v.eval (inputVars n))=v.eval A := by
    cases v with
    | zero => simp [Entry.eval]
    | unit s => cases s <;> simp [Entry.eval]
    | var s i j => cases s <;> simp [Entry.eval,var]
  have x (i j) : φ (B i j)=Entry.eval A (P i j) := by rw [←hp];apply entry
  have y (i j) : φ (D i j)=Entry.eval A (Q i j) := by rw [←hq];apply entry
  constructor
  · simpa [perC,weight,Matrix.permanent,Matrix.map,Matrix.of_apply,map_sum,map_prod,var,x] using congrArg φ ep
  · simpa [detC,PosetDet.term,Matrix.permanent,Matrix.map,Matrix.of_apply,map_sum,map_prod,var,y] using congrArg φ ed

theorem base_size {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    Av321Compiler.boardSize A ≤ 15*(n+1)^7 := by
  apply (Av321Compiler.boardSize_bound A).trans
  nlinarith only [Nat.zero_le n,Nat.zero_le (n^2),Nat.zero_le (n^3),Nat.zero_le (n^4),
    Nat.zero_le (n^5),Nat.zero_le (n^6),Nat.zero_le (n^7)]

theorem size_bound {a b n : ℕ} (O : Orders (Av321Compiler.boardSize (inputVars n)))
    (guards : O.guards≤2*Av321Compiler.boardSize (inputVars n)+2)
    (distinct : O.edges.Nodup) (short : O.h≤2*(a+b+1)) :
    O.d ≤ 5000*(a+b+1)*(n+1)^14 := by
  let s := Av321Compiler.boardSize (inputVars n)
  let U := (n+1)^7
  have hu : 1≤U := Nat.one_le_iff_ne_zero.mpr (by dsimp [U];positivity)
  have hU : s≤15*U := base_size _
  have hV : s+O.guards≤47*U := by change O.guards≤2*s+2 at guards;omega
  have len := distinct.length_le_card
  simp [Base] at len
  have hs : O.edges.length≤(47*U)*(47*U) := len.trans (Nat.mul_le_mul hV hV)
  rw [O.size]
  calc
    _ ≤ 47*U+(47*U)*(47*U)*(2*(a+b+1)) := Nat.add_le_add hV (Nat.mul_le_mul hs short)
    _ ≤ 5000*(a+b+1)*(U*U) := by
      have h1 : U≤U*U := by simpa using Nat.mul_le_mul_left U hu
      have h2 : U*U≤(a+b+1)*(U*U) := by simpa using Nat.mul_le_mul_right (U*U) (show 1≤a+b+1 by omega)
      nlinarith only [h1,h2,Nat.zero_le (a*(U*U)),Nat.zero_le (b*(U*U)),Nat.zero_le (U*U)]
    _ = _ := by unfold U;ring

end
end CyclicGrid
