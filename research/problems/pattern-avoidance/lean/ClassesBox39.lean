import Classes39
import Mathlib.Data.List.Permutation

namespace PermanentMod.Classes39.Box

/-- A direct subsequence search, independent of the patience-sorting checker.
The bound b is strict and all entries of the original word are below b. -/
def below (b : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | _+1, [] => false
  | k+1, x::xs => (x<b && below x k xs) || below b (k+1) xs

def inverseWord (q : List ℕ) := (List.range q.length).map (fun i => q.idxOf i)
def reflectWord (q : List ℕ) := q.map (fun x => q.length-1-x)
def orbit (q : List ℕ) := [q,inverseWord q].flatMap fun p =>
  [p,p.reverse].flatMap fun s => [s,reflectWord s]

def threeCells (q : List ℕ) : Bool :=
  let n := q.length
  below n 3 q && (List.range (n+1)).any fun a =>
    (List.range (n+1)).any fun b =>
      let cut := n-b
      let left := q.take a
      let right := q.filter (cut ≤ ·)
      let center := (q.drop a).filter (· < cut)
      left.all (· < cut) && !(below n 2 left) && !(below n 2 right) && !(below n 3 center)

def hasPlan (q : List ℕ) : Bool :=
  below q.length 4 q || below q.length 4 q.reverse ||
  (orbit q).any (fun p => threeCells p || p == [1,0,3,2] || p == [2,3,0,1] || p == [2,0,3,1])

private def tall (p : List ℕ) := below p.length 4 p || below p.length 4 p.reverse

private def front : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => ((front n).flatMap (List.permutations'Aux n)).filter (fun p => !tall p)

private theorem below_mono {l l' : List ℕ} (hh : l.Sublist l') {b b' k : ℕ}
    (h : below b k l = true) (le : b ≤ b') : below b' k l' = true := by
  induction hh generalizing k b b' with
  | slnil => cases k <;> simp_all [below]
  | cons a hsub ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [below,Bool.or_eq_true]
      exact Or.inr (ih h le)
  | cons₂ a hsub ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [below, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      rcases h with ⟨ha,hs⟩|hs
      · exact Or.inl ⟨by omega, ih hs (by rfl)⟩
      · exact Or.inr (ih hs le)

private theorem tall_mono {p q : List ℕ} (h : p.Sublist q) (hp : tall p = true) :
    tall q = true := by
  simp only [tall,Bool.or_eq_true] at hp ⊢
  exact hp.imp (fun v => below_mono h v h.length_le) (fun v => below_mono h.reverse v h.length_le)

private theorem insert_sublist (x : ℕ) (p q : List ℕ) (hq : q ∈ List.permutations'Aux x p) :
    p.Sublist q := by
  induction p generalizing q with
  | nil => simp
  | cons a l ih =>
    simp only [List.permutations'Aux,List.mem_cons,List.mem_map] at hq
    rcases hq with rfl|⟨u,hu,rfl⟩
    · exact List.Sublist.cons _ (.refl _)
    · exact (ih _ hu).cons_cons a

private theorem in_front {n : ℕ} {q : List ℕ}
    (hq : q ∈ (List.range n).reverse.permutations') (ht : tall q = false) : q ∈ front n := by
  induction n generalizing q with
  | zero => simpa [front,List.permutations'] using hq
  | succ n ih =>
    simp only [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.permutations',List.mem_flatMap] at hq
    obtain ⟨p,hp,hq⟩ := hq
    have ht' : tall p = false := by
      cases hh : tall p with
      | false => rfl
      | true => simp [tall_mono (insert_sublist _ _ _ hq) hh] at ht
    simp [front,ht,List.mem_flatMap]
    exact ⟨p,ih hp ht',hq⟩


private def tree : ℕ → ℕ → List ℕ → Bool
  | 0, _, q => hasPlan q
  | fuel+1, n, q => tall q || (hasPlan q && (List.permutations'Aux n q).all (tree fuel (n+1)))

private theorem tall_plan {q} (h : tall q = true) : hasPlan q = true := by
  unfold hasPlan; simp only [tall] at h; simp [h]

private theorem tree_head {n q fuel} (h : tree fuel n q = true) : hasPlan q = true := by
  cases fuel with
  | zero => exact h
  | succ f =>
    simp only [tree,Bool.or_eq_true,Bool.and_eq_true] at h
    exact h.elim tall_plan And.left

private theorem tree_step {n q fuel} (h : tree (fuel+1) n q = true)
    {p} (hp : p ∈ List.permutations'Aux n q) :
    tall p = true ∨ tree fuel (n+1) p = true := by
  simp only [tree,Bool.or_eq_true,Bool.and_eq_true] at h
  exact h.elim (fun hh => Or.inl (tall_mono (insert_sublist _ _ _ hp) hh))
    (fun hh => Or.inr (List.all_eq_true.mp hh.2 _ hp))

set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem checkSeed0 : tree 4 5 [2, 3, 4, 1, 0] = true := by decide
private theorem checkSeed1 : tree 4 5 [2, 3, 1, 4, 0] = true := by decide
private theorem checkSeed2 : tree 4 5 [2, 3, 1, 0, 4] = true := by decide
private theorem checkSeed3 : tree 4 5 [2, 4, 1, 3, 0] = true := by decide
private theorem checkSeed4 : tree 4 5 [2, 1, 4, 3, 0] = true := by decide
private theorem checkSeed5 : tree 4 5 [2, 1, 3, 4, 0] = true := by decide
private theorem checkSeed6 : tree 4 5 [2, 1, 3, 0, 4] = true := by decide
private theorem checkSeed7 : tree 4 5 [2, 4, 1, 0, 3] = true := by decide
private theorem checkSeed8 : tree 4 5 [2, 1, 4, 0, 3] = true := by decide
private theorem checkSeed9 : tree 4 5 [2, 1, 0, 4, 3] = true := by decide
private theorem checkSeed10 : tree 4 5 [2, 1, 0, 3, 4] = true := by decide
private theorem checkSeed11 : tree 4 5 [3, 4, 1, 2, 0] = true := by decide
private theorem checkSeed12 : tree 4 5 [3, 1, 4, 2, 0] = true := by decide
private theorem checkSeed13 : tree 4 5 [3, 1, 2, 4, 0] = true := by decide
private theorem checkSeed14 : tree 4 5 [3, 1, 2, 0, 4] = true := by decide
private theorem checkSeed15 : tree 4 5 [1, 3, 4, 2, 0] = true := by decide
private theorem checkSeed16 : tree 4 5 [1, 3, 2, 4, 0] = true := by decide
private theorem checkSeed17 : tree 4 5 [1, 3, 2, 0, 4] = true := by decide
private theorem checkSeed18 : tree 4 5 [4, 1, 2, 3, 0] = true := by decide
private theorem checkSeed19 : tree 4 5 [1, 4, 2, 3, 0] = true := by decide
private theorem checkSeed20 : tree 4 5 [1, 2, 4, 3, 0] = true := by decide
private theorem checkSeed21 : tree 4 5 [4, 1, 2, 0, 3] = true := by decide
private theorem checkSeed22 : tree 4 5 [1, 4, 2, 0, 3] = true := by decide
private theorem checkSeed23 : tree 4 5 [1, 2, 4, 0, 3] = true := by decide
private theorem checkSeed24 : tree 4 5 [1, 2, 0, 4, 3] = true := by decide
private theorem checkSeed25 : tree 4 5 [3, 4, 1, 0, 2] = true := by decide
private theorem checkSeed26 : tree 4 5 [3, 1, 4, 0, 2] = true := by decide
private theorem checkSeed27 : tree 4 5 [3, 1, 0, 4, 2] = true := by decide
private theorem checkSeed28 : tree 4 5 [3, 1, 0, 2, 4] = true := by decide
private theorem checkSeed29 : tree 4 5 [4, 1, 3, 0, 2] = true := by decide
private theorem checkSeed30 : tree 4 5 [1, 4, 3, 0, 2] = true := by decide
private theorem checkSeed31 : tree 4 5 [1, 3, 4, 0, 2] = true := by decide
private theorem checkSeed32 : tree 4 5 [1, 3, 0, 4, 2] = true := by decide
private theorem checkSeed33 : tree 4 5 [1, 3, 0, 2, 4] = true := by decide
private theorem checkSeed34 : tree 4 5 [4, 1, 0, 3, 2] = true := by decide
private theorem checkSeed35 : tree 4 5 [1, 4, 0, 3, 2] = true := by decide
private theorem checkSeed36 : tree 4 5 [1, 0, 4, 3, 2] = true := by decide
private theorem checkSeed37 : tree 4 5 [1, 0, 3, 4, 2] = true := by decide
private theorem checkSeed38 : tree 4 5 [1, 0, 3, 2, 4] = true := by decide
private theorem checkSeed39 : tree 4 5 [4, 1, 0, 2, 3] = true := by decide
private theorem checkSeed40 : tree 4 5 [1, 4, 0, 2, 3] = true := by decide
private theorem checkSeed41 : tree 4 5 [1, 0, 4, 2, 3] = true := by decide
private theorem checkSeed42 : tree 4 5 [1, 0, 2, 4, 3] = true := by decide
private theorem checkSeed43 : tree 4 5 [3, 4, 2, 0, 1] = true := by decide
private theorem checkSeed44 : tree 4 5 [3, 2, 4, 0, 1] = true := by decide
private theorem checkSeed45 : tree 4 5 [3, 2, 0, 4, 1] = true := by decide
private theorem checkSeed46 : tree 4 5 [3, 2, 0, 1, 4] = true := by decide
private theorem checkSeed47 : tree 4 5 [4, 2, 3, 0, 1] = true := by decide
private theorem checkSeed48 : tree 4 5 [2, 4, 3, 0, 1] = true := by decide
private theorem checkSeed49 : tree 4 5 [2, 3, 4, 0, 1] = true := by decide
private theorem checkSeed50 : tree 4 5 [2, 3, 0, 4, 1] = true := by decide
private theorem checkSeed51 : tree 4 5 [2, 3, 0, 1, 4] = true := by decide
private theorem checkSeed52 : tree 4 5 [4, 2, 0, 3, 1] = true := by decide
private theorem checkSeed53 : tree 4 5 [2, 4, 0, 3, 1] = true := by decide
private theorem checkSeed54 : tree 4 5 [2, 0, 4, 3, 1] = true := by decide
private theorem checkSeed55 : tree 4 5 [2, 0, 3, 4, 1] = true := by decide
private theorem checkSeed56 : tree 4 5 [2, 0, 3, 1, 4] = true := by decide
private theorem checkSeed57 : tree 4 5 [4, 2, 0, 1, 3] = true := by decide
private theorem checkSeed58 : tree 4 5 [2, 4, 0, 1, 3] = true := by decide
private theorem checkSeed59 : tree 4 5 [2, 0, 4, 1, 3] = true := by decide
private theorem checkSeed60 : tree 4 5 [2, 0, 1, 4, 3] = true := by decide
private theorem checkSeed61 : tree 4 5 [3, 4, 0, 2, 1] = true := by decide
private theorem checkSeed62 : tree 4 5 [3, 0, 4, 2, 1] = true := by decide
private theorem checkSeed63 : tree 4 5 [3, 0, 2, 4, 1] = true := by decide
private theorem checkSeed64 : tree 4 5 [3, 0, 2, 1, 4] = true := by decide
private theorem checkSeed65 : tree 4 5 [0, 3, 4, 2, 1] = true := by decide
private theorem checkSeed66 : tree 4 5 [0, 3, 2, 4, 1] = true := by decide
private theorem checkSeed67 : tree 4 5 [0, 3, 2, 1, 4] = true := by decide
private theorem checkSeed68 : tree 4 5 [4, 0, 2, 3, 1] = true := by decide
private theorem checkSeed69 : tree 4 5 [0, 4, 2, 3, 1] = true := by decide
private theorem checkSeed70 : tree 4 5 [0, 2, 4, 3, 1] = true := by decide
private theorem checkSeed71 : tree 4 5 [4, 0, 2, 1, 3] = true := by decide
private theorem checkSeed72 : tree 4 5 [0, 4, 2, 1, 3] = true := by decide
private theorem checkSeed73 : tree 4 5 [0, 2, 4, 1, 3] = true := by decide
private theorem checkSeed74 : tree 4 5 [0, 2, 1, 4, 3] = true := by decide
private theorem checkSeed75 : tree 4 5 [4, 3, 0, 1, 2] = true := by decide
private theorem checkSeed76 : tree 4 5 [3, 4, 0, 1, 2] = true := by decide
private theorem checkSeed77 : tree 4 5 [3, 0, 4, 1, 2] = true := by decide
private theorem checkSeed78 : tree 4 5 [3, 0, 1, 4, 2] = true := by decide
private theorem checkSeed79 : tree 4 5 [4, 0, 3, 1, 2] = true := by decide
private theorem checkSeed80 : tree 4 5 [0, 4, 3, 1, 2] = true := by decide
private theorem checkSeed81 : tree 4 5 [0, 3, 4, 1, 2] = true := by decide
private theorem checkSeed82 : tree 4 5 [0, 3, 1, 4, 2] = true := by decide
private theorem checkSeed83 : tree 4 5 [4, 0, 1, 3, 2] = true := by decide
private theorem checkSeed84 : tree 4 5 [0, 4, 1, 3, 2] = true := by decide
private theorem checkSeed85 : tree 4 5 [0, 1, 4, 3, 2] = true := by decide

private def seeds : List (List ℕ) := [[2, 3, 4, 1, 0], [2, 3, 1, 4, 0], [2, 3, 1, 0, 4], [2, 4, 1, 3, 0], [2, 1, 4, 3, 0], [2, 1, 3, 4, 0], [2, 1, 3, 0, 4], [2, 4, 1, 0, 3], [2, 1, 4, 0, 3], [2, 1, 0, 4, 3], [2, 1, 0, 3, 4], [3, 4, 1, 2, 0], [3, 1, 4, 2, 0], [3, 1, 2, 4, 0], [3, 1, 2, 0, 4], [1, 3, 4, 2, 0], [1, 3, 2, 4, 0], [1, 3, 2, 0, 4], [4, 1, 2, 3, 0], [1, 4, 2, 3, 0], [1, 2, 4, 3, 0], [4, 1, 2, 0, 3], [1, 4, 2, 0, 3], [1, 2, 4, 0, 3], [1, 2, 0, 4, 3], [3, 4, 1, 0, 2], [3, 1, 4, 0, 2], [3, 1, 0, 4, 2], [3, 1, 0, 2, 4], [4, 1, 3, 0, 2], [1, 4, 3, 0, 2], [1, 3, 4, 0, 2], [1, 3, 0, 4, 2], [1, 3, 0, 2, 4], [4, 1, 0, 3, 2], [1, 4, 0, 3, 2], [1, 0, 4, 3, 2], [1, 0, 3, 4, 2], [1, 0, 3, 2, 4], [4, 1, 0, 2, 3], [1, 4, 0, 2, 3], [1, 0, 4, 2, 3], [1, 0, 2, 4, 3], [3, 4, 2, 0, 1], [3, 2, 4, 0, 1], [3, 2, 0, 4, 1], [3, 2, 0, 1, 4], [4, 2, 3, 0, 1], [2, 4, 3, 0, 1], [2, 3, 4, 0, 1], [2, 3, 0, 4, 1], [2, 3, 0, 1, 4], [4, 2, 0, 3, 1], [2, 4, 0, 3, 1], [2, 0, 4, 3, 1], [2, 0, 3, 4, 1], [2, 0, 3, 1, 4], [4, 2, 0, 1, 3], [2, 4, 0, 1, 3], [2, 0, 4, 1, 3], [2, 0, 1, 4, 3], [3, 4, 0, 2, 1], [3, 0, 4, 2, 1], [3, 0, 2, 4, 1], [3, 0, 2, 1, 4], [0, 3, 4, 2, 1], [0, 3, 2, 4, 1], [0, 3, 2, 1, 4], [4, 0, 2, 3, 1], [0, 4, 2, 3, 1], [0, 2, 4, 3, 1], [4, 0, 2, 1, 3], [0, 4, 2, 1, 3], [0, 2, 4, 1, 3], [0, 2, 1, 4, 3], [4, 3, 0, 1, 2], [3, 4, 0, 1, 2], [3, 0, 4, 1, 2], [3, 0, 1, 4, 2], [4, 0, 3, 1, 2], [0, 4, 3, 1, 2], [0, 3, 4, 1, 2], [0, 3, 1, 4, 2], [4, 0, 1, 3, 2], [0, 4, 1, 3, 2], [0, 1, 4, 3, 2]]
private theorem listSeeds : front 5 = seeds := by decide
private theorem checkSeeds : seeds.all (tree 4 5) = true := by
  simp only [seeds,List.all_cons,List.all_nil,Bool.true_and,checkSeed0, checkSeed1, checkSeed2, checkSeed3, checkSeed4, checkSeed5, checkSeed6, checkSeed7, checkSeed8, checkSeed9, checkSeed10, checkSeed11, checkSeed12, checkSeed13, checkSeed14, checkSeed15, checkSeed16, checkSeed17, checkSeed18, checkSeed19, checkSeed20, checkSeed21, checkSeed22, checkSeed23, checkSeed24, checkSeed25, checkSeed26, checkSeed27, checkSeed28, checkSeed29, checkSeed30, checkSeed31, checkSeed32, checkSeed33, checkSeed34, checkSeed35, checkSeed36, checkSeed37, checkSeed38, checkSeed39, checkSeed40, checkSeed41, checkSeed42, checkSeed43, checkSeed44, checkSeed45, checkSeed46, checkSeed47, checkSeed48, checkSeed49, checkSeed50, checkSeed51, checkSeed52, checkSeed53, checkSeed54, checkSeed55, checkSeed56, checkSeed57, checkSeed58, checkSeed59, checkSeed60, checkSeed61, checkSeed62, checkSeed63, checkSeed64, checkSeed65, checkSeed66, checkSeed67, checkSeed68, checkSeed69, checkSeed70, checkSeed71, checkSeed72, checkSeed73, checkSeed74, checkSeed75, checkSeed76, checkSeed77, checkSeed78, checkSeed79, checkSeed80, checkSeed81, checkSeed82, checkSeed83, checkSeed84, checkSeed85]

private theorem valid {n} (lo : 5 ≤ n) (hi : n ≤ 9) {q : List ℕ}
    (hq : q ∈ (List.range n).reverse.permutations') :
    tall q = true ∨ tree (9-n) n q = true := by
  induction n generalizing q with
  | zero => omega
  | succ n ih =>
    by_cases eq : n+1=5
    · rw [eq] at hq ⊢
      cases h : tall q with
      | true => exact Or.inl rfl
      | false =>
        have hh := in_front hq h
        rw [listSeeds] at hh
        exact Or.inr (List.all_eq_true.mp checkSeeds _ hh)
    · simp only [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
        List.permutations',List.mem_flatMap] at hq
      obtain ⟨p,hp,hq⟩ := hq
      rcases ih (by omega) (by omega) hp with ht|vt
      · exact Or.inl (tall_mono (insert_sublist _ _ _ hq) ht)
      · rw [show 9-n=(9-(n+1))+1 by omega] at vt
        exact tree_step vt hq

private theorem four : ((List.range 4).permutations'.all hasPlan) = true := by decide

theorem finite_cover {n : ℕ} {q : List ℕ} (hn : 4 ≤ n) (hn' : n ≤ 9)
    (hq : q.Perm (List.range n)) : hasPlan q = true := by
  by_cases h : n=4
  · subst n; exact List.all_eq_true.mp four _ (List.mem_permutations'.mpr hq)
  have perm := hq.trans (List.reverse_perm _).symm
  exact (valid (by omega : 5 ≤ n) hn' (List.mem_permutations'.mpr perm)).elim tall_plan tree_head

#print axioms finite_cover
end PermanentMod.Classes39.Box
