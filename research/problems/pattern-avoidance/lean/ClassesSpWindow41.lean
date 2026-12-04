import ClassesTall41
namespace PermanentMod.Frame41.Window
open Equiv Event40 Event40.Schedule
noncomputable section
open scoped Classical
variable {v m k : ℕ}

def spiralKey (r : Bool) (p : Pt) := twistKey (ax r p) (key r p) 128
def SpiralFits (τ : Perm (Fin k)) := ∃ u : Fin k→Pt, StrictMono (spiralKey true ∘ u) ∧
  ∀ i j,τ i<τ j ↔ spiralKey false (u i)<spiralKey false (u j)

private theorem small_axis (r : Bool) (p q : Pt) (h : ax r p<ax r q) :
    (spiralKey r p<spiralKey r q ↔ ax r p%4<2) ∧ spiralKey r p≠spiralKey r q := by
  have bound (p : Pt) : ax r p≤7 := by have := p.1.isLt; cases r <;> dsimp [ax,axis,dt,rowAxis,colAxis] <;> omega
  have zp := bound p; have zq := bound q; have bp := (token r p).isLt; have bq := (token r q).isLt
  unfold spiralKey twistKey key; split_ifs <;> omega

private theorem twisted (s : Schedule v m) (j a b) (ev : s.edge j=some (a,b)) (bf : Buffered s)
    (x) (ha : x a=true) (hb : x b=true) (r : Bool) (p q : Pt) :
    s.tw r x (.inl (point s j a b ev p))<s.tw r x (.inl (point s j a b ev q)) ↔
      spiralKey r p<spiralKey r q := by
  let z (p : Pt) : s.Carrier := .inl (point s j a b ev p)
  have timing (p : Pt) : axis r (s.cell (z p))=8*j+ax r p := by change axis r (s.time _) = _; rw [timestamp,shifted]
  have order (p q : Pt) : s.raw r x (z p)<s.raw r x (z q) ↔ key r p<key r q :=
    compare_key s j a b ev bf x ha hb r p q
  have step (p q : Pt) (h : ax r p<ax r q) : (s.tw r x (z p)<s.tw r x (z q) ↔ ax r p%4<2) ∧ s.tw r x (z p)≠s.tw r x (z q) := by
    have e := s.tw_earlier r x (z p) (z q) (by rw [timing,timing]; omega)
    rw [timing] at e; rwa [show (8*j+ax r p)%4=ax r p%4 by omega] at e
  change s.tw r x (z p)<s.tw r x (z q) ↔ _
  rcases lt_trichotomy (ax r p) (ax r q) with lt|eq|gt
  · exact (step p q lt).1.trans (small_axis r p q lt).1.symm
  · have e := (s.tw_same r x (z p) (z q) (by rw [timing,timing,eq])).1
    rw [timing,show (8*j+ax r p)%4=ax r p%4 by omega] at e; rw [e]; unfold spiralKey twistKey
    have axb : ax r p ≤7 := by have := p.1.isLt; cases r <;> dsimp [ax,axis,dt,rowAxis,colAxis] <;> omega
    have bp := (token r p).isLt; have bq := (token r q).isLt
    have zk (u : Pt) (b : ax r u≤7) : key r u<128 := by have := (token r u).isLt; unfold key; omega
    have zp := zk p axb; have zq := zk q (eq ▸ axb)
    have l := order p q; have g := order q p
    rw [←eq]; split_ifs <;> omega
  · have g := step q p gt; have h := small_axis r q p gt
    omega

theorem spiral_window {τ : Perm (Fin k)}
    {η : Perm (Fin 4)} (forbid : Classes39.Spiral.forbidden (fun i => (η i).val))
    (sub : Occ η τ) (fit : SpiralFits τ) (s : Schedule v m) (bf : Buffered s) :
    ∃ (A : Matrix (Fin s.nTw) (Fin s.nTw) ℤ) (sign : ℤˣ), SparseBinary A ∧
      perAvoid (Avoid τ) A=(s.count:ℤ) ∧ detAvoid (Avoid τ) A=(sign:ℤ)*s.count := by
  have accept (x) : Avoid τ (s.spiralPerm x) ↔ s.independent x := by
    constructor
    · intro miss j a b ev both
      obtain ⟨u,mu,ord⟩ := fit
      let z (i : Fin k) : s.Carrier := .inl (point s j a b ev (u i))
      have cmp (r i l) : s.placedTw r x (z i)<s.placedTw r x (z l) ↔ spiralKey r (u i)<spiralKey r (u l) :=
        (s.placed_lt ..).trans (twisted s j a b ev bf x both.1 both.2 r (u i) (u l))
      apply miss
      refine ⟨fun i => s.placedTw true x (z i),fun i l il => (cmp true i l).mpr (mu il),?_⟩
      intro i l; simp only [s.outputTw]; exact (ord i l).trans (cmp false i l).symm
    · intro ok hit
      apply Classes39.Spiral.spiral_excludes (fun i => (η i).val) (fun i => (s.spiralPerm x i).val)
        (fun i => s.cell ((s.placedTw true x).symm i)) forbid _ (trans sub hit)
      intro i j ij
      obtain ⟨p,rfl⟩ := (s.placedTw true x).surjective i
      obtain ⟨q,rfl⟩ := (s.placedTw true x).surjective j
      simp only [Equiv.symm_apply_apply,s.outputTw]
      change Classes39.Spiral.pairOK _ _ (decide (s.placedTw false x p<s.placedTw false x q))=true
      simp only [s.placed_lt]
      exact s.pair_rule x ok p q ((s.placed_lt ..).mp ij)
  exact ⟨_,_,union_sparse ..,Lanes.count_signed s _ _ s.spiral_injective s.spiral_decode accept s.spiral_common⟩
#print axioms spiral_window
end
end PermanentMod.Frame41.Window
