import Core.QLineBoardOrder

namespace QLineGraph
open QLineBoard
open Classical
noncomputable section
variable {V : Type} [Fintype V] {m : ℕ}

/-- Uniform tokens make even isolated vertices and repeated edge events legal. -/
abbrev k (m : ℕ) (_ : V) := 4*m
abbrev T (V : Type) (m : ℕ) := Token (k (V:=V) m)
abbrev Label (m : ℕ) := Fin m × Bool × Bool
def offset (right switched : Bool) := 1+2*right.toNat+switched.toNat
def token (u v : Fin m → V) (e : Fin m) (b f : Bool) : T V m :=
  ⟨if b then v e else u e, ⟨4*e.val+offset b f, by
    have h := e.isLt; cases b <;> cases f <;> simp [offset,k] <;> omega⟩⟩

def tagged (u v : Fin m → V) : Label m ↪ T V m where
  toFun p := token u v p.1 p.2.1 p.2.2
  inj' := by
    rintro ⟨e,b,f⟩ ⟨d,c,g⟩ eq
    have h := congrArg (fun i : T V m => i.2.val) eq
    change 4*e.val+offset b f=4*d.val+offset c g at h
    cases b <;> cases f <;> cases c <;> cases g <;> simp [offset] at h <;>
      first | omega | (congr 2 <;> first | rfl | exact Fin.ext (by omega))

def site (u v : Fin m → V) : Fin m × Bool ↪ T V m where
  toFun eb := token u v eb.1 eb.2 false
  inj' := by
    rintro ⟨e,b⟩ ⟨d,c⟩ h
    have eq := (tagged u v).injective (a₁:=(e,b,false)) (a₂:=(d,c,false)) h
    exact congrArg (fun t : Label m => (t.1,t.2.1)) eq

theorem run_site (u v : Fin m → V) (x : V → Bool) (e : Fin m) (b : Bool) :
    base (k m) x (site u v (e,b)) =
      token u v e b (x (if b then v e else u e)) := by
  change base _ x ⟨_,_⟩=_
  rw [base_eval]
  cases h : x (if b then v e else u e)
  · rfl
  · congr 1
    apply Fin.ext
    change (finRotate _ (token u v e b false).2 : ℕ)=_
    rw [coe_finRotate_of_ne_last]
    · cases b <;> rfl
    · intro z
      have val := congrArg Fin.val z
      have lt := e.isLt
      cases b <;> simp [token,offset,k] at val <;> omega

/-- Partial inverse used only to assign consecutive row/column comparison keys. -/
def labelOf {A B : Type} (j : A ↪ B) (t : B) : Option A :=
  if h : ∃ a, j a=t then some h.choose else none

@[simp] theorem label_exact {A B : Type} (j : A ↪ B) (a : A) : labelOf j (j a)=some a := by
  unfold labelOf
  split_ifs with h
  · exact congrArg some (j.injective h.choose_spec)
  · exact False.elim (h ⟨_,rfl⟩)

theorem of_label {A B : Type} (j : A ↪ B) {t : B} {a : A} (h : labelOf j t=some a) :
    j a=t := by
  unfold labelOf at h
  split_ifs at h with ex
  · exact (Option.some.inj h) ▸ ex.choose_spec

def bucket (u v : Fin m → V) (a : T V m) : ℕ :=
  match labelOf (site u v) a with
  | some p => p.1.val
  | none => m+(Fintype.equivFin _ a).val

def tie (u v : Fin m → V) (a : T V m) : Bool :=
  ((labelOf (site u v) a).map Prod.snd).getD false

def ceiling (V : Type) [Fintype V] (m : ℕ) := m + Fintype.card (T V m)
def key (u v : Fin m → V) (rev : Bool) (a : T V m) :=
  2*(if rev then ceiling V m - bucket u v a else bucket u v a) + (tie u v a).toNat

theorem bucket_le (u v : Fin m → V) (a : T V m) : bucket u v a ≤ ceiling V m := by
  unfold bucket ceiling
  split
  next p _ => have := p.1.isLt; omega
  next => exact Nat.add_le_add_left (Fintype.equivFin _ a).isLt.le _

theorem same_bucket (u v : Fin m → V) (a b : T V m) (eq : bucket u v a=bucket u v b) :
    a=b ∨ ∃ e, (a=site u v (e,false) ∧ b=site u v (e,true)) ∨
                (b=site u v (e,false) ∧ a=site u v (e,true)) := by
  cases la : labelOf (site u v) a with
  | none =>
    cases lb : labelOf (site u v) b with
    | none => left; exact (Fintype.equivFin _).injective (Fin.ext (by simpa [bucket,la,lb] using eq))
    | some p => have := p.1.isLt; simp [bucket,la,lb] at eq; omega
  | some p =>
    cases lb : labelOf (site u v) b with
    | none => have := p.1.isLt; simp [bucket,la,lb] at eq; omega
    | some q =>
      obtain ⟨e,f⟩ := p
      obtain ⟨d,g⟩ := q
      have h : e=d := Fin.ext (by simpa [bucket,la,lb] using eq)
      subst d
      rw [←of_label _ la,←of_label _ lb]
      cases f <;> cases g <;> simp <;> exact ⟨_, by simp⟩

def paired (u v : Fin m → V) (a b : T V m) : Prop :=
  (∃ e, a=site u v (e,false) ∧ b=site u v (e,true)) ∨
  (∃ e, b=site u v (e,false) ∧ a=site u v (e,true))

theorem pair_keys (u v : Fin m → V) (e : Fin m) (f rev : Bool) :
    key u v rev (site u v (e,f)) =
      2*(if rev then ceiling V m-e.val else e.val)+f.toNat := by simp [key,bucket,tie]

theorem tie_lt (u v : Fin m → V) (a : T V m) : (tie u v a).toNat < 2 := by
  cases tie u v a <;> decide

theorem key_inj (u v : Fin m → V) (r : Bool) : Function.Injective (key u v r) := by
  intro a b eq
  have h := eq
  unfold key at h
  have t := tie_lt u v a
  have t' := tie_lt u v b
  have cap := bucket_le u v a
  have cap' := bucket_le u v b
  have grp : bucket u v a=bucket u v b := by cases r <;> simp at h <;> omega
  rcases same_bucket u v a b grp with he|⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact he
  all_goals simp [pair_keys] at eq

theorem reverse_order (u v : Fin m → V) (a b : T V m) :
    key u v true a < key u v true b ↔
      if paired u v a b then key u v false a < key u v false b else key u v false b < key u v false a := by
  split_ifs with pair
  · rcases pair with ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩ <;> simp [pair_keys]
  · by_cases h : bucket u v a=bucket u v b
    · rcases same_bucket u v a b h with eq|⟨e,p|p⟩
      · simp [eq]
      · exact False.elim (pair (.inl ⟨e,p⟩))
      · exact False.elim (pair (.inr ⟨e,p⟩))
    · have := bucket_le u v a
      have := bucket_le u v b
      have := tie_lt u v a
      have := tie_lt u v b
      simp only [key,Bool.true_eq,if_true,Bool.false_eq_true,if_false]
      omega

/-- Left-original, right-switched, left-switched, right-original. -/
def portRank : Bool → Bool → ℕ
  | false,false => 0 | true,true => 1 | false,true => 2 | true,false => 3

def column (u v : Fin m → V) (a : T V m) : ℕ :=
  match labelOf (tagged u v) a with
  | some p => 4*p.1.val+portRank p.2.1 p.2.2
  | none => 4*m+(Fintype.equivFin _ a).val

@[simp] theorem at_token (u v : Fin m → V) (e : Fin m) (b f : Bool) :
    column u v (token u v e b f)=4*e.val+portRank b f := by
  change column u v (tagged u v (e,b,f))=_
  simp [column]

theorem col_inj (u v : Fin m → V) : Function.Injective (column u v) := by
  intro a b h
  cases aa : labelOf (tagged u v) a with
  | none =>
    cases bb : labelOf (tagged u v) b with
    | none => exact (Fintype.equivFin _).injective (Fin.ext (by simpa [column,aa,bb] using h))
    | some p =>
      obtain ⟨e,x,y⟩ := p
      have := e.isLt
      cases x <;> cases y <;> simp [column,aa,bb,portRank] at h <;> omega
  | some p =>
    cases bb : labelOf (tagged u v) b with
    | none =>
      obtain ⟨e,x,y⟩ := p
      have := e.isLt
      cases x <;> cases y <;> simp [column,aa,bb,portRank] at h <;> omega
    | some q =>
      obtain ⟨e,x,y⟩ := p
      obtain ⟨d,z,w⟩ := q
      rw [←of_label _ aa,←of_label _ bb]
      congr 1
      simp only [column,aa,bb] at h
      cases x <;> cases y <;> cases z <;> cases w <;> simp [portRank] at h <;>
        first | omega | (congr 2 <;> first | rfl | exact Fin.ext (by omega))

def orders (u v : Fin m → V) : Orders (k (V:=V) m) :=
  ⟨fun r => Schedule321.ranks (key u v r), column u v, col_inj u v⟩

theorem row_forward (u v : Fin m → V) (e : Fin m) :
    (orders u v).rowKeys false (site u v (e,false)) < (orders u v).rowKeys false (site u v (e,true)) :=
  Schedule321.ranks_lt _ (by simp [pair_keys])

theorem row_second (u v : Fin m → V) (a b : T V m) :
    (orders u v).rowKeys true a < (orders u v).rowKeys true b ↔
      if paired u v a b then (orders u v).rowKeys false a < (orders u v).rowKeys false b
      else (orders u v).rowKeys false b < (orders u v).rowKeys false a := by
  simp only [orders, Orders.ranks_lt_iff _ (key_inj u v _)]
  exact reverse_order u v a b

theorem interaction (u v : Fin m → V) (x : V → Bool) (e : Fin m) :
    (orders u v).baseCol (base _ x (site u v (e,true))) <
      (orders u v).baseCol (base _ x (site u v (e,false))) ↔ x (u e)=true ∧ x (v e)=true := by
  change column u v _ < column u v _ ↔ _
  rw [run_site,run_site,at_token,at_token]
  cases hx : x (u e) <;> cases hy : x (v e) <;> simp [hx,hy,portRank]

theorem size (u v : Fin m → V) :
    Fintype.card (Cell (k (V:=V) m)) = (8*m+3)*Fintype.card V := by
  simp [Cell,Token,k,Fintype.card_sigma,Fintype.card_prod,Fintype.card_sum]
  ring

end
end QLineGraph
