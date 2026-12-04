import Core.QLineInterpolation

/-! Explicit edge and unary occurrence lists of the one-parameter Fourier graph. -/
namespace QLinePhaseGraph
open QLineFourier QLineReduction Finset Polynomial
open Classical
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E]

abbrev Slot := Unit ⊕ Fin 4 × Bool
abbrev Vertex (V E : Type) := V ⊕ E × Slot
def old (v : V) : Vertex V E := .inl v
def aux (e : E) : Vertex V E := .inr (e,.inl ())
def port (e : E) (j : Fin 4) (h : Bool) : Vertex V E := .inr (e,.inr (j,h))

def assignments : ((V → Bool) × (E → Local)) ≃ (Vertex V E → Bool) where
  toFun p
    | .inl v => p.1 v
    | .inr (e,.inl ()) => (p.2 e).1
    | .inr (e,.inr (j,false)) => ((p.2 e).2 j).1
    | .inr (e,.inr (j,true)) => ((p.2 e).2 j).2
  invFun f := (fun v => f (old v), fun e => (f (aux e),fun j => (f (port e j false),f (port e j true))))
  left_inv _ := rfl
  right_inv f := by funext a;rcases a with _|⟨_,_|⟨_,b⟩⟩ <;> first | rfl | cases b <;> rfl

def ins (u v : E → V) (e : E) : Fin 4 → List (Vertex V E) :=
  ![[old (u e),old (v e)], [old (u e),aux e], [old (v e),aux e], [old (u e),old (v e),aux e]]

/-- Each check has one edge to the parity output and one to each input bit. -/
def edgesAt (u v : E → V) (e : E) : List (Vertex V E × Vertex V E) :=
  (List.finRange 4).flatMap fun j =>
    (port e j false :: ins u v e j).map (fun a => (port e j true,a))

def pinsAt (u v : E → V) (e : E) : List (Vertex V E) :=
  [old (u e),old (v e),aux e] ++ (List.finRange 4).flatMap fun j =>
    List.replicate (fee j) (port e j false)

theorem lengths (u v : E → V) (e : E) :
    (edgesAt u v e).length=13 ∧ (pinsAt u v e).length=25 := by
  constructor <;> rfl

def active {W : Type} (f : W → Bool) (es : List (W × W)) : ℕ :=
  (es.map (fun p => (f p.1 && f p.2).toNat)).sum
def chosen {W : Type} (f : W → Bool) (ps : List W) : ℕ :=
  (ps.map fun p => (f p).toNat).sum

private theorem sum_blocks {W : Type} {k : ℕ} (g : Fin k → List W) (f : W → ℕ) :
    (((List.finRange k).flatMap g).map f).sum = ∑ j, ((g j).map f).sum := by
  have aux (us : List (Fin k)) :
      ((us.flatMap g).map f).sum = (us.map fun j => ((g j).map f).sum).sum := by
    induction us with
    | nil => rfl
    | cons a as ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
  rw [aux, ←List.ofFn_eq_map, List.sum_ofFn]

@[simp] private theorem readOld (x : V → Bool) (l : E → Local) (v : V) :
    assignments (x,l) (old v)=x v := rfl
@[simp] private theorem readAux (x : V → Bool) (l : E → Local) (e : E) :
    assignments (x,l) (aux e)=(l e).1 := rfl
@[simp] private theorem readS (x : V → Bool) (l : E → Local) (e : E) (j : Fin 4) :
    assignments (x,l) (port e j false)=((l e).2 j).1 := rfl
@[simp] private theorem readH (x : V → Bool) (l : E → Local) (e : E) (j : Fin 4) :
    assignments (x,l) (port e j true)=((l e).2 j).2 := rfl

theorem pin_at (u v : E → V) (x : V → Bool) (l : E → Local) (e : E) :
    chosen (assignments (x,l)) (pinsAt u v e) = degreeAt (x (u e)) (x (v e)) (l e) := by
  simp [chosen,pinsAt,List.map_append,sum_blocks,degreeAt,add_assoc]

private theorem char_split {R : Type*} [CommRing R] (b x y : Bool) :
    character (R:=R) b (xor x y) = character b x * character b y := by
  cases b <;> cases x <;> cases y <;> simp [character]

private theorem phase_char {R : Type*} [CommRing R] (x y : Bool) :
    (-1:R) ^ (x && y).toNat = character x y := by cases x <;> cases y <;> simp [character]

private theorem ins0 (u v : E → V) (e : E) : ins u v e 0 = [old (u e),old (v e)] := rfl
private theorem par0 (a b c : Bool) : parity a b c 0 = xor a b := rfl
private theorem ins1 (u v : E → V) (e : E) : ins u v e 1 = [old (u e),aux e] := rfl
private theorem par1 (a b c : Bool) : parity a b c 1 = xor a c := rfl
private theorem ins2 (u v : E → V) (e : E) : ins u v e 2 = [old (v e),aux e] := rfl
private theorem par2 (a b c : Bool) : parity a b c 2 = xor b c := rfl
private theorem ins3 (u v : E → V) (e : E) : ins u v e 3 = [old (u e),old (v e),aux e] := rfl
private theorem par3 (a b c : Bool) : parity a b c 3 = xor (xor a b) c := rfl

theorem edge_at {R : Type*} [CommRing R] (u v : E → V) (x : V → Bool) (l : E → Local) (e : E) :
    (-1:R) ^ active (assignments (x,l)) (edgesAt u v e) = signAt (x (u e)) (x (v e)) (l e) := by
  unfold active edgesAt signAt
  rw [sum_blocks, ←Finset.prod_pow_eq_pow_sum]
  apply prod_congr rfl; intro j _
  fin_cases j <;> simp only [show (⟨0,by decide⟩ : Fin 4)=0 by rfl, show (⟨1,by decide⟩ : Fin 4)=1 by rfl, show (⟨2,by decide⟩ : Fin 4)=2 by rfl, show (⟨3,by decide⟩ : Fin 4)=3 by rfl] <;>
    simp only [ins0,ins1,ins2,ins3,par0,par1,par2,par3,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      pow_add,readOld,readAux,readH,readS,phase_char,char_split]
  all_goals first | rfl | ring

variable (u v : Fin m → V)

def links := (List.finRange m).flatMap (edgesAt u v)
def pins := (List.finRange m).flatMap (pinsAt u v)

theorem length_links : (links u v).length = 13*m := by
  simp [links,List.length_flatMap,fun e => (lengths u v e).1,Nat.mul_comm,Function.comp_def]
theorem length_pins : (pins u v).length = 25*m := by
  simp [pins,List.length_flatMap,fun e => (lengths u v e).2,Nat.mul_comm,Function.comp_def]

set_option maxRecDepth 6000 in
theorem spin_eq {R : Type*} [CommRing R] (t : R) :
    (spinPoly u v).eval t = ∑ f : Vertex V (Fin m) → Bool,
      (-1:R)^(active f (links u v)) * t^(chosen f (pins u v)) := by
  let enc : ((V → Bool) × (Fin m → Local)) ≃ (Vertex V (Fin m) → Bool) := assignments
  let summand (f : Vertex V (Fin m) → Bool) := (-1:R)^(active f (links u v))*t^(chosen f (pins u v))
  have term (x : V → Bool) (l : Fin m → Local) :
      (∏ e, signAt (x (u e)) (x (v e)) (l e)) * t^(∑ e, degreeAt (x (u e)) (x (v e)) (l e)) =
        summand (assignments (x,l)) := by
      dsimp only [summand]
      have he : active (assignments (x,l)) (links u v)=
          ∑ e,active (assignments (x,l)) (edgesAt u v e) := sum_blocks _ _
      have hp : chosen (assignments (x,l)) (pins u v)=
          ∑ e,chosen (assignments (x,l)) (pinsAt u v e) := sum_blocks _ _
      rw [he,hp]
      simp [←Finset.prod_pow_eq_pow_sum, edge_at,pin_at]
  calc
    _ = ∑ x : V → Bool, ∑ l : Fin m → Local, summand (assignments (x,l)) := by
      simp only [spinPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,term]
      first | exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr (Finset.ext (fun _ => by simp)) (fun _ _ => rfl)) | rfl
    _ = ∑ f, summand f := by
      simpa only [Fintype.sum_prod_type, enc] using enc.sum_comp summand

end
end QLinePhaseGraph
