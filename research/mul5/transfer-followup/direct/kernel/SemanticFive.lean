import SemanticChart
import FivePower

namespace SemanticChart
open BooleanShadows FiveBlock SevenInputLifts.Semantic Submodule

def size : ℕ → ℕ | 0 => 0 | k+1 => size k + 6

@[simp] theorem size_eq (k : ℕ) : size k = 6*k := by
  induction k <;> simp [size, Nat.mul_succ, *]

/-- On each step prepend the six independent input bits of the new block. -/
def powerChart : (k : ℕ) → Chart (power k).Inputs (size k)
  | 0 => { encode := fun _ => (), zero := rfl, add := fun _ _ => rfl }
  | k+1 => {
    encode := fun (x,y) => (bit (y 0), bit (y 1), bit (y 2), bit (y 3),
      bit (y 4), bit (y 5), (powerChart k).encode x)
    zero := by
      change (bit 0, bit 0, bit 0, bit 0, bit 0, bit 0, (powerChart k).encode 0) = _
      simp [origin, (powerChart k).zero, size]
    add := by
      rintro ⟨a,x⟩ ⟨b,y⟩
      change (bit (x 0+y 0), bit (x 1+y 1), bit (x 2+y 2), bit (x 3+y 3),
        bit (x 4+y 4), bit (x 5+y 5), (powerChart k).encode (a+b)) = _
      simp [size,shift,(powerChart k).add]
  }

@[simp] theorem bit_val (b : Bool) : bit (val b) = b := by cases b <;> decide

/-- Each physical cube assignment corresponds to exactly one list of blocks. -/
theorem chart_bijective (k : ℕ) : Function.Bijective (powerChart k).encode := by
  induction k with
  | zero =>
    constructor
    · intro a b _; funext i; exact Fin.elim0 i
    · intro x; exact ⟨0, by cases x; rfl⟩
  | succ k ih =>
    constructor
    · rintro ⟨a,x⟩ ⟨b,y⟩ h
      change (bit (x 0),bit (x 1),bit (x 2),bit (x 3),bit (x 4),bit (x 5),(powerChart k).encode a) =
        (bit (y 0),bit (y 1),bit (y 2),bit (y 3),bit (y 4),bit (y 5),(powerChart k).encode b) at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h0,h1,h2,h3,h4,h5,hab⟩ := h
      have hxy : x = y := by
        funext i
        fin_cases i <;> first
          | simpa only [val_bit] using congrArg val h0
          | simpa only [val_bit] using congrArg val h1
          | simpa only [val_bit] using congrArg val h2
          | simpa only [val_bit] using congrArg val h3
          | simpa only [val_bit] using congrArg val h4
          | simpa only [val_bit] using congrArg val h5
      exact Prod.ext (ih.1 hab) hxy
    · rintro ⟨a,b,c,d,e,f,old⟩
      obtain ⟨x,hx⟩ := ih.2 old
      let y : B := ![val a,val b,val c,val d,val e,val f]
      refine ⟨(x,y),?_⟩
      change (bit (y 0),bit (y 1),bit (y 2),bit (y 3),bit (y 4),bit (y 5),(powerChart k).encode x) = _
      simp [y,hx,bit_val]

def block (k : ℕ) (i : Fin k) : (power k).Inputs → B := match k, i with
  | 0, i => Fin.elim0 i
  | k+1, i => Fin.cases Prod.snd (fun j => fun x => block k j x.1) i

def coord (k : ℕ) (i : Fin k) (j : Fin 5) : Shadow (power k).Inputs :=
  (affines _).mkQ (fun x => H j (block k i x))

theorem target_of_coordinates (k : ℕ) :
    (power k).target = span F {q | ∃ i j, q = coord k i j} := by
  induction k with
  | zero =>
    have he : {q : Shadow (power 0).Inputs | ∃ i j, q = coord 0 i j} = ∅ := by
      ext x
      constructor
      · rintro ⟨i,_,_⟩; exact Fin.elim0 i
      · simp
    rw [he,span_empty]; rfl
  | succ k ih =>
    change (power k).target.map (liftOld _) ⊔ S.map (liftNew _) = _
    rw [ih, map_span, S, map_span]
    apply le_antisymm
    · rw [sup_le_iff]
      constructor
      · rw [span_le]
        rintro _ ⟨_,⟨i,j,rfl⟩,rfl⟩
        apply subset_span
        exact ⟨i.succ,j,by simp [liftOld,coord,restrict_repr,pull,block,restrict]; rfl⟩
      · rw [span_le]
        rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
        apply subset_span
        exact ⟨0,j,by simp [liftNew,coord,restrict_repr,pull,output,block,restrict]; rfl⟩
    · rw [span_le]
      rintro _ ⟨i,j,rfl⟩
      refine Fin.cases ?_ (fun t => ?_) i
      · apply Submodule.mem_sup_right
        apply subset_span
        exact ⟨output j,⟨j,rfl⟩,by simp [liftNew,coord,pull,output,block,restrict]; rfl⟩
      · apply Submodule.mem_sup_left
        apply subset_span
        exact ⟨coord k t j,⟨t,j,rfl⟩,by simp [liftOld,coord,pull,block,restrict]; rfl⟩

theorem represents_of_semantic (k : ℕ) {gs : List (Fn (size k))}
    (built : Circuit false gs) (quad : ∀ g ∈ gs, Quadratic g)
    (computes : ∀ i j, ∃ f, Available gs f ∧
      ∀ x, value (powerChart k) f x = H j (block k i x)) :
    Achieves _ (power k).target gs.length := by
  apply physical_to_flat (powerChart k) _ built quad
  rw [target_of_coordinates, span_le]
  rintro _ ⟨i,j,rfl⟩
  obtain ⟨f,hf,e⟩ := computes i j
  apply subset_span
  exact ⟨f,hf,congrArg (affines _).mkQ (funext (fun x => (e x).symm))⟩
end SemanticChart
