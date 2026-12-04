import Core.GridFrameCover
import Core.GridFrameAddresses
namespace CyclicGrid.Frame
open Equiv Pins GridCycleWalls AvoidanceClasses
noncomputable section
open Classical
variable {k q : ℕ} {M : Fin k → Fin k → Option Bool}

/-- Two perfect matchings partition the cells of the cyclic support. -/
structure Pure (M : Fin k → Fin k → Option Bool) where
  two : 2≤k
  rs : Perm (Fin k)
  cs : Perm (Fin k)
  edge : Bool → Perm (Fin k)
  sep : ∀ r,edge false r≠edge true r
  edgeA : ∀ i,edge false (rs i)=cs i
  edgeB : ∀ i,edge true (rs (finRotate k i))=cs i
  cells : ∀ r c,(M r c).isSome ↔ ∃ d,edge d r=c
namespace Pure
variable (P : Pure M)
def sign (d : Bool) (r : Fin k) := (M r (P.edge d r)).getD false
theorem occupied (d : Bool) (r : Fin k) : M r (P.edge d r)=some (P.sign d r) := by
  have h := (P.cells r _).2 ⟨d,rfl⟩
  unfold sign;cases e : M r (P.edge d r) <;> simp_all
def liftEdge (d : Bool) : Ends k ≃ Ends k where
  toFun x := (P.edge d x.1,x.2 ^^ P.sign d x.1)
  invFun y := ((P.edge d).symm y.1,y.2 ^^ P.sign d ((P.edge d).symm y.1))
  left_inv := by rintro ⟨r,s⟩;simp
  right_inv := by rintro ⟨c,s⟩;simp
def bit (z : Fin 4) := decide (z.val%2=1)
def transport : Loc k q ≃ Loc k q where
  toFun z := (P.liftEdge (bit z.2.2) z.1,z.2)
  invFun z := ((P.liftEdge (bit z.2.2)).symm z.1,z.2)
  left_inv := by intro z;simp
  right_inv := by intro z;simp
def mark (q : ℕ) : PermN (Count k q) := ((place k q).symm.trans P.transport).trans (place k q)
@[simp] theorem forward (e : Ends k) (i : Fin q) (z : Fin 4) :
    P.mark q (addr e i z)=addr (P.liftEdge (bit z) e) i z := by
  change place k q (P.transport ((place k q).symm (place k q (e,i,z))))=_
  rw [Equiv.symm_apply_apply];rfl
@[simp] theorem backward (e : Ends k) (i : Fin q) (z : Fin 4) :
    (P.mark q).symm (addr e i z)=addr ((P.liftEdge (bit z)).symm e) i z := by
  apply (P.mark q).injective
  rw [Equiv.apply_symm_apply,forward,Equiv.apply_symm_apply]
theorem split {r : Fin k} {b c : Bool} (h : P.edge b r=P.edge c r) : b=c := by
  cases b <;> cases c <;> first | rfl | exact False.elim (P.sep _ h) | exact False.elim (P.sep _ h.symm)
theorem reflect_off (s : Bool) (i : Fin q) (z : Fin 4) :
    off (!s) i z=(off s i z).rev := by
  apply Fin.ext;have := i.isLt;have := z.isLt;cases s <;> simp [off,Fin.rev] <;> omega
theorem valid : Fits M (P.mark q) (slots k q).band (slots k q).band := by
  refine ⟨(slots k q).mono,(slots k q).mono,?_⟩
  intro i j
  obtain ⟨⟨⟨r,s⟩,l,z⟩,rfl⟩ := (place k q).surjective i
  obtain ⟨⟨⟨r',s'⟩,l',z'⟩,rfl⟩ := (place k q).surjective j
  simp only [show ∀ w : Loc k q,place k q w=addr w.1 w.2.1 w.2.2 from fun _ => rfl,forward,band_addr]
  intro hr hc;change r=r' at hr;subst r'
  change P.edge (bit z) r=P.edge (bit z') r at hc
  have bb := P.split hc
  refine ⟨P.sign (bit z) r,P.occupied _ _,?_⟩
  intro lt;have small := (same_strip (e:=(r,s)) (f:=(r,s')) rfl l l' z z').mp lt
  change (if P.sign (bit z) r then _ else _)
  cases eq : P.sign (bit z) r
  · apply (same_strip hc ..).mpr
    simpa only [liftEdge,Equiv.coe_fn_mk,←bb,eq,Bool.xor_false] using small
  · apply (same_strip hc.symm ..).mpr
    change off (s' ^^ P.sign (bit z') r) l' z'<off (s ^^ P.sign (bit z) r) l z
    simpa only [←bb,eq,Bool.xor_true,reflect_off,Fin.rev_lt_rev] using small
theorem align : ∀ j s,M ((slots k q).band j) ((slots k q).band (P.mark q j))=some s →
    (decide (j.val<(slots k q).gap ((slots k q).band j)) ^^
     decide ((P.mark q j).val<(slots k q).gap ((slots k q).band (P.mark q j))))=s := by
  intro j s;obtain ⟨⟨e,l,z⟩,rfl⟩ := (place k q).surjective j
  change M ((slots k q).band (addr e l z)) _=_ → _
  change M ((slots k q).band (addr e l z)) ((slots k q).band (P.mark q (addr e l z)))=some s →
    (decide ((addr e l z).val<(slots k q).gap ((slots k q).band (addr e l z))) ^^ decide ((P.mark q (addr e l z)).val<(slots k q).gap ((slots k q).band (P.mark q (addr e l z)))))=s
  rw [forward,band_addr,band_addr,before_gap,before_gap]
  change M e.1 (P.edge (bit z) e.1)=some s → ((!e.2) ^^ (!(e.2 ^^ P.sign (bit z) e.1)))=s
  rw [P.occupied];intro eq;cases Option.some.inj eq;cases e.2 <;> cases P.sign (bit z) e.1 <;> rfl
end Pure
end
end CyclicGrid.Frame
