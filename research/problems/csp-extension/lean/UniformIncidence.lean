import UniformPackedJobs
import UniformPorts

noncomputable section
namespace PermanentMod.Uniform.Incidence
open Wire Packed Jobs Shape Chain Finset
variable {k : ℕ} (q : Job k)

def encodeVar {a} : Vars a → ℕ
  | .inl i => 2*i.val
  | .inr i => 2*i.val+1

theorem var_inj (a) : Function.Injective (@encodeVar a) := by
  rintro (i|i) (j|j) eq <;> dsimp [encodeVar] at eq
  all_goals first | omega | congr 1; exact Fin.ext (by omega)

def checkAddr : Checks (E q) ≃ Fin (2*q.1.val) where
  toFun
    | .inl e => ⟨2*((edgeEquiv q).symm e).val,by have := ((edgeEquiv q).symm e).isLt; omega⟩
    | .inr e => ⟨2*((edgeEquiv q).symm e).val+1,by have := ((edgeEquiv q).symm e).isLt; omega⟩
  invFun r := let e := edgeEquiv q ⟨r.val/2,by have := r.isLt; omega⟩
              if r.val%2=0 then .inl e else .inr e
  left_inv := by rintro (e|e) <;> simp
                 apply (edgeEquiv q).symm.injective; apply Fin.ext; simp; omega
  right_inv := by intro r; dsimp only; split_ifs <;> apply Fin.ext <;> simp <;> omega

def physical : Checks (E q) × Bool ≃ Fin (4*q.1.val) where
  toFun ci := ⟨2*(checkAddr q ci.1).val+ci.2.toNat,by have := (checkAddr q ci.1).isLt; cases ci.2 <;> simp_all <;> omega⟩
  invFun p := ((checkAddr q).symm ⟨p.val/2,by have := p.isLt; omega⟩,decide (p.val%2=1))
  left_inv := by rintro ⟨c,b⟩; cases b <;> simp
                 apply (checkAddr q).injective; apply Fin.ext; simp; omega
  right_inv := by intro p; apply Fin.ext; simp only [Equiv.apply_symm_apply]; by_cases h : p.val%2=1 <;> simp [h] <;> omega

theorem owner_physical (ci : Checks (E q) × Bool) :
    owner k (index q) (physical q ci)=encodeVar (Shape.endpoint (E q) ci) := by
  have each (e : ↥(E q).val) := endpoints q ((edgeEquiv q).symm e)
  simp only [Equiv.apply_symm_apply] at each
  have addr (l s e : ℕ) (hs : s≤1) (he : e≤1) :
      owner k (index q) (2*(2*l+s)+e)=2*Wire.endpoint k (index q) l e+s := by
    unfold owner
    rw [show (2*(2*l+s)+e)/4=l by omega,show (2*(2*l+s)+e)%2=e by omega,
      show (2*(2*l+s)+e)/2%2=s by omega]
  rcases ci with ⟨(e|e),b⟩ <;> cases b
  · change owner _ _ (2*(2*_+0)+0)=2*e.val.1.val
    rw [addr _ _ _ (by decide) (by decide),(each e).1,Nat.add_zero]
  · change owner _ _ (2*(2*_+0)+1)=2*e.val.2.val
    rw [addr _ _ _ (by decide) (by decide),(each e).2,Nat.add_zero]
  · change owner _ _ (2*(2*_+1)+0)=2*e.val.1.val+1
    rw [addr _ _ _ (by decide) (by decide),(each e).1]
  · change owner _ _ (2*(2*_+1)+1)=2*e.val.2.val+1
    rw [addr _ _ _ (by decide) (by decide),(each e).2]

theorem target_var (v : Vars q.2.1.val) :
    target k (index q) (encodeVar v)=encodeVar (turn (pi q) v) := by
  cases v with
  | inl i => simp [encodeVar,target,turn]
  | inr i =>
    have h := i.isLt; have := q.2.1.isLt; have := q.1.isLt
    simp [encodeVar,target,turn,show (2*i.val+1)/2=i.val by omega,perm_index q i (by omega),h]

end PermanentMod.Uniform.Incidence
