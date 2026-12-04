import HafnianProgram
noncomputable section
namespace HafnianMod.Wire
open Finset Groundwork WeightedCSP WeightedCSP.Input
variable {N k : ℕ}
variable (A : Matrix (Fin N) (Fin N) ℤ) (i : Fin (N/2+1)) (j : Fin (ct k))
local notation "src" => source A k
local notation "idx" => key i j
local notation "qj" => job j
@[simp] theorem dim_src : dim src=N := by simp [dim]
@[simp] theorem kn_src : precn src=k := by simp [precn]
@[simp] theorem md_src : modn src=Numeric.modSize N k := by simp [modn]
@[simp] theorem it_src : steps src=iterations N k := by simp [steps]
@[simp] theorem round_src : roundAt src idx=i.val := by rw [roundAt,(key_index A i j).1,dim_src,min_eq_left (by omega : i.val≤N/2)]
@[simp] theorem ev_src : evalAt src idx=point N k i.val := by simp [evalAt]
theorem grid_ok : PermanentMod.Host.readMat N (Numeric.modSize N k) (grid src)=hostInput A k := by
  rw [grid,raw_src]
  exact PermanentMod.Program.array_ok A k _
theorem cap_val {m : ℕ} [NeZero m] (x : ℕ) {v : ZMod m} (h : (PermanentMod.Host.cap m x : ZMod m)=v) :
    PermanentMod.Host.cap m x=v.val := by
  have hm:=NeZero.pos m
  rw [←h,ZMod.val_natCast,Nat.mod_eq_of_lt]
  unfold PermanentMod.Host.cap
  rw [max_eq_right hm]
  exact Nat.mod_lt _ hm
theorem valB (u v : Fin N) : bc src idx u v=(hostB A k i u v).val := by
  unfold bc
  rw [dim_src,md_src,ev_src]
  apply cap_val
  have hh := Numeric.b_ok (Numeric.mod_pos N k) (grid src) (point N k i) u v
  rwa [grid_ok] at hh
theorem valU (even : Even N) (u v : Fin N) : uc src idx u v=(hostU A k i u v).val := by
  unfold uc
  rw [dim_src,md_src,ev_src,it_src]
  apply cap_val
  have hh := Numeric.u_ok even (Numeric.mod_pos N k) (grid src) (N*N) (point N k i) (iterations N k) u v
  have lim : slice (hostInput A k) (N*N)=hostInput A k := by
    ext a b
    apply if_pos
    have w := key_val (finProdFinEquiv (a,b))
    rw [Equiv.symm_apply_apply] at w
    exact w ▸ (finProdFinEquiv (a,b)).isLt
  rwa [grid_ok,lim] at hh
theorem valScalar (even : Even N) : sc src idx=(pfOn (hostB A k i) univ).val := by
  unfold sc
  rw [dim_src,md_src,ev_src,it_src]
  apply cap_val
  have hh := Numeric.scalar_ok even (Numeric.mod_pos N k) (grid src) (point N k i) (iterations N k) (point_nil N k i)
  rwa [grid_ok] at hh
theorem edge_asc (q : Job k) (b : rowIndex q) : (endpoints q b).1 ≤ (endpoints q b).2 := by
  rcases b with b|b|b
  · exact (mem_upper.mp ((good_partial q.2.1.property.2.1).1 b.property)).2.2.le
  · exact (mem_upper.mp (((matching_iff ..).mp q.2.2.property).1 b.property)).2.2.le
  · have hh : b.val.1.val+1=b.val.2.val := (mem_filter.mp b.property).2
    change b.val.1.val≤b.val.2.val
    omega
theorem choose_row (even : Even N) (r : rowIndex qj) (u v : Fin N) :
    PermanentMod.Layout.chooseWeight (role qj r) (bc src idx u v) (uc src idx u v) u.val v.val =
      weights (lifted (hostB A k i)) (lifted (hostU A k i)) (role qj r) u v := by
  rw [valB A i j,valU A i j even]
  rcases r with r|r|r <;> simp [role,PermanentMod.Layout.chooseWeight,weights,lifted]

theorem row_ok (even : Even N) (r : Fin (Fintype.card (rowIndex qj))) :
    rowData src idx r.val=Raw.record (callTables A k i qj r) := by
  let b := (rowEquiv qj).symm r
  let e:=endpoints qj b
  obtain ⟨a₀,b₀,c₀⟩ := row_field A i j r
  simp only [rowData,fieldOf,a₀,b₀,c₀,dim_src]
  rw [Prepare.map_range]
  unfold Raw.record callTables tables Factors.binary
  rw [dif_pos (edge_asc qj b)]
  apply congrArg₂ List.cons rfl
  apply congrArg₂ List.cons rfl
  apply congrArg List.ofFn
  funext s
  exact choose_row A i j even b (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2

set_option maxHeartbeats 1800000 in
theorem build_ok (even : Even N) : build (src,idx)=Raw.encode (callTables A k i qj) (capBits src) := by
  obtain ⟨v,m,_,_⟩ := fields A i j
  unfold build Raw.encode Serial.wrap
  simp only [fieldOf,v,m,dim_src]
  have hh : (List.range (Fintype.card (rowIndex qj))).flatMap (rowData src idx)=Raw.rows (callTables A k i qj) := by
    simp only [Raw.rows,List.flatMap_def,Prepare.map_range,List.map_ofFn]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    exact funext (fun r => row_ok A i j even r)
  rw [hh]
  have mask : (List.ofFn (fun _ : Fin (qj.1.val^2) => false)) = List.replicate (qj.1.val*qj.1.val) false := by simp [pow_two]
  rw [←mask]
private theorem parity (l : ℕ) (w m : ℤ) :
    (if (l+(decide (w<0)).toNat)%2=0 then m*(w.natAbs:ℤ) else -(m*(w.natAbs:ℤ))) =
    (-1:ℤ)^l*m*w := by
  rcases Nat.even_or_odd l with ⟨t,ht⟩|⟨t,ht⟩ <;> subst l <;>
    by_cases hw : w<0 <;> simp [hw,abs_of_neg,abs_of_nonneg,le_of_not_gt,two_mul,pow_add,
       ←mul_pow] <;> ring_nf <;> simp_all

theorem weight_ok (even : Even N) : weight (src,idx)=callWeight A i.val qj := by
  obtain ⟨_,_,m,s⟩ := fields A i j
  unfold weight callWeight
  simp only [fieldOf,m,s,dim_src,round_src,valScalar A i j even,PermanentMod.Program.choose_ok (show i.val≤N/2 by omega)]
  unfold PermanentMod.Scalar.kernel
  let w:=shapeSign qj.2.1 qj.2.2.val
  let m : ℤ:=(N/2).choose i
  let g : ℤ:=(pfOn (hostB A k i) univ).val
  change (if (N/2-i.val+(decide (w<0)).toNat)%2=0 then m*(w.natAbs:ℤ)*g else -(m*(w.natAbs:ℤ)*g))=
    (-1:ℤ)^(N/2-i.val)*m*w*g
  have p := parity (N/2-i.val) w m
  split_ifs at p ⊢ <;> linear_combination g*p
end HafnianMod.Wire
