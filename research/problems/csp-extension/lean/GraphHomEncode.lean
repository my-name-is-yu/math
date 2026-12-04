import GraphHomValue

namespace GraphHomCount
open WeightedCSP WeightedCSP.Input Groundwork Groundwork.Prog
variable {v n m : ℕ}
/-- The fixed-width endpoint block of row j followed by the shared host. -/
def expand (x : Word) :=
  let y := tail x
  let m := field x
  let v := vertices y
  let n := domain y
  let w := precision y
  let data := payload y
  let cut := n*n*(w+1)
  let mat := data.take cut
  let ends := data.drop cut
  Serial.header m (Serial.header v (Serial.header n (Serial.header w
    (List.replicate (v*v) false ++ (List.range m).flatMap fun j =>
      (ends.drop (j*(2*(w+1)))).take (2*(w+1)) ++ mat))))

set_option maxHeartbeats 1000000 in
theorem expand_poly : PolyT expand := by
  let x := PolyT.id' (α:=Word)
  have v := vertices_unary (tail_poly x)
  have z := PolyT.map (f:= fun (_ : Word) (_ : Unit) => false) (PolyT.const false) (v.mul v)
  have zeros : PolyT fun x => List.replicate (vertices (tail x)*vertices (tail x)) false :=
    z.congr fun _ => by simp
  unfold expand
  apply Raw.header_poly (field_unary x)
  apply Raw.header_poly v
  apply Raw.header_poly (domain_unary (tail_poly x))
  apply Raw.header_poly (prec_unary (tail_poly x))
  apply PolyT.append zeros
  apply PolyT.flatMap _ (PolyT.range (field_unary x))
  let arg := PolyT.id' (α:=Word×ℕ)
  have y := tail_poly arg.fst
  have n := domain_poly y
  have w := (prec_poly y).add (PolyT.const 1)
  have cut := (n.mul n).mul w
  have data := payload_poly y
  have sz := (PolyT.const 2).mul w
  exact PolyT.append (PolyT.take sz (PolyT.drop (arg.snd.mul sz) (PolyT.drop cut data))) (PolyT.take cut data)

theorem host_length (A : Fin n→Fin n→ℤ) (w : ℕ) : (host A w).length=n*n*(w+1) := by
  rw [host,Raw.flat_length _ _ (Serial.packet_length w),List.length_ofFn]

def pairWord (w : ℕ) (e : Fin v×Fin v) := Serial.packet w e.1.val ++ Serial.packet w e.2.val
theorem pair_length (w : ℕ) (e : Fin v×Fin v) : (pairWord w e).length=2*(w+1) := by simp [pairWord]; omega
theorem endpoint_at (H : Pattern v m) (w : ℕ) (j : Fin m) :
    ((endpoints H w).drop (j.val*(2*(w+1)))).take (2*(w+1))=pairWord w (H.edge j) := by
  obtain ⟨rest,h⟩ := Raw.drops (List.ofFn H.edge) (pairWord w) _ (pair_length w) (j:=j.val) (by simp)
  change (((List.ofFn H.edge).flatMap (pairWord w)).drop _).take _ = _
  rw [h,List.getElem_ofFn,←pair_length w (H.edge j)]
  simp

theorem expand_input (H : Pattern v m) (A : Fin n→Fin n→ℤ) (b : ℕ) :
    expand (input H A b) = Raw.encode (tables H A) b := by
  let w := Raw.width v b
  let mat := host A w
  let ends := endpoints H w
  have splitT : (mat++ends).take (n*n*(w+1))=mat := by rw [←host_length A w]; simp [mat]
  have splitD : (mat++ends).drop (n*n*(w+1))=ends := by rw [←host_length A w]; simp [mat]
  simp only [expand,input,Raw.encode,Serial.wrap,vertices,domain,precision,payload,Serial.field_prefix,Serial.tail_prefix]
  change Serial.header m (Serial.header v (Serial.header n (Serial.header w (List.replicate (v*v) false ++
    (List.range m).flatMap fun j => (((mat++ends).drop (n*n*(w+1))).drop (j*(2*(w+1)))).take (2*(w+1)) ++ (mat++ends).take (n*n*(w+1)))))) = _
  rw [splitT,splitD]
  simp only [Raw.rows,List.flatMap_assoc,List.ofFn_const,pow_two]
  congr 5
  rw [List.flatMap_def,Prepare.map_range,List.flatMap_def,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  rw [endpoint_at]
  simp [pairWord,mat,host,w,tables,Raw.record,List.append_assoc]

end GraphHomCount
