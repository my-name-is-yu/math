import Input

namespace WeightedCSP.Serial

open Groundwork Groundwork.Prog Input

def header (n : ℕ) (rest : Word) : Word := List.replicate n true ++ false :: rest

@[simp] theorem field_prefix (n : ℕ) (rest : Word) : field (header n rest) = n := by
  unfold field header
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ]

@[simp] theorem tail_prefix (n : ℕ) (rest : Word) : tail (header n rest) = rest := by
  unfold tail
  rw [field_prefix]
  unfold header
  simpa using (List.drop_length_add_append (l₁:=List.replicate n true) (l₂:=false :: rest) 1)

def packet (w : ℕ) (z : ℤ) := decide (z<0) :: toWord w z.natAbs
@[simp] theorem packet_length (w : ℕ) (z : ℤ) : (packet w z).length = w+1 := by simp [packet]

theorem drop_packets (w : ℕ) (zs : List ℤ) {i : ℕ} (hi : i<zs.length) :
    ∃ rest, (zs.flatMap (packet w)).drop (i*(w+1)) = packet w zs[i] ++ rest := by
  induction zs generalizing i with
  | nil => simp at hi
  | cons z zs ih =>
    cases i with
    | zero => exact ⟨zs.flatMap (packet w),by simp⟩
    | succ i =>
      obtain ⟨r,eq⟩ := ih (i:=i) (by simpa using hi)
      refine ⟨r,?_⟩
      simp only [List.flatMap_cons,List.getElem_cons_succ]
      rw [Nat.succ_mul,Nat.add_comm,←packet_length w z,List.drop_length_add_append,packet_length,eq]

def wrap (v n w : ℕ) (adj : Fin (v^2) → Bool) (zs : List ℤ) :=
  header v (header n (header w (List.ofFn adj ++ zs.flatMap (packet w))))

@[simp] theorem v_wrap (v n w adj zs) : vertices (wrap v n w adj zs) = v := by simp [vertices,wrap]
@[simp] theorem n_wrap (v n w adj zs) : domain (wrap v n w adj zs) = n := by simp [domain,wrap]
@[simp] theorem w_wrap (v n w adj zs) : precision (wrap v n w adj zs) = w := by simp [precision,wrap]
@[simp] theorem data_wrap (v n w adj zs) :
    payload (wrap v n w adj zs) = List.ofFn adj ++ zs.flatMap (packet w) := by simp [payload,wrap]

theorem at_edge (v n w adj zs) (a b : ℕ) (hi : min a b*v+max a b<v^2) :
    edge (wrap v n w adj zs) a b = adj ⟨min a b*v+max a b,hi⟩ := by
  simp only [edge,data_wrap,v_wrap,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa),List.getElem?_eq_getElem (by simpa)]
  simp

theorem signed_at (v n w adj zs) {i : ℕ} (hi : i<zs.length) (hw : (zs[i]).natAbs < 2^w) :
    signed (wrap v n w adj zs) i = zs[i] := by
  obtain ⟨rest,eq⟩ := drop_packets w zs hi
  let data := List.ofFn adj ++ zs.flatMap (packet w)
  let pos := v^2+i*(w+1)
  have cut : data.drop pos = packet w zs[i] ++ rest := by
    simpa [data,pos] using (List.drop_length_add_append (l₁:=List.ofFn adj) (l₂:=zs.flatMap (packet w)) (i*(w+1))).trans eq
  have sign : data.getD pos false = decide (zs[i]<0) := by
    rw [List.getD_eq_getElem?_getD]
    have h : data[pos]? = (data.drop pos)[0]? := by simp [List.getElem?_drop]
    rw [h,cut]; simp [packet]
  have mag : ((data.drop (pos+1)).take w) = toWord w (zs[i]).natAbs := by
    rw [List.drop_add_one_eq_tail_drop,cut]; simp [packet,List.take_left' (length_toWord _ _)]
  simp only [signed,v_wrap,w_wrap,data_wrap]
  change (if data.getD pos false then -(ofWord ((data.drop (pos+1)).take w):ℤ) else _) = _
  rw [sign,mag,ofWord_toWord hw]
  split <;> rename_i h <;> simp_all [abs_of_neg,abs_of_nonneg]

theorem wrap_length (v n w adj zs) :
    (wrap v n w adj zs).length = v+n+w+3+v^2+zs.length*(w+1) := by
  have h : (zs.flatMap (packet w)).length = zs.length*(w+1) := by
    induction zs with
    | nil => simp
    | cons z zs ih => simp [Nat.succ_mul,ih]; omega
  simp [wrap,header,h]; omega

end WeightedCSP.Serial
