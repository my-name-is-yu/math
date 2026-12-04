import PairsSpiral43
namespace PermanentMod.Pairs43.Catalog
open Equiv Event40 Event40.Schedule Frame41 Cycle42
noncomputable section
open scoped Classical
set_option maxHeartbeats 0
set_option maxRecDepth 12000
def p1432 : Perm (Fin 4) := Frame41.Cert.mkPerm (![0,3,2,1]) (![0,3,2,1]) (by decide) (by decide)
def p2143 : Perm (Fin 4) := Frame41.Cert.mkPerm (![1,0,3,2]) (![1,0,3,2]) (by decide) (by decide)
def p2431 : Perm (Fin 4) := Frame41.Cert.mkPerm (![1,3,2,0]) (![3,0,2,1]) (by decide) (by decide)
def p3142 : Perm (Fin 4) := Frame41.Cert.mkPerm (![2,0,3,1]) (![1,3,0,2]) (by decide) (by decide)
def p3214 : Perm (Fin 4) := Frame41.Cert.mkPerm (![2,1,0,3]) (![2,1,0,3]) (by decide) (by decide)
def p3241 : Perm (Fin 4) := Frame41.Cert.mkPerm (![2,1,3,0]) (![3,1,0,2]) (by decide) (by decide)
def p3412 : Perm (Fin 4) := Frame41.Cert.mkPerm (![2,3,0,1]) (![2,3,0,1]) (by decide) (by decide)
def p3421 : Perm (Fin 4) := Frame41.Cert.mkPerm (![2,3,1,0]) (![3,2,0,1]) (by decide) (by decide)
def p4132 : Perm (Fin 4) := Frame41.Cert.mkPerm (![3,0,2,1]) (![1,3,2,0]) (by decide) (by decide)
def p4213 : Perm (Fin 4) := Frame41.Cert.mkPerm (![3,1,0,2]) (![2,1,3,0]) (by decide) (by decide)
def p4231 : Perm (Fin 4) := Frame41.Cert.mkPerm (![3,1,2,0]) (![3,1,2,0]) (by decide) (by decide)
def p4312 : Perm (Fin 4) := Frame41.Cert.mkPerm (![3,2,0,1]) (![2,3,1,0]) (by decide) (by decide)
def p4321 : Perm (Fin 4) := Frame41.Cert.mkPerm (![3,2,1,0]) (![3,2,1,0]) (by decide) (by decide)
private def s1432 : Sample := ⟨3,4656,4656,1070933841291908355,1068700806492394755,25747,801⟩
private theorem ok1432 : s1432.OK := by decide
private def s2431 : Sample := ⟨3,561,4611,1070933841275131140,1068700806492394755,25747,801⟩
private theorem ok2431 : s2431.OK := by decide
private def s3421 : Sample := ⟨3,306,4131,1070933841275131140,1027905699849967365,25513,800⟩
private theorem ok3421 : s3421.OK := by decide
private def s4231 : Sample := ⟨3,531,531,1070933841275131140,1068419331515684100,25657,784⟩
private theorem ok4231 : s4231.OK := by decide
def ForPair {n : ℕ} (a b : Perm (Fin 4)) (A : Matrix (Fin n) (Fin n) ℤ) (x : ℕ) (u : ℤˣ) :=
  SparseBinary A ∧ perAvoid (fun p => Avoid a p ∧ Avoid b p) A=(x:ℤ) ∧
    detAvoid (fun p => Avoid a p ∧ Avoid b p) A=(u:ℤ)*x
theorem normalized_1234_1243 {V m : ℕ} (s : Schedule V m) (g : ℤˣ) :
    ∃ A : Matrix (Fin (Fintype.card (Geo.Slot s)+2)) _ ℤ, ForPair p3421 p4321 A s.count g := by
  obtain ⟨A,sp,allC⟩ := template_sandwich s p3421 s3421.t.template s3421.t.point (by decide) g
  have a : Occ dec3 p3421 := ⟨![0,2,3],by decide,by decide⟩
  have b : Occ dec3 p4321 := ⟨![0,1,2],by decide,by decide⟩
  exact ⟨A,sp,allC _ (fun _ h => ⟨fun hit => h (Window.trans a hit),fun hit => h (Window.trans b hit)⟩) (fun _ h => h.1)⟩
#print axioms normalized_1234_1243
theorem normalized_1234_1324 {V m : ℕ} (s : Schedule V m) (g : ℤˣ) :
    ∃ A : Matrix (Fin (Fintype.card (Geo.Slot s)+2)) _ ℤ, ForPair p4231 p4321 A s.count g := by
  obtain ⟨A,sp,allC⟩ := template_sandwich s p4231 s4231.t.template s4231.t.point (by decide) g
  have a : Occ dec3 p4231 := ⟨![0,1,3],by decide,by decide⟩
  have b : Occ dec3 p4321 := ⟨![0,1,2],by decide,by decide⟩
  exact ⟨A,sp,allC _ (fun _ h => ⟨fun hit => h (Window.trans a hit),fun hit => h (Window.trans b hit)⟩) (fun _ h => h.1)⟩
#print axioms normalized_1234_1324
theorem normalized_1234_1342 {V m : ℕ} (s : Schedule V m) (g : ℤˣ) :
    ∃ A : Matrix (Fin (Fintype.card (Geo.Slot s)+2)) _ ℤ, ForPair p2431 p4321 A s.count g := by
  obtain ⟨A,sp,allC⟩ := template_sandwich s p2431 s2431.t.template s2431.t.point (by decide) g
  have a : Occ dec3 p2431 := ⟨![1,2,3],by decide,by decide⟩
  have b : Occ dec3 p4321 := ⟨![0,1,2],by decide,by decide⟩
  exact ⟨A,sp,allC _ (fun _ h => ⟨fun hit => h (Window.trans a hit),fun hit => h (Window.trans b hit)⟩) (fun _ h => h.1)⟩
#print axioms normalized_1234_1342
theorem normalized_1234_2341 {V m : ℕ} (s : Schedule V m) (g : ℤˣ) :
    ∃ A : Matrix (Fin (Fintype.card (Geo.Slot s)+2)) _ ℤ, ForPair p1432 p4321 A s.count g := by
  obtain ⟨A,sp,allC⟩ := template_sandwich s p1432 s1432.t.template s1432.t.point (by decide) g
  have a : Occ dec3 p1432 := ⟨![1,2,3],by decide,by decide⟩
  have b : Occ dec3 p4321 := ⟨![0,1,2],by decide,by decide⟩
  exact ⟨A,sp,allC _ (fun _ h => ⟨fun hit => h (Window.trans a hit),fun hit => h (Window.trans b hit)⟩) (fun _ h => h.1)⟩
#print axioms normalized_1234_2341
theorem normalized_1243_1324 {V m : ℕ} (s : Schedule V m) (g : ℤˣ) :
    ∃ A : Matrix (Fin (Fintype.card (Geo.Slot s)+2)) _ ℤ, ForPair p3421 p4231 A s.count g := by
  obtain ⟨A,sp,allC⟩ := template_sandwich s p3421 s3421.t.template s3421.t.point (by decide) g
  have a : Occ dec3 p3421 := ⟨![0,2,3],by decide,by decide⟩
  have b : Occ dec3 p4231 := ⟨![0,1,3],by decide,by decide⟩
  exact ⟨A,sp,allC _ (fun _ h => ⟨fun hit => h (Window.trans a hit),fun hit => h (Window.trans b hit)⟩) (fun _ h => h.1)⟩
#print axioms normalized_1243_1324
theorem normalized_1243_1342 {V m : ℕ} (s : Schedule V m) (g : ℤˣ) :
    ∃ A : Matrix (Fin (Fintype.card (Geo.Slot s)+2)) _ ℤ, ForPair p2431 p3421 A s.count g := by
  obtain ⟨A,sp,allC⟩ := template_sandwich s p2431 s2431.t.template s2431.t.point (by decide) g
  have a : Occ dec3 p2431 := ⟨![1,2,3],by decide,by decide⟩
  have b : Occ dec3 p3421 := ⟨![0,2,3],by decide,by decide⟩
  exact ⟨A,sp,allC _ (fun _ h => ⟨fun hit => h (Window.trans a hit),fun hit => h (Window.trans b hit)⟩) (fun _ h => h.1)⟩
#print axioms normalized_1243_1342
theorem normalized_1243_2134 {V m : ℕ} (s : Schedule V m) (g : ℤˣ) :
    ∃ A : Matrix (Fin (Fintype.card (Geo.Slot s)+2)) _ ℤ, ForPair p3421 p4312 A s.count g := by
  obtain ⟨A,sp,allC⟩ := template_sandwich s p3421 s3421.t.template s3421.t.point (by decide) g
  have a : Occ dec3 p3421 := ⟨![0,2,3],by decide,by decide⟩
  have b : Occ dec3 p4312 := ⟨![0,1,2],by decide,by decide⟩
  exact ⟨A,sp,allC _ (fun _ h => ⟨fun hit => h (Window.trans a hit),fun hit => h (Window.trans b hit)⟩) (fun _ h => h.1)⟩
#print axioms normalized_1243_2134
theorem normalized_1243_2314 {V m : ℕ} (s : Schedule V m) (g : ℤˣ) :
    ∃ A : Matrix (Fin (Fintype.card (Geo.Slot s)+2)) _ ℤ, ForPair p2431 p4312 A s.count g := by
  obtain ⟨A,sp,allC⟩ := template_sandwich s p2431 s2431.t.template s2431.t.point (by decide) g
  have a : Occ dec3 p2431 := ⟨![1,2,3],by decide,by decide⟩
  have b : Occ dec3 p4312 := ⟨![0,1,2],by decide,by decide⟩
  exact ⟨A,sp,allC _ (fun _ h => ⟨fun hit => h (Window.trans a hit),fun hit => h (Window.trans b hit)⟩) (fun _ h => h.1)⟩
#print axioms normalized_1243_2314
theorem normalized_1243_2341 {V m : ℕ} (s : Schedule V m) (g : ℤˣ) :
    ∃ A : Matrix (Fin (Fintype.card (Geo.Slot s)+2)) _ ℤ, ForPair p1432 p3421 A s.count g := by
  obtain ⟨A,sp,allC⟩ := template_sandwich s p1432 s1432.t.template s1432.t.point (by decide) g
  have a : Occ dec3 p1432 := ⟨![1,2,3],by decide,by decide⟩
  have b : Occ dec3 p3421 := ⟨![0,2,3],by decide,by decide⟩
  exact ⟨A,sp,allC _ (fun _ h => ⟨fun hit => h (Window.trans a hit),fun hit => h (Window.trans b hit)⟩) (fun _ h => h.1)⟩
#print axioms normalized_1243_2341
theorem normalized_1324_1342 {V m : ℕ} (s : Schedule V m) (g : ℤˣ) :
    ∃ A : Matrix (Fin (Fintype.card (Geo.Slot s)+2)) _ ℤ, ForPair p2431 p4231 A s.count g := by
  obtain ⟨A,sp,allC⟩ := template_sandwich s p2431 s2431.t.template s2431.t.point (by decide) g
  have a : Occ dec3 p2431 := ⟨![1,2,3],by decide,by decide⟩
  have b : Occ dec3 p4231 := ⟨![0,1,3],by decide,by decide⟩
  exact ⟨A,sp,allC _ (fun _ h => ⟨fun hit => h (Window.trans a hit),fun hit => h (Window.trans b hit)⟩) (fun _ h => h.1)⟩
#print axioms normalized_1324_1342
theorem normalized_1324_2341 {V m : ℕ} (s : Schedule V m) (g : ℤˣ) :
    ∃ A : Matrix (Fin (Fintype.card (Geo.Slot s)+2)) _ ℤ, ForPair p1432 p4231 A s.count g := by
  obtain ⟨A,sp,allC⟩ := template_sandwich s p1432 s1432.t.template s1432.t.point (by decide) g
  have a : Occ dec3 p1432 := ⟨![1,2,3],by decide,by decide⟩
  have b : Occ dec3 p4231 := ⟨![0,1,3],by decide,by decide⟩
  exact ⟨A,sp,allC _ (fun _ h => ⟨fun hit => h (Window.trans a hit),fun hit => h (Window.trans b hit)⟩) (fun _ h => h.1)⟩
#print axioms normalized_1324_2341
theorem normalized_1342_1423 {V m : ℕ} (s : Schedule V m) (g : ℤˣ) :
    ∃ A : Matrix (Fin (Fintype.card (Geo.Slot s)+2)) _ ℤ, ForPair p2431 p3241 A s.count g := by
  obtain ⟨A,sp,allC⟩ := template_sandwich s p2431 s2431.t.template s2431.t.point (by decide) g
  have a : Occ dec3 p2431 := ⟨![1,2,3],by decide,by decide⟩
  have b : Occ dec3 p3241 := ⟨![0,1,3],by decide,by decide⟩
  exact ⟨A,sp,allC _ (fun _ h => ⟨fun hit => h (Window.trans a hit),fun hit => h (Window.trans b hit)⟩) (fun _ h => h.1)⟩
#print axioms normalized_1342_1423
theorem normalized_1342_2314 {V m : ℕ} (s : Schedule V m) (g : ℤˣ) :
    ∃ A : Matrix (Fin (Fintype.card (Geo.Slot s)+2)) _ ℤ, ForPair p2431 p4132 A s.count g := by
  obtain ⟨A,sp,allC⟩ := template_sandwich s p2431 s2431.t.template s2431.t.point (by decide) g
  have a : Occ dec3 p2431 := ⟨![1,2,3],by decide,by decide⟩
  have b : Occ dec3 p4132 := ⟨![0,2,3],by decide,by decide⟩
  exact ⟨A,sp,allC _ (fun _ h => ⟨fun hit => h (Window.trans a hit),fun hit => h (Window.trans b hit)⟩) (fun _ h => h.1)⟩
#print axioms normalized_1342_2314
theorem normalized_1342_2341 {V m : ℕ} (s : Schedule V m) (g : ℤˣ) :
    ∃ A : Matrix (Fin (Fintype.card (Geo.Slot s)+2)) _ ℤ, ForPair p1432 p2431 A s.count g := by
  obtain ⟨A,sp,allC⟩ := template_sandwich s p1432 s1432.t.template s1432.t.point (by decide) g
  have a : Occ dec3 p1432 := ⟨![1,2,3],by decide,by decide⟩
  have b : Occ dec3 p2431 := ⟨![1,2,3],by decide,by decide⟩
  exact ⟨A,sp,allC _ (fun _ h => ⟨fun hit => h (Window.trans a hit),fun hit => h (Window.trans b hit)⟩) (fun _ h => h.1)⟩
#print axioms normalized_1342_2341
theorem normalized_1342_3124 {V m : ℕ} (s : Schedule V m) (g : ℤˣ) :
    ∃ A : Matrix (Fin (Fintype.card (Geo.Slot s)+2)) _ ℤ, ForPair p2431 p4213 A s.count g := by
  obtain ⟨A,sp,allC⟩ := template_sandwich s p2431 s2431.t.template s2431.t.point (by decide) g
  have a : Occ dec3 p2431 := ⟨![1,2,3],by decide,by decide⟩
  have b : Occ dec3 p4213 := ⟨![0,1,2],by decide,by decide⟩
  exact ⟨A,sp,allC _ (fun _ h => ⟨fun hit => h (Window.trans a hit),fun hit => h (Window.trans b hit)⟩) (fun _ h => h.1)⟩
#print axioms normalized_1342_3124
theorem normalized_1342_4123 {V m : ℕ} (s : Schedule V m) (g : ℤˣ) :
    ∃ A : Matrix (Fin (Fintype.card (Geo.Slot s)+2)) _ ℤ, ForPair p1432 p3241 A s.count g := by
  obtain ⟨A,sp,allC⟩ := template_sandwich s p1432 s1432.t.template s1432.t.point (by decide) g
  have a : Occ dec3 p1432 := ⟨![1,2,3],by decide,by decide⟩
  have b : Occ dec3 p3241 := ⟨![0,1,3],by decide,by decide⟩
  exact ⟨A,sp,allC _ (fun _ h => ⟨fun hit => h (Window.trans a hit),fun hit => h (Window.trans b hit)⟩) (fun _ h => h.1)⟩
#print axioms normalized_1342_4123
theorem normalized_1432_3214 {V m : ℕ} (s : Schedule V m) (g : ℤˣ) :
    ∃ A : Matrix (Fin (Fintype.card (Geo.Slot s)+2)) _ ℤ, ForPair p1432 p3214 A s.count g := by
  obtain ⟨A,sp,allC⟩ := template_sandwich s p1432 s1432.t.template s1432.t.point (by decide) g
  have a : Occ dec3 p1432 := ⟨![1,2,3],by decide,by decide⟩
  have b : Occ dec3 p3214 := ⟨![0,1,2],by decide,by decide⟩
  exact ⟨A,sp,allC _ (fun _ h => ⟨fun hit => h (Window.trans a hit),fun hit => h (Window.trans b hit)⟩) (fun _ h => h.1)⟩
#print axioms normalized_1432_3214
private theorem bound3412 {n} (p : Perm (Fin n)) (h : Avoid p3412 p) : avoids3412 p := by
  rintro ⟨a,b,c,d,ab,bc,cd,pab,pcd,pda⟩
  apply h; refine ⟨![a,b,c,d],?_,?_⟩
  · apply Fin.strictMono_iff_lt_succ.mpr; intro i; fin_cases i <;> assumption
  · intro i j; fin_cases i <;> fin_cases j <;> simp [p3412,Frame41.Cert.mkPerm] at * <;> omega
theorem spiral_2143 {v m : ℕ} (s : Schedule v m) (g : ℤˣ) :
    ∃ A : Matrix (Fin (s.nTw+2)) _ ℤ, ForPair p3412 p2143 A s.count g := by
  obtain ⟨A,sp,allC⟩ := spiral_sandwich s g
  refine ⟨A,sp,allC _ (fun q h => ⟨?_,?_⟩) (fun p h => bound3412 p h.1)⟩
  · exact h p3412 (by unfold Classes39.Spiral.forbidden; decide) ⟨2,1,by decide⟩
  · exact h p2143 (by unfold Classes39.Spiral.forbidden; decide) ⟨1,2,by decide⟩
#print axioms spiral_2143
theorem spiral_3142 {v m : ℕ} (s : Schedule v m) (g : ℤˣ) :
    ∃ A : Matrix (Fin (s.nTw+2)) _ ℤ, ForPair p3412 p3142 A s.count g := by
  obtain ⟨A,sp,allC⟩ := spiral_sandwich s g
  refine ⟨A,sp,allC _ (fun q h => ⟨?_,?_⟩) (fun p h => bound3412 p h.1)⟩
  · exact h p3412 (by unfold Classes39.Spiral.forbidden; decide) ⟨2,1,by decide⟩
  · exact h p3142 (by unfold Classes39.Spiral.forbidden; decide) ⟨1,2,by decide⟩
#print axioms spiral_3142
end
end PermanentMod.Pairs43.Catalog
