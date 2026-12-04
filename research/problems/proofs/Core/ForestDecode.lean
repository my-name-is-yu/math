import Core.ForestSchedule
namespace ForestGrid
open Finset Equiv EasyGrid AvoidanceClasses GridCycleWalls
open CyclicGrid.HostMarks (Vertex)
noncomputable section
open Classical
variable {a b n : ℕ}
abbrev rowAx (s : Vertex a b → Bool) := rx (b:=b) (fun i=>s (.inl i))
abbrev colAx (s : Vertex a b → Bool) := cy (a:=a) (fun j=>s (.inr j))
theorem axis_decode {α : Type} (x : Axis α) (co : Coherent x) (w : Fin n → α) (q : PermN n)
    (bands : ∀ i j,q i≤q j → x.strip (w i)≤x.strip (w j))
    (local' : ∀ i j,i<j → x.strip (w i)=x.strip (w j) →
      decide (q i<q j)= !(x.negative (w j))) : axisRank x w=q := by
  have both (i j : Fin n) (lt:i<j) : decide (q i<q j)=decide (axisRank x w i<axisRank x w j) := by
    rw [←forward_eq x co w lt];unfold forward
    rcases lt_trichotomy (x.strip (w i)) (x.strip (w j)) with l|l|l
    · have h:q i<q j := by by_contra! z; exact l.not_ge (bands j i z)
      simp [h,l]
    · simpa [l] using local' i j lt l
    · have h:¬q i<q j := fun z=>l.not_ge (bands i j z.le)
      simp [h,l.not_gt,l.ne']
  have mon : StrictMono ((axisRank x w).symm.trans q) := by
    intro i j lt
    obtain ⟨i,rfl⟩:=(axisRank x w).surjective i;obtain ⟨j,rfl⟩:=(axisRank x w).surjective j
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    rcases lt_trichotomy i j with h|rfl|h
    · have z:=both i j h;simpa [lt] using z
    · exact (lt_irrefl _ lt).elim
    · have z:=both j i h;have ne:=q.injective.ne h.ne; simp only [lt.not_gt,decide_false,decide_eq_false_iff_not] at z;omega
  apply Equiv.ext;intro i;have v:=congrFun mon.eq_id (axisRank x w i)
  simpa using v.symm

theorem same_dir {u v : Fin n} (ne:u≠v) (d : Bool) :
    port d u < port d v ↔ decide (u<v)=!d := by
  cases d <;> rcases lt_or_gt_of_ne ne with l|l <;> simp [port,l,l.not_gt,Fin.rev_lt_rev]

theorem decode (M : Fin a → Fin b → Option Bool) (s : Vertex a b → Bool) (p : PermN n)
    (f : Fin n → Cell a b) (g : Grids M p f) (v : PermN n) (sched : ForestGreedy.Sched (dep p f s) v) :
    let w:= f ∘ v
    axisRank (rowAx s) w=v ∧ axisRank (colAx s) w=v.trans p := by
  let w:=f ∘ v
  have fit:=(grids_iff ..).mp g
  have ord (z : Vertex a b) (i j : Fin n) (lt:i<j) (u:atBand f z (v i)) (t:atBand f z (v j)) :
      clock p s z (v i)<clock p s z (v j) := by
    have inj:Function.Injective (clock p s z) := by
      cases z <;> first | exact port_inj _ | exact (port_inj _).comp p.injective
    rcases lt_or_gt_of_ne (inj.ne (v.injective.ne lt.ne)) with h|h
    · exact h
    · have no:=sched _ _ ⟨z,t,u,h⟩;simp only [Equiv.symm_apply_apply] at no;omega
  constructor
  · apply axis_decode _ (rx_ok _) w v
    · intro i j le;exact fit.1 le
    · intro i j lt eq
      have ee:(f (v i)).1=(f (v j)).1:=Fin.ext eq
      exact (same_dir (v.injective.ne lt.ne) _).mp (ord (.inl _) i j lt ee rfl)
  · apply axis_decode _ (cy_ok _) w (v.trans p)
    · intro i j le;change (f (v i)).2 ≤ (f (v j)).2;simpa only [Equiv.symm_apply_apply] using fit.2.1 (show p (v i) ≤ p (v j) from le)
    · intro i j lt eq
      have ee:(f (v i)).2=(f (v j)).2:=Fin.ext eq
      exact (same_dir (p.injective.ne (v.injective.ne lt.ne)) _).mp (ord (.inr _) i j lt ee rfl)

theorem own (M : Fin a → Fin b → Option Bool) (s : Vertex a b → Bool) (dir : Direction M s)
    (w : Fin n → Cell a b) (valid : ∀ i,(M (w i).1 (w i).2).isSome) :
    let x:=rowAx s; let y:=colAx s;let f:=colors x w;let p:=perm x y w
    Grids M p f ∧ ForestGreedy.Sched (dep p f s) (axisRank x w) := by
  let x:=rowAx s;let y:=colAx s
  let r:=axisRank x w;let c:=axisRank y w
  let f:=colors x w;let p:=perm x y w
  have at' (i) : p (r i)=c i := by simp [p,r,c,perm]
  have fi (i) : f (r i)=w i := by simp [f,r,colors]
  have win {i j : Fin n} (l:i<j) (e:(w i).1=(w j).1) :
      decide (r i<r j)= !s (.inl (w j).1) := by
    rw [←forward_eq x (rx_ok _) w l];simp [forward,x,rx,e]
  have wout {i j : Fin n} (l:i<j) (e:(w i).2=(w j).2) :
      decide (c i<c j)= !s (.inr (w j).2) := by
    rw [←forward_eq y (cy_ok _) w l];simp [forward,y,cy,e]
  constructor
  · apply (gridded_time M x y (rx_ok _) (cy_ok _) w w).mpr
    refine ⟨valid,fun i j l=>?_⟩
    have bd {k : ℕ} (g h : Fin k) (d : Bool) :
        (if (decide (g.val<h.val) || (decide (g.val=h.val) && !d)) then decide (g≤h) else decide (h≤g))=true := by
      change (if (decide (g.val<h.val) || (decide (g.val=h.val) && !d)) then decide (g.val≤h.val) else decide (h.val≤g.val))=true
      generalize g.val = G; generalize h.val = H
      rcases lt_trichotomy G H with l|e|l
      · simp [l,l.le]
      · simp [e]
      · simp [l.not_gt,l.ne',l.le]
    simp only [pairOK,Bool.and_eq_true]
    refine ⟨⟨bd _ _ _,bd _ _ _⟩,?_⟩
    by_cases e:w i=w j
    · obtain ⟨d,hd⟩:=Option.isSome_iff_exists.mp (valid j)
      have z:=dir _ _ _ hd;rw [e];simp [forward,x,y,rx,cy,hd,z]
    · simp [e]
  · intro u v dep';obtain ⟨i,rfl⟩:=r.surjective u;obtain ⟨j,rfl⟩:=r.surjective v
    change r.symm (r i)<r.symm (r j);simp only [Equiv.symm_apply_apply]
    change dep p f s (r i) (r j) at dep'
    obtain ⟨z,zi,zj,h⟩:=dep'
    rcases lt_trichotomy i j with lt|rfl|lt
    · exact lt
    · exact (lt_irrefl _ h).elim
    · cases z with
      | inl k =>
        change (f (r i)).1=k at zi;change (f (r j)).1=k at zj
        rw [fi] at zi zj;obtain rfl:=zi.symm
        have v:=win lt zj
        have no:=(same_dir (r.injective.ne lt.ne) _).mpr v
        exact (no.not_gt h).elim
      | inr k =>
        change (f (r i)).2=k at zi;change (f (r j)).2=k at zj
        rw [fi] at zi zj;obtain rfl:=zi.symm
        have no:=(same_dir (c.injective.ne lt.ne) _).mpr (wout lt zj)
        change port _ (p (r i))<port _ (p (r j)) at h
        rw [at',at'] at h;exact (no.not_gt h).elim
end
end ForestGrid
