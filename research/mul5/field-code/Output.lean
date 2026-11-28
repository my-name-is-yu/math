import Matrix
import Flatten
namespace FieldCode
open SevenInputLifts.Semantic
set_option maxRecDepth 8192
def pack5 (f : Fin 5 → Bool) : V := BitVec.ofBoolListLE [f 0,f 1,f 2,f 3,f 4]
private theorem pack_at (f : Fin 5 → Bool) (i : Fin 5) : (pack5 f).getLsbD i.val = f i := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp only [pack5,BitVec.getLsbD_ofBoolListLE] <;> rfl
private theorem unpacked (v : V) (f : Fin 5 → Bool) : dot v (pack5 f) =
    ((v[0] && f 0) ^^ (v[1] && f 1) ^^ (v[2] && f 2) ^^ (v[3] && f 3) ^^ (v[4] && f 4)) := by
  unfold dot
  have b (i : Fin 5) : (pack5 f)[i.val] = f i := pack_at f i
  have k0 : (pack5 f)[0] = f 0 := b 0
  have k1 : (pack5 f)[1] = f 1 := b 1
  have k2 : (pack5 f)[2] = f 2 := b 2
  have k3 : (pack5 f)[3] = f 3 := b 3
  have k4 : (pack5 f)[4] = f 4 := b 4
  rw [k0,k1,k2,k3,k4]
def comp (v : V) (f : Fin 5 → Fn n) : Fn n := fun x => dot v (pack5 (fun i => f i x))
private theorem collect_last {g : Fn n} {old : List (Fn n)} (h : Available (g::old) f) :
    ∃ r : Fn n, ∃ c : Bool, Available old r ∧ ∀ x, f x = (r x ^^ (c && g x)) := by
  induction h with
  | affine ha => exact ⟨_,false,.affine ha,by simp⟩
  | gate hg =>
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨fun _ => false,true,.affine (by intro u x; rfl),by simp⟩
    · exact ⟨_,false,.gate hg,by simp⟩
  | add _ _ ih jh =>
    obtain ⟨r,c,hr,er⟩ := ih
    obtain ⟨s,d,hs,es⟩ := jh
    refine ⟨plus r s,c ^^ d,.add hr hs,?_⟩
    intro x
    rw [plus,er,es,plus]
    have sh (u v z a b : Bool) :
      ((u ^^ (a && z)) ^^ (v ^^ (b && z))) = (u ^^ v ^^ ((a ^^ b) && z)) := by decide +revert
    exact sh ..

def Realizable (s : Nat) (f : Fn n) :=
  ∃ ds : List (Fn n), Circuit true ds ∧ ds.length ≤ s ∧ Available ds f

private theorem aff_ok (s : Nat) {f : Fn n} (h : Affine f) : Realizable s f :=
  ⟨[],.empty,Nat.zero_le s,.affine h⟩

private theorem add_product {a b r : Fn n} (ha : Affine a) (hb : Affine b)
    (h : Realizable s r) : Realizable (s+1) (plus r (prod a b)) := by
  obtain ⟨ds,hd,len,hr⟩ := h
  refine ⟨prod a b :: ds,.step hd (.affine ha) (.affine hb) (fun _ => ⟨ha,hb⟩),by simp; omega,?_⟩
  apply Available.add _ (.gate List.mem_cons_self)
  induction hr with
  | affine h => exact .affine h
  | gate h => exact .gate (List.mem_cons_of_mem _ h)
  | add _ _ ih jh => exact .add ih jh


private theorem wire_empty {f : Fn n} (h : Available [] f) : Affine f := by
  induction h with
  | affine ha => exact ha
  | gate hg => contradiction
  | add _ _ ih jh => exact affine_plus ih jh

private theorem comp_aff (f : Fin 5 → Fn n) (all : ∀ i, Affine (f i)) (v : V) :
    Affine (comp v f) := by
  let piece (i : Fin 5) : Fn n := fun x => v.getLsbD i.val && f i x
  have each i : Affine (piece i) := by
    dsimp [piece]
    cases v.getLsbD i.val
    · exact (by intro u x; rfl)
    · simpa using all i
  have form : comp v f = plus (plus (plus (plus (piece 0) (piece 1)) (piece 2)) (piece 3)) (piece 4) :=
    funext fun x => unpacked v (fun i => f i x)
  rw [form]
  exact affine_plus (affine_plus (affine_plus (affine_plus (each 0) (each 1)) (each 2)) (each 3)) (each 4)

private theorem collect_row (v : V) (f r : Fin 5 → Fn n) (c : Fin 5 → Bool) (g : Fn n)
    (e : ∀ i x, f i x = (r i x ^^ (c i && g x))) :
    ∀ x, comp v f x = (comp v r x ^^ (dot v (pack5 c) && g x)) := by
  intro x
  have packed : pack5 (fun i => f i x) = pack5 (fun i => r i x) ^^^ (if g x then pack5 c else 0) := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro j hj
    let i : Fin 5 := ⟨j,hj⟩
    change (pack5 (fun k => f k x)).getLsbD i.val = (pack5 (fun k => r k x) ^^^ (if g x then pack5 c else 0)).getLsbD i.val
    rw [BitVec.getLsbD_xor,pack_at,pack_at,e i x]
    cases flag : g x <;> simp
    exact (pack_at c i).symm
  unfold comp
  rw [packed,dot_add]
  cases g x <;> simp [dot]

/-- Physical readout masks give a binary output code. Its word weight bounds
the affine products needed for the corresponding scalar component. -/
theorem output_code {xs : List (Fn n)} (built : Circuit true xs) (f : Fin 5 → Fn n)
    (av : ∀ i, Available xs (f i)) :
    ∃ cs : List V, cs.length = xs.length ∧ ∀ v, Realizable (score v cs) (comp v f) := by
  induction built generalizing f with
  | empty =>
    exact ⟨[],rfl,fun v => aff_ok _ (comp_aff f (fun i => wire_empty (av i)) v)⟩
  | @step old a b prev _ _ flat ih =>
    classical
    let r i := Classical.choose (collect_last (av i))
    let c i := Classical.choose (Classical.choose_spec (collect_last (av i)))
    have spec i : Available old (r i) ∧ ∀ x, f i x = (r i x ^^ (c i && prod a b x)) :=
      Classical.choose_spec (Classical.choose_spec (collect_last (av i)))
    obtain ⟨cs,len,cover⟩ := ih r (fun i => (spec i).1)
    refine ⟨pack5 c :: cs,by simp [len],?_⟩
    intro v
    have eq := collect_row v f r c (prod a b) (fun i => (spec i).2)
    rw [cons_score]
    cases flag : dot v (pack5 c)
    · simpa [flag] using (show Realizable (score v cs) (comp v f) from
        (show comp v f = comp v r from funext (fun x => by simpa [flag] using eq x)) ▸ cover v)
    · have same : comp v f = plus (comp v r) (prod a b) := funext fun x => by simpa [flag,plus] using eq x
      rw [same]
      simpa [Nat.add_comm] using add_product (flat rfl).1 (flat rfl).2 (cover v)
end FieldCode
