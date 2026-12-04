import ClassesReduction42
import ClassesHeight42
namespace PermanentMod.Cycle42
open Equiv Frame41
/-- All data are finite and stored as hexadecimal digits. 'arity' is one
less than the word length, so every lookup into Fin (arity+1) is total. -/
structure Sample where
  arity : ℕ
  fwd : ℕ
  inv : ℕ
  rowRanks : ℕ
  colRanks : ℕ
  witness : ℕ
  triple : ℕ
deriving Repr

namespace Sample
def array (s : Sample) (code : ℕ) (i : Fin (s.arity+1)) : Fin (s.arity+1) :=
  Fin.ofNat' _ (nibble code i)
def t (s : Sample) : Record := ⟨s.arity+1,s.fwd,s.rowRanks,s.colRanks,s.witness⟩
def u (s : Sample) (i : Fin 3) : Fin (s.arity+1) := Fin.ofNat' _ (nibble s.triple i)
def OK (s : Sample) : Prop :=
  (∀ i,s.array s.inv (s.array s.fwd i)=i) ∧ (∀ i,s.array s.fwd (s.array s.inv i)=i) ∧
  works s.t.template s.t.point (fun i=>(s.array s.fwd i).val) ∧
  StrictMono s.u ∧ ∀ i j, dec3 i<dec3 j ↔ s.array s.fwd (s.u i)<s.array s.fwd (s.u j)
instance (s : Sample) : Decidable s.OK := by unfold OK StrictMono; infer_instance
def perm (s : Sample) (h : s.OK) : Perm (Fin (s.arity+1)) :=
  Frame41.Cert.mkPerm (s.array s.fwd) (s.array s.inv) h.1 h.2.1
theorem compiled (s : Sample) (h : s.OK) : Compiled (s.perm h) :=
  compiled_template (τ:=s.perm h) ⟨s.u,h.2.2.2⟩ s.t.template s.t.point h.2.2.1
end Sample

structure Seed where
  k : ℕ
  pat : Perm (Fin k)
  valid : Compiled pat

def Seed.transpose (s : Seed) : Seed := ⟨s.k,s.pat.symm,compiled_transpose s.valid⟩
def Seed.reflect (s : Seed) : Seed := ⟨s.k,flip s.pat,compiled_reflect s.valid⟩
def Seed.transform : List Bool→Seed→Seed
  | [],s => s
  | false::l,s => Seed.transform l s.transpose
  | true::l,s => Seed.transform l s.reflect

def Solved (q : List ℕ) := ∀ {k : ℕ} (τ : Perm (Fin k)), Frame41.Cert.word τ=q → Compiled τ
theorem Seed.solved (s : Seed) : Solved (Frame41.Cert.word s.pat) := by
  intro k τ eq
  have len := congrArg List.length eq
  rcases s with ⟨d,p,good⟩; change _=Frame41.Cert.word p at eq
  simp only [Frame41.Cert.word,List.length_ofFn] at len; change k=d at len; subst d
  rw [Frame41.Cert.inject eq]; exact @good

structure Entry where
  word : List ℕ
  done : Solved word

def entry (s : Seed) (w : List ℕ) (ops : List Bool)
    (ok : Frame41.Cert.word (s.transform ops).pat=w) : Entry :=
  ⟨w,ok ▸ (s.transform ops).solved⟩

/-- Only listed words are accepted, irrespective of the separator values. -/
inductive Book where
  | leaf (e : Entry)
  | fork (pivot : ℕ) (left right : Book)

def pack : List ℕ→ℕ
  | [] => 0
  | i::w => i+16*pack w

def Book.lookup : Book→ℕ→Entry
  | .leaf e,_ => e
  | .fork n l r,x => if x<n then l.lookup x else r.lookup x
def Book.accept (b : Book) (q : List ℕ) := (b.lookup (pack q)).word == q
theorem Book.sound {b : Book} {q : List ℕ} (h : b.accept q=true) : Solved q :=
  (beq_iff_eq.mp h) ▸ (b.lookup (pack q)).done

/-- Traverse insertion of successively larger letters. A high branch never
has to be enumerated below its first monotone subsequence of length four. -/
def checkTree (b : Book) : ℕ→ℕ→List ℕ→Bool
  | 0,n,q => high q || (n<6 || b.accept q)
  | f+1,n,q => high q || ((n<6 || b.accept q) && (List.permutations'Aux n q).all (checkTree b f (n+1)))

private theorem insertion {p q : List ℕ} {n : ℕ} (h : q∈List.permutations'Aux n p) : p.Sublist q := by
  induction p generalizing q with
  | nil => simp
  | cons a l ih =>
    simp only [List.permutations'Aux,List.mem_cons,List.mem_map] at h
    rcases h with rfl|⟨w,hw,rfl⟩
    · exact List.Sublist.cons _ (.refl _)
    · exact (ih hw).cons_cons a

private theorem inherit_check (b : Book) {k : ℕ} (τ : Perm (Fin k)) (no : ¬HasDescent τ 4 ∧ ¬HasDescent (flip τ) 4)
    (roots : ∀ q ∈ (List.range 5).reverse.permutations', checkTree b 4 5 q=true)
    {n : ℕ} (lo : 5≤n) (hi : n≤9) {q : List ℕ} (mem : q∈(List.range n).reverse.permutations')
    (sub : q.Sublist (Frame41.Cert.word τ)) : checkTree b (9-n) n q=true := by
  induction n generalizing q with
  | zero => omega
  | succ n ih =>
    by_cases five : n+1=5
    · rw [five] at mem ⊢; exact roots q mem
    · simp only [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
        List.permutations',List.mem_flatMap] at mem
      obtain ⟨p,hp,hq⟩ := mem
      have sp := (insertion hq).trans sub
      have T := ih (by omega) (by omega) hp sp
      rw [show 9-n=(9-(n+1))+1 by omega] at T
      simp only [checkTree,Bool.or_eq_true,Bool.and_eq_true] at T
      rcases T with tall|ok
      · exact False.elim ((high_sub sp tall).elim no.1 no.2)
      · exact List.all_eq_true.mp ok.2 _ hq

theorem Book.interval (b : Book)
    (cover : ((List.range 5).reverse.permutations'.all (checkTree b 4 5))=true)
    {k : ℕ} (τ : Perm (Fin k)) (lo : 6≤k) (hi : k≤9)
    (no : ¬HasDescent τ 4 ∧ ¬HasDescent (flip τ) 4) : Compiled τ := by
  intro X inst v e d
  have T := inherit_check b τ no (List.all_eq_true.mp cover) (by omega : 5≤k) hi
    (List.mem_permutations'.mpr ((Frame41.Cert.word_perm τ).trans (List.reverse_perm _).symm)) (List.Sublist.refl _)
  have head {f n q} (ok : checkTree b f n q=true) : high q=true ∨ n<6 ∨ b.accept q=true := by
    cases f <;> simp only [checkTree,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok <;> tauto
  rcases head T with tall|small|found
  · exact False.elim ((high_sub (τ:=τ) (List.Sublist.refl _) tall).elim no.1 no.2)
  · omega
  · exact Book.sound found τ rfl d
end PermanentMod.Cycle42
