import ClassesCorner41
import Mathlib.Data.List.Permutation
namespace PermanentMod.Frame41.Cert
open Equiv
/-- Computable forward and inverse arrays keep the finite certificates inside the kernel. -/
def mkPerm {k : ℕ} (p q : Fin k → Fin k)
    (l : ∀ i,q (p i)=i) (r : ∀ i,p (q i)=i) : Perm (Fin k) := ⟨p,q,l,r⟩

def word {k} (p : Perm (Fin k)) := List.ofFn fun i => (p i).val
theorem inject {k} {p q : Perm (Fin k)} (eq : word p=word q) : p=q := by
  apply Equiv.ext; intro i; apply Fin.ext; exact congrFun (List.ofFn_injective eq) i

theorem word_perm {k} (p : Perm (Fin k)) : (word p).Perm (List.range k) := by
  have z := p.ofFn_comp_perm Fin.val
  simpa [word,List.ofFn_eq_map] using z

theorem rename {k} {p q : Perm (Fin k)} (h : Reached p) (eq : word p=word q) : Reached q := inject eq ▸ h

theorem covered {k} (t : List {p : Perm (Fin k) // Reached p})
    (ok : (List.range k).permutations'.all (fun w => (t.map (fun p => word p.1)).contains w)=true)
    (τ : Perm (Fin k)) : Reached τ := by
  have hit := List.all_eq_true.mp ok (word τ) (List.mem_permutations'.mpr (word_perm τ))
  have mem : word τ ∈ t.map (fun p => word p.1) := by simpa using hit
  obtain ⟨p,_,eq⟩ := List.mem_map.mp mem
  exact rename p.2 eq
end PermanentMod.Frame41.Cert
