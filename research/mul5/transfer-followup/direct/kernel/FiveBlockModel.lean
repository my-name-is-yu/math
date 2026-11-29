import BooleanShadows

namespace FiveBlock
open BooleanShadows
abbrev B := Fin 6 → F

/-- Coefficients are the squarefree monomials in the five-output
`transfer-gap/certificate.json`, in the original input and output order. -/
def H (i : Fin 5) (x : B) : F :=
  let a := x 0; let b := x 1; let c := x 2
  let d := x 3; let e := x 4; let f := x 5
  match i.val with
  | 0 => a*b
  | 1 => c*d
  | 2 => a*b + a*c + b*d + c*d
  | 3 => a*b + a*c + a*d + c*d + d*e + a*f
  | _ => a*b + b*c + b*d + c*d + c*e + b*f

def output (i : Fin 5) : Shadow B := (affines B).mkQ (H i)

def S : Submodule F (Shadow B) := Submodule.span F (Set.range output)

end FiveBlock
