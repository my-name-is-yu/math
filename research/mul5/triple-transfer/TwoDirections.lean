import Std

namespace TripleTransfer

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Pointwise rewrite of two interdependent cancellations. The eight inputs
may themselves be affine functions on a Boolean cube of any dimension. -/
theorem two_direction_rewrite
    (a b c d e f g z α β γ δ η θ : Bool) :
    let u := a && b
    let v := c && d
    let p := u ^^ e
    let q := v ^^ f
    let q' := v ^^ g
    let s := (α && c) ^^ (β && d)
    let t := (γ && a) ^^ (δ && b)
    let t' := (η && a) ^^ (θ && b)
    let h := p && q
    let j := p && q'
    let k := (p ^^ s) && (q ^^ t)
    let l := (p ^^ z) && (q ^^ q' ^^ t')
    h ^^ k = (((α ^^ β) && v) ^^ ((γ ^^ δ) && u) ^^ (s && (f ^^ t)) ^^ (e && t)) ∧
    h ^^ j ^^ l = (((η ^^ θ) && u) ^^ (z && (f ^^ g ^^ t')) ^^ (e && t')) := by
  decide +revert

#print axioms two_direction_rewrite

end TripleTransfer
