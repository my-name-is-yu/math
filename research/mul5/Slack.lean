import UnrestrictedBooleanMul.N4.Target

namespace UnrestrictedBooleanMul

/-- Specializing `Q` to the degree-at-most-two space bounds the high rank
plus the dimension of the output space modulo free affine functions. -/
theorem Circuit.quotientRank_add_outputRank_le {n k : Nat} (C : Circuit n k)
    (T Q : Submodule F₂ (ANF n)) (hA : affine n ≤ T)
    (hTQ : T ≤ Q) (hTW : T ≤ C.finalWire) :
    Module.finrank F₂ (C.finalWire.map Q.mkQ) +
      (Module.finrank F₂ T - Module.finrank F₂ (affine n)) ≤ k := by
  let f := Q.mkQ.domRestrict C.finalWire
  have hker : T.comap C.finalWire.subtype ≤ LinearMap.ker f := by
    rw [LinearMap.ker_domRestrict, Submodule.ker_mkQ]
    exact Submodule.comap_mono hTQ
  have hdim := Submodule.finrank_mono hker
  rw [(Submodule.comapSubtypeEquivOfLe hTW).finrank_eq] at hdim
  have hnullity := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at hnullity
  have hbound := N4.finalWire_finrank_le_affine_add C
  have hadim := Submodule.finrank_mono hA
  omega

end UnrestrictedBooleanMul

#print axioms UnrestrictedBooleanMul.Circuit.quotientRank_add_outputRank_le
