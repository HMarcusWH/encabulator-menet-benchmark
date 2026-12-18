import GraphLie

/-! Axiom audit for the characteristic-free extension (`GraphLie/AnyCharacteristic.lean`). -/

#print axioms GraphLie.isGeneralizedDerivation_conditions
#print axioms GraphLie.isGeneralizedDerivation_iff_isQuasiDerivation'
#print axioms GraphLie.isQuasiCentroid_of_isCommutingMap
#print axioms GraphLie.isCommutingMap_of_isCentroid
#print axioms GraphLie.isCommutingMap_iff'
#print axioms GraphLie.isCentroid_iff'
#print axioms GraphLie.isConnected_iff_small_centroid'
#print axioms GraphLie.isConnected_iff_standard_commuting'
#print axioms GraphLie.isQuasiCentroid_conditions'
#print axioms GraphLie.qcent_ne_comm_F2
#print axioms GraphLie.skewBider_rigidity_fails_F2

-- the generalized-derivation theorem is stated for an arbitrary `CommField`, so it applies to F₂:
example (D : GraphLie.LinMap GraphLie.K2 GraphLie.F2) :
    GraphLie.IsGeneralizedDerivation GraphLie.K2 D ↔ GraphLie.IsQuasiDerivation GraphLie.K2 D :=
  GraphLie.isGeneralizedDerivation_iff_isQuasiDerivation' D
