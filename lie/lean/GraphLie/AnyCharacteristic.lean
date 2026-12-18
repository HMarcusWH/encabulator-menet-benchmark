import GraphLie.CentroidAndGeneralized
import GraphLie.Biderivations

/-!
# The Leger–Luks tower of `n_G` in every characteristic (extension)

This file extends Menet's `GraphLie` library (arXiv:2612.26226, ancillary `anc/lean/`).
In `CentroidAndGeneralized.lean` the results on `GDer`, `QCent`, `Comm`, `Cent` and the
connectivity equivalences are proved under `FieldNotTwo K`. Here we show:

1. `GDer(n_G) = QDer(n_G)` over **every** field (`isGeneralizedDerivation_iff_isQuasiDerivation'`).
   The two tests that force `C(E_K) ⊆ V_K^iso` and `A ∈ Inc_K(V, ≼_G)` never see the second
   witness map, so the Leger–Luks decomposition (which needs `1/2`) is not needed.
2. `Comm(n_G)`, `Cent(n_G)` have the same block characterization over every field
   (`isCommutingMap_iff'`, `isCentroid_iff'`), hence both connectivity theorems hold over every
   field (`isConnected_iff_small_centroid'`, `isConnected_iff_standard_commuting'`).
3. The hypothesis `FieldNotTwo` cannot be dropped from `isCommutingMap_iff_isQuasiCentroid`,
   `isQuasiCentroid_iff` or `skewBider_derived_iff_antichain`: explicit counterexamples over `F₂`
   on `K₂` and `K₁` (`qcent_ne_comm_F2`, `skewBider_rigidity_fails_F2`).
4. Over every field, a quasicentroid satisfies `C(E_K) ⊆ V_K^iso`, `A_{w,u} = 0` whenever `w`
   has a neighbour other than `u`, `2·A_{w,u} = 0` for adjacent `w, u`, and `A_{u,u} = A_{v,v}`
   on edges (`isQuasiCentroid_conditions'`). In characteristic 2 the entries `A_{w,u}` with
   `N(w) = {u}` are unconstrained, which is exactly the gap between `QCent` and `Comm`.
-/

namespace GraphLie

section AnyCharacteristic

variable {n : Nat} {K : Type u} [CommField K] {G : SimpleGraph n}

/-! ## 1. Generalized derivations -/

/-- The two necessary conditions for a quasiderivation already hold for every generalized
derivation, over any field: only the first map `D` is ever tested. -/
theorem isGeneralizedDerivation_conditions {D : LinMap G K} (h : IsGeneralizedDerivation G D) :
    (∀ w : Fin n, ∀ e : Edge G, ¬ G.IsIsolated w → D.matC w e = 0) ∧
      InVicinalInc G D.matA := by
  rcases h with ⟨D', D'', hD''⟩
  have hC : ∀ w : Fin n, ∀ e : Edge G, ¬ G.IsIsolated w → D.matC w e = 0 := by
    intro w e hnotiso
    have hv_ex : ∃ v, G.adj w v :=
      Classical.byContradiction fun hno => hnotiso fun v hwv => hno ⟨v, hwv⟩
    rcases hv_ex with ⟨v, hwv⟩
    let e0 := Edge.mkOfAdj hwv
    have h1 := congrArg (fun z => z.edge e0)
      (hD'' (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis v))
    rw [GraphLieAlg.bracket_edgeBasis_left, D''.map_zero,
        GraphLieAlg.bracket_edgeBasis_left] at h1
    simp only [GraphLieAlg.zero_edge, GraphLieAlg.add_edge, CommField.add_zero,
      GraphLieAlg.bracket_edge, GraphLieAlg.vertBasis, kronecker] at h1
    unfold e0 Edge.mkOfAdj at h1
    have hvw : v ≠ w := (G.ne_of_adj hwv).symm
    by_cases hlt : w < v
    · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, hvw, ↓reduceIte,
        CommField.mul_one, CommField.mul_zero, CommField.sub_eq_add_neg,
        CommField.neg_zero, CommField.add_zero] at h1
      exact h1.symm
    · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, hvw, ↓reduceIte,
        CommField.mul_one, CommField.mul_zero, CommField.sub_eq_add_neg,
        CommField.zero_add] at h1
      exact (CommField.neg_eq_zero_iff _).mp h1.symm
  have hA : InVicinalInc G D.matA := by
    intro w u hnot
    have hv_ex : ∃ v, G.adj w v ∧ ¬ G.adj u v ∧ v ≠ u :=
      Classical.byContradiction fun hno => hnot fun v hwv =>
        Classical.byContradiction fun hnt =>
          hno ⟨v, hwv, fun h => hnt (Or.inl h), fun h => hnt (Or.inr h)⟩
    rcases hv_ex with ⟨v, hwv, hnuv, hvu⟩
    let e := Edge.mkOfAdj hwv
    have h1 := congrArg (fun z => z.edge e)
      (hD'' (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v))
    rw [GraphLieAlg.bracket_vertBasis_of_not_adj hnuv, D''.map_zero] at h1
    simp only [GraphLieAlg.zero_edge, GraphLieAlg.add_edge, GraphLieAlg.bracket_edge] at h1
    have hu_ne_w : u ≠ w := fun h => hnuv (h ▸ hwv)
    have hu_ne_v : u ≠ v := hvu.symm
    have hu_ne_eu : u ≠ e.u := by
      unfold e Edge.mkOfAdj; by_cases hlt : w < v <;> simp [hlt, Edge.u, hu_ne_w, hu_ne_v]
    have hu_ne_ev : u ≠ e.v := by
      unfold e Edge.mkOfAdj; by_cases hlt : w < v <;> simp [hlt, Edge.v, hu_ne_w, hu_ne_v]
    simp only [GraphLieAlg.vertBasis, kronecker, hu_ne_eu, hu_ne_ev, ↓reduceIte,
      CommField.zero_mul, CommField.sub_self, CommField.add_zero] at h1
    unfold e Edge.mkOfAdj at h1
    have hvw : v ≠ w := (G.ne_of_adj hwv).symm
    by_cases hlt : w < v
    · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, hvw, ↓reduceIte,
        CommField.mul_one, CommField.mul_zero, CommField.sub_eq_add_neg,
        CommField.neg_zero, CommField.add_zero] at h1
      exact h1.symm
    · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, hvw, ↓reduceIte,
        CommField.mul_one, CommField.mul_zero, CommField.sub_eq_add_neg,
        CommField.zero_add] at h1
      exact (CommField.neg_eq_zero_iff _).mp h1.symm
  exact ⟨hC, hA⟩

/-- **`GDer(n_G) = QDer(n_G)` over every field, including characteristic 2.** -/
theorem isGeneralizedDerivation_iff_isQuasiDerivation' (D : LinMap G K) :
    IsGeneralizedDerivation G D ↔ IsQuasiDerivation G D := by
  constructor
  · intro h
    exact (isQuasiDerivation_iff D).mpr (isGeneralizedDerivation_conditions h)
  · rintro ⟨D', hD'⟩
    exact ⟨D, D', hD'⟩

/-! ## 2. Commuting maps and the centroid -/

/-- `Comm(n_G) ⊆ QCent(n_G)` over every field (polarization needs no division). -/
theorem isQuasiCentroid_of_isCommutingMap {ψ : LinMap G K} (hcomm : IsCommutingMap G ψ) :
    IsQuasiCentroid G ψ := by
  intro x y
  have h := hcomm (x + y)
  rw [ψ.map_add, GraphLieAlg.bracket_add_left, GraphLieAlg.bracket_add_right,
      GraphLieAlg.bracket_add_right, hcomm x, hcomm y] at h
  ext e
  · rfl
  · have he := congrArg (fun z => z.edge e) h
    simp only [GraphLieAlg.add_edge, GraphLieAlg.zero_edge, CommField.zero_add,
      CommField.add_zero] at he
    have hanti := congrArg (fun z => z.edge e) (GraphLieAlg.bracket_antisymm (ψ.toFun y) x)
    simp only [GraphLieAlg.neg_edge] at hanti
    rw [hanti] at he
    exact CommField.eq_of_sub_eq_zero (by rw [CommField.sub_eq_add_neg]; exact he)

/-- Every element of the centroid is a commuting map, over every field. -/
theorem isCommutingMap_of_isCentroid {φ : LinMap G K} (hcent : IsCentroid G φ) :
    IsCommutingMap G φ := by
  intro x
  have h := (hcent x x).1
  rw [GraphLieAlg.bracket_self, φ.map_zero] at h
  exact h.symm

/-- **Complete characterization of `Comm(n_G)` over every field.** Same blocks as in
characteristic `≠ 2`: `C(E_K) ⊆ V_K^iso`, off-diagonal `A_{w,u} = 0` for non-isolated `w`,
and `A` constant on each edge. -/
theorem isCommutingMap_iff' (ψ : LinMap G K) :
    IsCommutingMap G ψ ↔
      (∀ w : Fin n, ∀ e : Edge G, ¬ G.IsIsolated w → ψ.matC w e = 0) ∧
      (∀ w u : Fin n, ¬ G.IsIsolated w → w ≠ u → ψ.matA w u = 0) ∧
      (∀ u v : Fin n, G.adj u v → ψ.matA u u = ψ.matA v v) := by
  constructor
  · intro hcomm
    have hq := isQuasiCentroid_of_isCommutingMap hcomm
    have hC : ∀ w : Fin n, ∀ e : Edge G, ¬ G.IsIsolated w → ψ.matC w e = 0 := by
      intro w e hnotiso
      have hv_ex : ∃ v, G.adj w v :=
        Classical.byContradiction fun hno => hnotiso fun v hwv => hno ⟨v, hwv⟩
      rcases hv_ex with ⟨v, hwv⟩
      let e0 := Edge.mkOfAdj hwv
      have h1 := congrArg (fun z => z.edge e0)
        (hq (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis v))
      rw [GraphLieAlg.bracket_edgeBasis_left] at h1
      simp only [GraphLieAlg.zero_edge, GraphLieAlg.bracket_edge, GraphLieAlg.vertBasis,
        kronecker] at h1
      unfold e0 Edge.mkOfAdj at h1
      have hvw : v ≠ w := (G.ne_of_adj hwv).symm
      by_cases hlt : w < v
      · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, hvw, ↓reduceIte,
          CommField.mul_one, CommField.mul_zero, CommField.sub_eq_add_neg,
          CommField.neg_zero, CommField.add_zero] at h1
        exact h1
      · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, hvw, ↓reduceIte,
          CommField.mul_one, CommField.mul_zero, CommField.sub_eq_add_neg,
          CommField.zero_add] at h1
        exact (CommField.neg_eq_zero_iff _).mp h1
    have hA_off : ∀ w u : Fin n, ¬ G.IsIsolated w → w ≠ u → ψ.matA w u = 0 := by
      intro w u hnotiso hwu
      have hv_ex : ∃ v, G.adj w v :=
        Classical.byContradiction fun hno => hnotiso fun v hwv => hno ⟨v, hwv⟩
      rcases hv_ex with ⟨v, hwv⟩
      let e := Edge.mkOfAdj hwv
      by_cases huv : u = v
      · -- `u = v`: here characteristic 2 would allow freedom in `QCent`, but not in `Comm`.
        subst huv
        have h1 := congrArg (fun z => z.edge e) (hcomm (GraphLieAlg.vertBasis u))
        simp only [GraphLieAlg.zero_edge, GraphLieAlg.bracket_edge, GraphLieAlg.vertBasis,
          kronecker] at h1
        unfold e Edge.mkOfAdj at h1
        have huw : u ≠ w := hwu.symm
        by_cases hlt : w < u
        · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, huw, ↓reduceIte,
            CommField.mul_one, CommField.mul_zero, CommField.sub_eq_add_neg,
            CommField.neg_zero, CommField.add_zero] at h1
          exact h1
        · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, huw, ↓reduceIte,
            CommField.mul_one, CommField.mul_zero, CommField.sub_eq_add_neg,
            CommField.zero_add] at h1
          exact (CommField.neg_eq_zero_iff _).mp h1
      · have h1 := congrArg (fun z => z.edge e)
          (hq (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v))
        simp only [GraphLieAlg.bracket_edge, GraphLieAlg.vertBasis, kronecker] at h1
        have hu_ne_eu : u ≠ e.u := by
          unfold e Edge.mkOfAdj; by_cases hlt : w < v <;> simp [hlt, Edge.u, hwu.symm, huv]
        have hu_ne_ev : u ≠ e.v := by
          unfold e Edge.mkOfAdj; by_cases hlt : w < v <;> simp [hlt, Edge.v, hwu.symm, huv]
        simp only [hu_ne_eu, hu_ne_ev, ↓reduceIte, CommField.zero_mul, CommField.sub_self] at h1
        unfold e Edge.mkOfAdj at h1
        have hvw : v ≠ w := (G.ne_of_adj hwv).symm
        by_cases hlt : w < v
        · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, hvw, ↓reduceIte,
            CommField.mul_one, CommField.mul_zero, CommField.sub_eq_add_neg,
            CommField.neg_zero, CommField.add_zero] at h1
          exact h1
        · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, hvw, ↓reduceIte,
            CommField.mul_one, CommField.mul_zero, CommField.sub_eq_add_neg,
            CommField.zero_add] at h1
          exact (CommField.neg_eq_zero_iff _).mp h1
    have hA_diag : ∀ u v : Fin n, G.adj u v → ψ.matA u u = ψ.matA v v := by
      intro u v huv
      let e := Edge.mkOfAdj huv
      have h1 := congrArg (fun z => z.edge e)
        (hq (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v))
      simp only [GraphLieAlg.bracket_edge, GraphLieAlg.vertBasis, kronecker] at h1
      unfold e Edge.mkOfAdj at h1
      have huv_ne : u ≠ v := G.ne_of_adj huv
      have hvu_ne : v ≠ u := huv_ne.symm
      by_cases hlt : u < v
      · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, huv_ne, hvu_ne, ↓reduceIte,
          CommField.mul_one, CommField.mul_zero, CommField.one_mul, CommField.zero_mul,
          CommField.sub_eq_add_neg, CommField.neg_zero, CommField.add_zero] at h1
        exact h1
      · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, huv_ne, hvu_ne, ↓reduceIte,
          CommField.mul_one, CommField.mul_zero, CommField.one_mul, CommField.zero_mul,
          CommField.sub_eq_add_neg, CommField.zero_add] at h1
        have := congrArg (- ·) h1
        rw [CommField.neg_neg, CommField.neg_neg] at this
        exact this
    exact ⟨hC, hA_off, hA_diag⟩
  · rintro ⟨hC, hA_off, hA_diag⟩ x
    have hvert : ∀ (z : GraphLieAlg G K) (w : Fin n), ¬ G.IsIsolated w →
        (ψ.toFun z).vert w = ψ.matA w w * z.vert w := by
      intro z w hnotiso
      rw [ψ.apply_vert]
      have hc : edgeSum (fun e => ψ.matC w e * z.edge e) = 0 := by
        rw [edgeSum_congr (g := fun _ => 0) (fun e => by rw [hC w e hnotiso, CommField.zero_mul])]
        exact edgeSum_zero
      rw [hc, CommField.add_zero]
      have ha : finSum (fun u => ψ.matA w u * z.vert u) =
          finSum (fun u => if u = w then ψ.matA w u * z.vert u else 0) := by
        apply finSum_congr; intro u
        by_cases hu : u = w
        · simp [hu]
        · simp only [hu, ↓reduceIte]
          rw [hA_off w u hnotiso (fun h => hu h.symm), CommField.zero_mul]
      rw [ha]
      exact finSum_ite_eq w (fun u => ψ.matA w u * z.vert u)
    ext e
    · rfl
    · simp only [GraphLieAlg.bracket_edge, GraphLieAlg.zero_edge]
      have hu_ni : ¬ G.IsIsolated e.u := fun h => h e.v e.adj
      have hv_ni : ¬ G.IsIsolated e.v := fun h => h e.u (G.symm e.adj)
      rw [hvert x e.u hu_ni, hvert x e.v hv_ni, hA_diag e.u e.v e.adj,
        CommField.mul_assoc, CommField.mul_assoc,
        CommField.mul_comm (x.vert e.u) (x.vert e.v), CommField.sub_self]

/-- **Complete characterization of `Cent(n_G)` over every field** (same statement as
`isCentroid_iff`, without `FieldNotTwo`). -/
theorem isCentroid_iff' (φ : LinMap G K) :
    IsCentroid G φ ↔
      (∀ w : Fin n, ∀ e : Edge G, φ.matC w e = 0) ∧
      (∀ w u : Fin n, ¬ G.IsIsolated w → w ≠ u → φ.matA w u = 0) ∧
      (∀ u v : Fin n, G.adj u v → φ.matA u u = φ.matA v v) ∧
      (∀ e' e : Edge G, φ.matF e' e = if e' = e then φ.matA e.u e.u else 0) := by
  constructor
  · intro hcent
    rcases (isCommutingMap_iff' φ).mp (isCommutingMap_of_isCentroid hcent) with
      ⟨_, hA_off, hA_diag⟩
    have hC : ∀ w : Fin n, ∀ e : Edge G, φ.matC w e = 0 := by
      intro w e
      have h1 := congrArg (fun z => z.vert w)
        (hcent (GraphLieAlg.vertBasis e.u) (GraphLieAlg.vertBasis e.v)).1
      rw [GraphLieAlg.bracket_vertBasis_edge e] at h1
      exact h1
    have hF : ∀ e' e : Edge G, φ.matF e' e = if e' = e then φ.matA e.u e.u else 0 := by
      intro e' e
      have h1 := congrArg (fun z => z.edge e')
        (hcent (GraphLieAlg.vertBasis e.u) (GraphLieAlg.vertBasis e.v)).1
      rw [GraphLieAlg.bracket_vertBasis_edge e] at h1
      simp only [GraphLieAlg.bracket_edge] at h1
      change (φ.toFun (GraphLieAlg.edgeBasis e)).edge e' = _
      rw [h1]
      change φ.matA e'.u e.u * kronecker e.v e'.v - φ.matA e'.v e.u * kronecker e.v e'.u = _
      by_cases he : e' = e
      · subst he
        have hne : e'.v ≠ e'.u := e'.ne.symm
        simp only [kronecker, hne, ↓reduceIte, CommField.mul_one, CommField.mul_zero,
          CommField.sub_eq_add_neg, CommField.neg_zero, CommField.add_zero]
      · simp only [he, ↓reduceIte]
        have hu_ni : ¬ G.IsIsolated e'.u := fun h => h e'.v e'.adj
        have hv_ni : ¬ G.IsIsolated e'.v := fun h => h e'.u (G.symm e'.adj)
        have t1 : φ.matA e'.u e.u * kronecker e.v e'.v = 0 := by
          by_cases hv : e.v = e'.v
          · have hu : e'.u ≠ e.u := fun h => he (Subtype.ext (Prod.ext h hv.symm))
            rw [hA_off e'.u e.u hu_ni hu, CommField.zero_mul]
          · simp [kronecker, hv, CommField.mul_zero]
        have t2 : φ.matA e'.v e.u * kronecker e.v e'.u = 0 := by
          by_cases hv : e.v = e'.u
          · have hu : e'.v ≠ e.u := by
              intro h
              have hlt1 : e.u < e.v := e.lt
              have hlt2 : e'.u < e'.v := e'.lt
              rw [hv, ← h] at hlt1
              exact Nat.lt_asymm hlt1 hlt2
            rw [hA_off e'.v e.u hv_ni hu, CommField.zero_mul]
          · simp [kronecker, hv, CommField.mul_zero]
        rw [t1, t2, CommField.sub_self]
    exact ⟨hC, hA_off, hA_diag, hF⟩
  · rintro ⟨hC, hA_off, hA_diag, hF⟩
    have hq : IsQuasiCentroid G φ := isQuasiCentroid_of_isCommutingMap
      ((isCommutingMap_iff' φ).mpr ⟨fun w e _ => hC w e, hA_off, hA_diag⟩)
    intro x y
    have hfirst : φ.toFun (GraphLieAlg.bracket x y) = GraphLieAlg.bracket (φ.toFun x) y := by
      ext w
      · rw [φ.apply_vert]
        simp only [GraphLieAlg.bracket_vert]
        have h1 : finSum (fun u : Fin n => φ.matA w u * (0 : K)) = 0 := by
          rw [finSum_congr (g := fun _ => 0) (fun _ => CommField.mul_zero _)]
          exact finSum_zero
        have h2 : edgeSum (fun e => φ.matC w e * (GraphLieAlg.bracket x y).edge e) = 0 := by
          rw [edgeSum_congr (g := fun _ => 0) (fun e => by rw [hC w e, CommField.zero_mul])]
          exact edgeSum_zero
        rw [h1, h2, CommField.zero_add]
      · rw [φ.apply_edge]
        simp only [GraphLieAlg.bracket_vert]
        have h1 : finSum (fun u : Fin n => φ.matB w u * (0 : K)) = 0 := by
          rw [finSum_congr (g := fun _ => 0) (fun _ => CommField.mul_zero _)]
          exact finSum_zero
        rw [h1, CommField.zero_add]
        have h2 : edgeSum (fun e => φ.matF w e * (GraphLieAlg.bracket x y).edge e) =
            φ.matA w.u w.u * (GraphLieAlg.bracket x y).edge w := by
          have hc : ∀ e : Edge G, φ.matF w e * (GraphLieAlg.bracket x y).edge e =
              if e = w then φ.matA w.u w.u * (GraphLieAlg.bracket x y).edge e else 0 := by
            intro e
            rw [hF w e]
            by_cases he : e = w
            · subst he; simp
            · have he' : w ≠ e := fun h => he h.symm
              simp [he, he', CommField.zero_mul]
          rw [edgeSum_congr hc]
          exact edgeSum_ite_eq w _
        rw [h2]
        simp only [GraphLieAlg.bracket_edge]
        have hvert : ∀ (u : Fin n), ¬ G.IsIsolated u →
            (φ.toFun x).vert u = φ.matA u u * x.vert u := by
          intro u hni
          rw [φ.apply_vert]
          have hc : edgeSum (fun e => φ.matC u e * x.edge e) = 0 := by
            rw [edgeSum_congr (g := fun _ => 0) (fun e => by rw [hC u e, CommField.zero_mul])]
            exact edgeSum_zero
          rw [hc, CommField.add_zero]
          have ha : finSum (fun i => φ.matA u i * x.vert i) =
              finSum (fun i => if i = u then φ.matA u i * x.vert i else 0) := by
            apply finSum_congr; intro i
            by_cases hi : i = u
            · simp [hi]
            · simp only [hi, ↓reduceIte]
              rw [hA_off u i hni (fun h => hi h.symm), CommField.zero_mul]
          rw [ha]
          exact finSum_ite_eq u (fun i => φ.matA u i * x.vert i)
        have hu_ni : ¬ G.IsIsolated w.u := fun h => h w.v w.adj
        have hv_ni : ¬ G.IsIsolated w.v := fun h => h w.u (G.symm w.adj)
        rw [hvert w.u hu_ni, hvert w.v hv_ni, ← hA_diag w.u w.v w.adj]
        rw [CommField.sub_eq_add_neg, CommField.sub_eq_add_neg,
            CommField.left_distrib, CommField.mul_neg, CommField.mul_assoc,
            CommField.mul_assoc]
    exact ⟨hfirst, hfirst.trans (hq x y)⟩

/-! ## 3. Connectivity theorems over every field -/

/-- **Connectivity–small centroid**, over every field. -/
theorem isConnected_iff_small_centroid' (u0 : Fin n) (hnoiso : ∀ u : Fin n, ¬ G.IsIsolated u) :
    G.IsConnected ↔
      ∀ φ : LinMap G K, IsCentroid G φ →
        ∃ c : K,
          (∀ w u : Fin n, φ.matA w u = c * kronecker w u) ∧
          (∀ e' e : Edge G, φ.matF e' e = if e' = e then c else 0) := by
  constructor
  · intro hconn φ hcent
    rcases (isCentroid_iff' φ).mp hcent with ⟨_, hA_off, hA_diag, hF⟩
    refine ⟨φ.matA u0 u0, ?_, ?_⟩
    · intro w u
      by_cases hwu : w = u
      · subst hwu
        simp only [kronecker, ↓reduceIte, CommField.mul_one]
        exact (eq_of_reachable hA_diag (hconn u0 w)).symm
      · simp only [kronecker, hwu, ↓reduceIte, CommField.mul_zero]
        exact hA_off w u (hnoiso w) hwu
    · intro e' e
      rw [hF e' e]
      by_cases he : e' = e
      · subst he
        simp only [↓reduceIte]
        exact (eq_of_reachable hA_diag (hconn u0 e'.u)).symm
      · simp [he]
  · intro hsmall u v
    refine Classical.byContradiction fun hnotreach => ?_
    let comp_u (w : Fin n) : K :=
      @ite K (G.Reachable u w) (Classical.propDecidable _) 1 0
    let A : Fin n → Fin n → K := fun w x => comp_u w * kronecker w x
    let F : Edge G → Edge G → K := fun e' e => if e' = e then comp_u e.u else 0
    let φ : LinMap G K := LinMap.ofBlocks A (fun _ _ => 0) (fun _ _ => 0) F
    have hφ_cent : IsCentroid G φ := by
      rw [isCentroid_iff']
      refine ⟨fun w e => LinMap.matC_ofBlocks _ _ _ _ w e, ?_, ?_, ?_⟩
      · intro w x _ hwx
        rw [LinMap.matA_ofBlocks]
        simp [A, kronecker, hwx, CommField.mul_zero]
      · intro a b hab
        rw [LinMap.matA_ofBlocks, LinMap.matA_ofBlocks]
        simp only [A, kronecker, ↓reduceIte, CommField.mul_one, comp_u]
        have hiff : G.Reachable u a ↔ G.Reachable u b :=
          ⟨fun h => G.reachable_trans h
              (SimpleGraph.Reachable.step hab (SimpleGraph.Reachable.refl b)),
           fun h => G.reachable_trans h
              (SimpleGraph.Reachable.step (G.symm hab) (SimpleGraph.Reachable.refl a))⟩
        by_cases ha : G.Reachable u a
        · have hb : G.Reachable u b := hiff.mp ha
          simp [ha, hb]
        · have hb : ¬ G.Reachable u b := fun h => ha (hiff.mpr h)
          simp [ha, hb]
      · intro e' e
        rw [LinMap.matF_ofBlocks, LinMap.matA_ofBlocks]
        simp [A, F, kronecker, CommField.mul_one]
    rcases hsmall φ hφ_cent with ⟨c, hcA, _⟩
    have hu_eq := hcA u u
    have hv_eq := hcA v v
    rw [LinMap.matA_ofBlocks] at hu_eq hv_eq
    simp only [A, kronecker, ↓reduceIte, CommField.mul_one, comp_u] at hu_eq hv_eq
    have hu1 : (1 : K) = c := by
      have hr : G.Reachable u u := SimpleGraph.Reachable.refl u
      simp only [hr, ↓reduceIte] at hu_eq
      exact hu_eq
    have hv0 : (0 : K) = c := by
      simp only [hnotreach, ↓reduceIte] at hv_eq
      exact hv_eq
    exact CommField.one_ne_zero (hu1.trans hv0.symm)

/-- **Connectivity–standard linear commuting maps**, over every field. -/
theorem isConnected_iff_standard_commuting' (u0 : Fin n)
    (hnoiso : ∀ u : Fin n, ¬ G.IsIsolated u) :
    G.IsConnected ↔
      ∀ ψ : LinMap G K, IsCommutingMap G ψ →
        ∃ c : K, ∀ x : GraphLieAlg G K,
          GraphLieAlg.IsCentral (ψ.toFun x + -(GraphLieAlg.smul c x)) := by
  constructor
  · intro hconn ψ hcomm
    rcases (isCommutingMap_iff' ψ).mp hcomm with ⟨hC, hA_off, hA_diag⟩
    refine ⟨ψ.matA u0 u0, fun x => ?_⟩
    rw [GraphLieAlg.isCentral_iff]
    intro w _
    simp only [GraphLieAlg.add_vert, GraphLieAlg.neg_vert, GraphLieAlg.smul_vert]
    rw [ψ.apply_vert]
    have hc : edgeSum (fun e => ψ.matC w e * x.edge e) = 0 := by
      rw [edgeSum_congr (g := fun _ => 0)
        (fun e => by rw [hC w e (hnoiso w), CommField.zero_mul])]
      exact edgeSum_zero
    rw [hc, CommField.add_zero]
    have ha : finSum (fun u => ψ.matA w u * x.vert u) = ψ.matA w w * x.vert w := by
      have hcongr : ∀ u : Fin n, ψ.matA w u * x.vert u =
          if u = w then ψ.matA w u * x.vert u else 0 := by
        intro u
        by_cases hu : u = w
        · simp [hu]
        · simp only [hu, ↓reduceIte]
          rw [hA_off w u (hnoiso w) (fun h => hu h.symm), CommField.zero_mul]
      rw [finSum_congr hcongr]
      exact finSum_ite_eq w (fun u => ψ.matA w u * x.vert u)
    rw [ha, ← eq_of_reachable hA_diag (hconn u0 w), CommField.add_neg_cancel]
  · intro hstd
    rw [isConnected_iff_small_centroid' (K := K) u0 hnoiso]
    intro φ hcent
    rcases hstd φ (isCommutingMap_of_isCentroid hcent) with ⟨c, hc⟩
    rcases (isCentroid_iff' φ).mp hcent with ⟨_, _, _, hF⟩
    refine ⟨c, ?_, ?_⟩
    · intro w u
      have hcw := (GraphLieAlg.isCentral_iff _).mp (hc (GraphLieAlg.vertBasis u)) w (hnoiso w)
      simp only [GraphLieAlg.add_vert, GraphLieAlg.neg_vert, GraphLieAlg.smul_vert,
        GraphLieAlg.vertBasis] at hcw
      have heq : φ.matA w u = c * kronecker u w :=
        CommField.eq_of_sub_eq_zero (by rw [CommField.sub_eq_add_neg]; exact hcw)
      have hsymm : kronecker (K := K) u w = kronecker (K := K) w u := by
        unfold kronecker
        by_cases h : u = w
        · subst h; simp
        · have h' : w ≠ u := fun he => h he.symm
          simp [h, h']
      rw [hsymm] at heq
      exact heq
    · intro e' e
      rw [hF e' e]
      have hce := (GraphLieAlg.isCentral_iff (K := K) _).mp
        (hc (GraphLieAlg.vertBasis (G := G) (K := K) e.u)) e.u (hnoiso e.u)
      simp only [GraphLieAlg.add_vert, GraphLieAlg.neg_vert, GraphLieAlg.smul_vert,
        GraphLieAlg.vertBasis, kronecker, ↓reduceIte, CommField.mul_one] at hce
      have heq : φ.matA e.u e.u = c :=
        CommField.eq_of_sub_eq_zero (by rw [CommField.sub_eq_add_neg]; exact hce)
      rw [heq]

/-! ## 4. Quasicentroid conditions in arbitrary characteristic -/

/-- Necessary conditions for `φ ∈ QCent(n_G)` over every field. In characteristic `≠ 2`
the third condition forces `A_{w,u} = 0` for adjacent `w, u`; in characteristic 2 it is
vacuous, and an entry `A_{w,u}` with `N(w) = {u}` is left free. -/
theorem isQuasiCentroid_conditions' {φ : LinMap G K} (hq : IsQuasiCentroid G φ) :
    (∀ w u v : Fin n, G.adj w v → v ≠ u → w ≠ u → φ.matA w u = 0) ∧
    (∀ w u : Fin n, G.adj w u → φ.matA w u + φ.matA w u = 0) := by
  constructor
  · intro w u v hwv huv hwu
    let e := Edge.mkOfAdj hwv
    have h1 := congrArg (fun z => z.edge e)
      (hq (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v))
    simp only [GraphLieAlg.bracket_edge, GraphLieAlg.vertBasis, kronecker] at h1
    have hu_ne_eu : u ≠ e.u := by
      unfold e Edge.mkOfAdj; by_cases hlt : w < v <;> simp [hlt, Edge.u, hwu.symm, huv.symm]
    have hu_ne_ev : u ≠ e.v := by
      unfold e Edge.mkOfAdj; by_cases hlt : w < v <;> simp [hlt, Edge.v, hwu.symm, huv.symm]
    simp only [hu_ne_eu, hu_ne_ev, ↓reduceIte, CommField.zero_mul, CommField.sub_self] at h1
    unfold e Edge.mkOfAdj at h1
    have hvw : v ≠ w := (G.ne_of_adj hwv).symm
    by_cases hlt : w < v
    · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, hvw, ↓reduceIte,
        CommField.mul_one, CommField.mul_zero, CommField.sub_eq_add_neg,
        CommField.neg_zero, CommField.add_zero] at h1
      exact h1
    · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, hvw, ↓reduceIte,
        CommField.mul_one, CommField.mul_zero, CommField.sub_eq_add_neg,
        CommField.zero_add] at h1
      exact (CommField.neg_eq_zero_iff _).mp h1
  · intro w u hwu
    let e := Edge.mkOfAdj hwu
    have h1 := congrArg (fun z => z.edge e)
      (hq (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis u))
    simp only [GraphLieAlg.bracket_edge, GraphLieAlg.vertBasis, kronecker] at h1
    unfold e Edge.mkOfAdj at h1
    have huw : u ≠ w := (G.ne_of_adj hwu).symm
    by_cases hlt : w < u
    · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, huw, ↓reduceIte,
        CommField.mul_one, CommField.mul_zero, CommField.one_mul, CommField.zero_mul,
        CommField.sub_eq_add_neg, CommField.neg_zero, CommField.add_zero,
        CommField.zero_add] at h1
      have h2 : φ.matA w u = -φ.matA w u := h1
      have h3 := congrArg (· + φ.matA w u) h2
      rw [CommField.neg_add_cancel] at h3
      exact h3
    · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, huw, ↓reduceIte,
        CommField.mul_one, CommField.mul_zero, CommField.one_mul, CommField.zero_mul,
        CommField.sub_eq_add_neg, CommField.neg_zero, CommField.add_zero,
        CommField.zero_add] at h1
      have h2 : -φ.matA w u = φ.matA w u := h1
      have h3 := congrArg (· + φ.matA w u) h2
      rw [CommField.neg_add_cancel] at h3
      exact h3.symm

end AnyCharacteristic

/-! ## 5. The field with two elements and explicit counterexamples -/

/-- The field `F₂`. -/
inductive F2 : Type
  | zero
  | one
  deriving DecidableEq

namespace F2

def add : F2 → F2 → F2
  | zero, a => a
  | one, zero => one
  | one, one => zero

def mul : F2 → F2 → F2
  | one, one => one
  | _, _ => zero

instance : CommField F2 where
  add := add
  neg := id
  sub := add
  mul := mul
  zero := zero
  one := one
  inv := id
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  neg_add_cancel := by intro a; cases a <;> rfl
  sub_eq_add_neg := by intro a b; cases a <;> cases b <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  right_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_ne_zero := by intro h; cases h
  mul_inv_cancel := by
    intro a ha
    cases a
    · exact absurd rfl ha
    · rfl

/-- In `F₂`, `1 + 1 = 0`: it is not a `FieldNotTwo`. -/
theorem one_add_one : (1 : F2) + 1 = 0 := rfl

end F2

/-- The complete graph `K₂` (one edge). -/
def K2 : SimpleGraph 2 where
  adj u v := u ≠ v
  symm h := fun e => h e.symm
  loopless _ h := h rfl
  decAdj := fun _ _ => inferInstance

/-- The graph `K₁` (one vertex, no edges). -/
def K1 : SimpleGraph 1 where
  adj _ _ := False
  symm h := h
  loopless _ h := h
  decAdj := fun _ _ => inferInstance

private theorem K2_edge (e : Edge K2) : e.u = 0 ∧ e.v = 1 := by
  have key : ∀ a b : Fin 2, a < b → a = 0 ∧ b = 1 := by decide
  exact key e.u e.v e.lt

/-- The map `v₀ ↦ v₁`, everything else `↦ 0`, on `n_{K₂}` over `F₂`
(`A_{1,0} = 1`; vertex `1` is a leaf whose only neighbour is `0`). -/
def leafShift : LinMap K2 F2 where
  toFun x := ⟨fun i => if i = 1 then x.vert 0 else 0, fun _ => 0⟩
  map_add x y := by
    ext i
    · by_cases h : i = 1 <;> simp [h, GraphLieAlg.add_vert] <;> rfl
    · rfl
  map_smul c x := by
    ext i
    · by_cases h : i = 1 <;> simp [h, GraphLieAlg.smul_vert] <;> cases c <;> rfl
    · cases c <;> rfl

/-- **`QCent ≠ Comm` in characteristic 2.** On `n_{K₂}` over `F₂`, `leafShift` is a
quasicentroid but not a commuting map, and its off-diagonal entry `A_{1,0}` at the
non-isolated vertex `1` is nonzero. Hence `FieldNotTwo` cannot be removed from
`isCommutingMap_iff_isQuasiCentroid` or from `isQuasiCentroid_iff`. -/
theorem qcent_ne_comm_F2 :
    IsQuasiCentroid K2 leafShift ∧ ¬ IsCommutingMap K2 leafShift ∧
      leafShift.matA 1 0 ≠ 0 ∧ ¬ K2.IsIsolated 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    ext e
    · rfl
    · obtain ⟨hu, hv⟩ := K2_edge e
      simp only [GraphLieAlg.bracket_edge, leafShift, hu, hv]
      generalize x.vert 0 = a
      generalize x.vert 1 = b
      generalize y.vert 0 = c
      generalize y.vert 1 = d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
  · intro h
    let e01 : Edge K2 := ⟨((0 : Fin 2), (1 : Fin 2)), by decide, by decide⟩
    have h1 := congrArg (fun z => z.edge e01) (h (GraphLieAlg.vertBasis 0))
    revert h1
    decide
  · decide
  · intro h
    exact h 0 (by decide)

/-- **Skew-symmetric biderivation rigidity fails in characteristic 2.** `K₁` has an antichain
vicinal preorder, yet over `F₂` the skew-symmetric (= symmetric) biderivation
`δ(x, y) = x₀ y₀ · v₀` of `n_{K₁}` does not take values in `[n, n] = 0`. Hence `FieldNotTwo`
cannot be removed from `skewBider_derived_iff_antichain`. -/
def k1Square : BilinMap K1 F2 where
  toFun x y := ⟨fun _ => x.vert 0 * y.vert 0, fun _ => 0⟩
  map_add_left x₁ x₂ y := by
    ext i
    · show (x₁.vert 0 + x₂.vert 0) * y.vert 0 = x₁.vert 0 * y.vert 0 + x₂.vert 0 * y.vert 0
      exact CommField.right_distrib _ _ _
    · rfl
  map_add_right x y₁ y₂ := by
    ext i
    · show x.vert 0 * (y₁.vert 0 + y₂.vert 0) = x.vert 0 * y₁.vert 0 + x.vert 0 * y₂.vert 0
      exact CommField.left_distrib _ _ _
    · exact (CommField.add_zero _).symm
  map_smul_left c x y := by
    ext i
    · exact CommField.mul_assoc _ _ _
    · exact (CommField.mul_zero _).symm
  map_smul_right c x y := by
    ext i
    · show x.vert 0 * (c * y.vert 0) = c * (x.vert 0 * y.vert 0)
      rw [← CommField.mul_assoc, CommField.mul_comm (x.vert 0) c, CommField.mul_assoc]
    · exact (CommField.mul_zero _).symm

private theorem K1_no_edge (e : Edge K1) : False := e.adj

theorem skewBider_rigidity_fails_F2 :
    K1.IsVicinalAntichain ∧ IsBiderivation K1 k1Square ∧ IsSkewSymm k1Square ∧
      (k1Square.toFun (GraphLieAlg.vertBasis 0) (GraphLieAlg.vertBasis 0)).vert 0 ≠ 0 := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro w u _
    exact Subsingleton.elim w u
  · intro y x z
    ext i
    · show (GraphLieAlg.bracket x z).vert 0 * y.vert 0 = 0 + 0
      rw [GraphLieAlg.bracket_vert]; cases y.vert 0 <;> rfl
    · exact (K1_no_edge i).elim
  · intro x y z
    ext i
    · show x.vert 0 * (GraphLieAlg.bracket y z).vert 0 = 0 + 0
      rw [GraphLieAlg.bracket_vert]; cases x.vert 0 <;> rfl
    · exact (K1_no_edge i).elim
  · intro x y
    ext i
    · show x.vert 0 * y.vert 0 = -(y.vert 0 * x.vert 0)
      cases x.vert 0 <;> cases y.vert 0 <;> rfl
    · rfl
  · decide

end GraphLie
