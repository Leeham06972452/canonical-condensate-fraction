import BoseEinstein.DeletionTransportCanonicalRetainedBase
import BoseEinstein.DeletionTransportMaskedCanonicalRouteComparison
import BoseEinstein.DeletionTransportSubperiodAcceptedEdgeBounds

/-! # Exact route comparison for the physical subperiod Gibbs section -/

namespace BoseEinstein

open GoodSiteRouting MeasureTheory OpenArmFreezeContext Set
open scoped ENNReal Classical

noncomputable section

/-- The endpoint comparison is linear in the exclusion-ball loss at the
same smallness thresholds used for the accepted likelihood moment. -/
theorem deletionRouteEndpointPenalty_le {M q : ℝ} {d dExt : ℕ}
    (hM : 0 ≤ M) (hq : 0 ≤ q)
    (hOuter : M * ((dExt : ℝ) * q) ≤ 1 / 2)
    (hInner : M * (((2 * d : ℕ) : ℝ) * q) ≤ 1 / 4) :
    let D := 1 - M * ((dExt : ℝ) * q)
    let ε := (M / D) * (d : ℝ) * q
    (1 - ε)⁻¹ - (1 - ε) ≤ 6 * M * (d : ℝ) * q := by
  intro D ε
  have hD : (1 : ℝ) / 2 ≤ D := by dsimp [D]; linarith only [hOuter]
  have hD₀ : 0 < D := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hD
  have hDiv : M / D ≤ 2 * M := by
    apply (div_le_iff₀ hD₀).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hD (show 0 ≤ 2 * M by positivity)]
  have hε₀ : 0 ≤ ε := mul_nonneg (mul_nonneg (div_nonneg hM hD₀.le) (Nat.cast_nonneg _)) hq
  have hε : ε ≤ 2 * M * (d : ℝ) * q :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDiv (Nat.cast_nonneg _)) hq
  have hεQuarter : ε ≤ 1 / 4 := by
    push_cast at hInner
    nlinarith only [hε, hInner]
  have hOne : 0 < 1 - ε := by linarith only [hεQuarter]
  have hLinear : (1 - ε)⁻¹ - (1 - ε) ≤ 3 * ε := by
    rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hOne]
    nlinarith only [mul_nonneg hε₀ (show 0 ≤ 1 - 2 * ε by linarith only [hεQuarter])]
  exact hLinear.trans (by nlinarith only [hε])

private theorem deletionTorusBase_probability {A : Type*} [Fintype A] [DecidableEq A]
    (L : SideLength) (anchor : A → Torus L) (f : A → Torus L → ℝ) {r s M η : ℝ} {d : ℕ}
    (hs : 0 ≤ s) (hsr : s ≤ r) (hM : 0 ≤ M)
    (hf : DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ f i))
    (hSupport : ∀ i x, f i x ≠ 0 → torusDistance L (anchor i) x ≤ 6 * r)
    (hCap : ∀ a, (deletionTorusAnchorNeighbors L anchor (50 * r) a).card ≤ d)
    (hSmall : 0 < 1 - M * (((2 * d : ℕ) : ℝ) * (4 * Real.pi * s ^ 3)))
    (hη : M * (4 * Real.pi * s ^ 3) / (1 - M * (((2 * d : ℕ) : ℝ) * (4 * Real.pi * s ^ 3))) ≤ η)
    (hη₁ : η < 1) :
    let μA := Measure.pi (fun _ : A ↦ (volume : Measure (Torus L)))
    let W := deletionCompleteGibbsWeight (fun x y ↦ torusDistance L x y ≤ s) f
    IsProbabilityMeasure (μA.withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity μA W u))) := by
  intro μA W
  let bad (x y : Torus L) := torusDistance L x y ≤ s
  let E := deletionTorusAnchorEdges L anchor r s
  have hBad : MeasurableSet {p : Torus L × Torus L | bad p.1 p.2} :=
    measurableSet_le (continuous_torusDistance L).measurable measurable_const
  have hSym (x y : Torus L) : bad x y ↔ bad y x := by dsimp [bad]; rw [torusDistance_comm L]
  have hW : deletionPositionGibbsWeight E f (fun x y ↦ if bad x y then 0 else 1) = W := by
    funext u
    unfold W deletionCompleteGibbsWeight
    convert deletionPositionGibbsWeight_torusAnchorEdges L anchor f r s hSupport u using 2
    ext e
    simp
  have hPos : 0 < ∫ u, W u ∂μA := by
    rw [← hW, ← deletionSectionPartition_univ volume (fun _ : A ↦ 0)]
    exact deletionPositionGibbsSectionPartition_pos volume Finset.univ (fun _ : A ↦ 0) E f bad
      (fun e he ↦ ((mem_deletionTorusAnchorEdges L anchor r s e).mp he).1) hBad hSym
      (fun i ↦ hf.integrable i ()) (fun i ↦ hf.normalized i ()) (fun i ↦ hf.nonneg i ()) hM
      (fun i ↦ hf.upper i ()) (by positivity)
      (fun y ↦ by simpa only [bad, deletionTorusExclusionBall, torusDistance_comm L]
        using volume_deletionTorusExclusionBall_le L y hs)
      (fun a _ ↦ card_deletionIncidentEdges_torusAnchorEdges_le_of_anchorCap L anchor
        (hs.trans hsr) hsr a (hCap a)) hSmall hη hη₁
      (fun _ _ h _ ↦ (h (Finset.mem_univ _)).elim) (fun _ h ↦ (h (Finset.mem_univ _)).elim)
  obtain ⟨_, hI, hN⟩ := deletionCompleteGibbsWeight_properties (μ := volume) bad hBad f
    (fun i ↦ hf.measurable i ()) (fun i ↦ hf.integrable i ()) (fun i ↦ hf.nonneg i ())
  have hNormal : Integrable (deletionNormalizedDensity μA W) μA := hI.div_const _
  have hNonneg : 0 ≤ᵐ[μA] deletionNormalizedDensity μA W :=
    ae_of_all _ fun u ↦ div_nonneg (hN u) hPos.le
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hNormal hNonneg,
    deletionNormalizedDensity_integral hPos.ne', ENNReal.ofReal_one]

variable (b : Box) (v : Interaction) {β : ℝ} (hβ : 0 < β)
  (τ σ : Equiv.Perm (Fin b.particles)) (tag : SubperiodRemainderTag b)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Pos" => Torus b.side
local notation "F" => tag.frozen
local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "Left" =>
  CanonicalAvailableAnchors (subperiodSplitRecordedMarkSet b F tag.selection) tag.leftAssignment
local notation "paired" => canonicalSubperiodPairedArmFactor b v hβ τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "raw" => canonicalSubperiodRouteUnary b v hβ τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "density" => canonicalSubperiodRecordedArmDensity b v hβ τ σ Finset.univ F radius regularity
  clearance anchorCap visitorCap baseline fill
local notation "arm" => canonicalSubperiodRouteArm b F
local notation "anchor" => canonicalSubperiodRouteArmAnchor b τ σ F

set_option maxHeartbeats 1300000 in
/-- The two changes of an accepted physical route, using the normalized
source-cell targets, have close common canonical deletion laws. The base
is exactly the physical retained conditional kernel for the measured
outside record. The bound depends on the anchor cap and clearance and is
uniform in the path length and its sampled labels. -/
theorem canonicalSubperiodAcceptedRoute_totalVariation_le
    {base level : ℕ} {Good : (j : ℕ) → Child (base ^ j) → Prop} {x y : ℕ → Child base}
    (hm : 0 < base ^ level) (hRadius : radius = torusMeshWidth b.side (base ^ level))
    (e : Obs) (u : Live → Pos) (hu : ∀ i, paired e i (u i) ≠ 0)
    (hPins : CanonicalSubperiodFrozenIncomingPins b (t := β) F e)
    (R : Finset Live) (home : R → Child (base ^ level))
    (hHome : ∀ i, anchor e i.val 0 ∈ torusMeshCell b.side (home i))
    (hRetained : ∀ i : R, torusDistance b.side (anchor e i.val 0) (anchor e i.val 1) ≤ radius)
    (hs : 0 ≤ clearance) (hsr : clearance ≤ radius)
    (hCell : ((visitorCap + anchorCap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) ≤ radius ^ 3 / 2)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hUpper : ∀ (i : R) d z, density (arm i.val d) (e, z) ≤ ENNReal.ofReal (C / radius ^ 3))
    (hLower : ∀ (i : R) d z, z ∈ canonicalSubperiodFixedAllowed b F clearance e →
      torusDistance b.side (anchor e i.val d) z ≤ 4 * radius →
      ENNReal.ofReal (c / radius ^ 3) ≤ density (arm i.val d) (e, z))
    (p : GoodRoutePath Good x y level) (a : Child (base ^ level) → R)
    (ha : ∀ j ∈ p.val.val.support.toFinset, home (a j) = j)
    (k : R ↪ Left) (held : {i : Left // i ∉ Set.range k} → Pos)
    (recorded : CanonicalSubperiodRecordedLiveMark b F tag.selection → Pos) :
    let μ : Measure Pos := volume
    let μR := Measure.pi (fun _ : R ↦ μ)
    let q := 4 * Real.pi * clearance ^ 3
    let G := deletionRetainedUnaryDensityConstant c C
    let M := max G 2 / radius ^ 3
    let D := 1 - M * (((visitorCap + anchorCap : ℕ) : ℝ) * q)
    let ε := (M / D) * (anchorCap : ℝ) * q
    let mark := deletionAcceptedOrderedLabels p a home ha
    let S := deletionOrderedRouteSupport mark
    let f (i : R) := raw e i.val
    let g (j : Fin p.val.val.length) := canonicalSubperiodRouteEdgeTarget b F clearance e R u
      (deletionAcceptedOrderedSites p j.castSucc)
    let fixed := (Finset.univ : Finset (F ⊕ {i // i ∉ R}))
    let center := Sum.elim (fun j : F ↦ e.1.2 j) (fun j : {i // i ∉ R} ↦ u j.val)
    let W := deletionFrozenTorusWeight b.side clearance fixed center f
    let bad (x y : Pos) := torusDistance b.side x y ≤ clearance
    let underlying := canonicalSubperiodRetainedUnary b v hβ τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill e
    let π := deletionExteriorConditional μR (deletionRetainedPositionWeight R bad underlying)
      (fun j : {i // i ∉ R} ↦ u j.val)
    let R₁ := deletionSectionLikelihood (fun _ : R ↦ μ) S W
      (deletionFrozenTorusWeight b.side clearance fixed center (deletionRouteChange1 mark f g))
    let R₂ := deletionSectionLikelihood (fun _ : R ↦ μ) S W
      (deletionFrozenTorusWeight b.side clearance fixed center (deletionRouteChange2 mark f g))
    let P₁ := π.withDensity (fun z ↦ ENNReal.ofReal (R₁ z))
    let P₂ := π.withDensity (fun z ↦ ENNReal.ofReal (R₂ z))
    M * (((visitorCap + anchorCap : ℕ) : ℝ) * q) ≤ 1 / 2 →
    M * (((2 * anchorCap : ℕ) : ℝ) * q) ≤ 1 / 4 → M * q ≤ 1 / 8 →
    IsProbabilityMeasure π ∧
      ∃ (hP₁ : IsFiniteMeasure P₁) (hP₂ : IsFiniteMeasure P₂),
        SignedMeasure.totalVariation
          (@deletionCanonicalUniformRouteLaw R b tag k (mark 0) held e recorded P₁ hP₁ -
            @deletionCanonicalUniformRouteLaw R b tag k (mark (Fin.last p.val.val.length))
              held e recorded P₂ hP₂) Set.univ ≤ ENNReal.ofReal ((1 - ε)⁻¹ - (1 - ε)) := by
  intro μ μR q G M D ε mark S f g fixed center W bad underlying π R₁ R₂ P₁ P₂ hOuter hInner hOne
  have hr : 0 < radius := by rw [hRadius]; exact div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hM : 0 ≤ M := div_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans (le_max_right _ _)) (by positivity)
  obtain ⟨hMass, hf, hSupp, hRatio, hTargets⟩ := canonicalSubperiodRouteEnvironment_bounds b v hβ τ σ F
    radius regularity clearance anchorCap visitorCap baseline fill hm hRadius e u hu hPins R home
    hHome hRetained hs hsr hCell hc hC hUpper hLower
  let ratio := max 1 (2 * G)
  let atAnchor (i : R) := anchor e i.val 0
  have hNeighbor (i : R) : (deletionTorusAnchorNeighbors b.side atAnchor (50 * radius) i).card ≤ anchorCap := by
    let emb : R ↪ Live := ⟨Subtype.val, Subtype.val_injective⟩
    have hEq : deletionTorusAnchorNeighbors b.side atAnchor (50 * radius) i =
        (Finset.univ : Finset R).filter (fun j ↦ torusDistance b.side
          (canonicalSubperiodRouteAnchor b τ σ F e i.val)
          (canonicalSubperiodRouteAnchor b τ σ F e (emb j)) ≤ 50 * radius) := by
      ext j
      simp [atAnchor, emb, canonicalSubperiodRouteArmAnchor_zero]
    rw [hEq]
    exact canonicalSubperiodRouteAnchor_count_le b v hβ τ σ F radius regularity clearance anchorCap
      visitorCap baseline fill emb e (u i.val) i.val (hu i.val) le_rfl
  let labels : (F ⊕ {i // i ∉ R}) ↪ (F ⊕ Live) :=
    (Function.Embedding.refl F).sumMap ⟨Subtype.val, Subtype.val_injective⟩
  have hCount (i : R) : (fixed.filter fun j ↦ torusDistance b.side (atAnchor i) (center j) ≤
      7 * radius).card ≤ visitorCap + anchorCap := by
    refine (Finset.card_le_card_of_injOn labels (t := (Finset.univ : Finset (F ⊕ Live)).filter fun j ↦
      torusDistance b.side (atAnchor i) (Sum.elim (fun j : F ↦ e.1.2 j) u j) ≤ 7 * radius)
      ?_ labels.injective.injOn).trans ?_
    · intro j hj
      apply Finset.mem_filter.mpr
      cases j <;> exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · exact card_canonicalSubperiodRouteCenters_le b v hβ τ σ F radius regularity clearance anchorCap
        visitorCap baseline fill e hPins u hu i.val hr
  have hMask : deletionRetainedFixedAllowed b.side fixed center clearance ⊆
      canonicalSubperiodFixedAllowed b F clearance e := by
    rw [canonicalSubperiodFixedAllowed_eq_routeMask]
    intro z hz
    change z ∉ ⋃ j ∈ fixed, deletionTorusExclusionBall b.side (center j) clearance at hz
    simp only [Set.mem_compl_iff, Set.mem_iUnion] at hz ⊢
    rintro ⟨j, _, hj⟩
    exact hz ⟨Sum.inl j, Finset.mem_univ _, hj⟩
  have hfPoint (i : R) (z : Pos) : f i z ≤ M := by
    have h := canonicalSubperiodRouteUnary_bounds b v hβ τ σ F radius regularity clearance anchorCap
      visitorCap baseline fill hm hRadius e i.val (home i) (hHome i) (hRetained i) fixed center hs hsr
      hMask hc hC (hUpper i) (hLower i) (hCount i) hCell
    exact ((h.2.2.2.2.1 z).2).trans
      (div_le_div_of_nonneg_right (le_max_left G 2) (by positivity))
  have hgData (j : Fin p.val.val.length) :
      Measurable (g j) ∧ (∫ z, g j z) = 1 ∧ (∀ z, 0 ≤ g j z ∧ g j z ≤ M) ∧
        (∀ z, g j z ≤ ratio * f (mark j.castSucc) z ∧ g j z ≤ ratio * f (mark j.succ) z) ∧
        (∀ z, g j z ≠ 0 → z ∈ deletionRetainedFixedAllowed b.side fixed center clearance) := by
    have hAdj := deletionAcceptedOrderedLabels_adj p a home ha j
    obtain ⟨hMeas, hNorm, hCap, hDom, hSupport⟩ := hTargets (mark j.castSucc) (mark j.succ) hAdj
    have hIndex : home (mark j.castSucc) = deletionAcceptedOrderedSites p j.castSucc :=
      ha _ (deletionAcceptedOrderedSites_mem p j.castSucc)
    rw [hIndex] at hMeas hNorm hCap hDom hSupport
    exact ⟨hMeas, hNorm, hCap, hDom, fun z hz ↦ (hSupport z hz).2⟩
  have hg : DeletionGibbsUnaryBounds volume M (fun j (_ : Unit) ↦ g j) :=
    ⟨fun j _ ↦ (hgData j).1, fun j _ ↦ (hgData j).2.1, fun j _ z ↦ ((hgData j).2.2.1 z).1,
      fun j _ ↦ ae_of_all _ fun z ↦ ((hgData j).2.2.1 z).2⟩
  have hq : 0 ≤ q := by dsimp [q]; positivity
  obtain ⟨hD, _, hSmall, hη, hηHalf⟩ := deletionRouteExteriorRatio_bounds hM
    (zero_le_one.trans hRatio) hq hOuter hInner hOne
  have hη₁ := hηHalf.trans_lt (by norm_num : (1 : ℝ) / 2 < 1)
  have hπeq : π = μR.withDensity (fun z ↦ ENNReal.ofReal (deletionNormalizedDensity μR W z)) :=
    canonicalSubperiodRetainedConditional_eq_frozenTorusWeight b v hβ τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill R e (fun j ↦ u j.val) (fun i ↦ (hMass i).ne')
  let f' (i : R) := deletionNormalizedDensity μ
    ((deletionRetainedFixedAllowed b.side fixed center clearance).indicator (f i))
  obtain ⟨hFixedMass, hf', _, hSupp', _⟩ := deletionTorusFixedMask_normalized_bounds b.side atAnchor
    fixed center f hs hsr hM hf hfPoint hSupp hCount hD
  have hNorm : deletionNormalizedDensity μR W =
      deletionNormalizedDensity μR (deletionCompleteGibbsWeight bad f') :=
    (deletionRouteMaskedNormalization μ mark bad (deletionRetainedFixedAllowed b.side fixed center clearance)
      f g (fun i ↦ (hD.trans_le (hFixedMass i).1).ne')
      (fun j ↦ by
        funext z
        by_cases hz : z ∈ deletionRetainedFixedAllowed b.side fixed center clearance
        · exact indicator_of_mem hz _
        · rw [indicator_of_notMem hz]
          by_contra h
          exact hz ((hgData j).2.2.2.2 z (Ne.symm h)))).1
  have hπNorm : π = μR.withDensity (fun z ↦ ENNReal.ofReal
      (deletionNormalizedDensity μR (deletionCompleteGibbsWeight bad f') z)) := by
    rw [hπeq, hNorm]
  have hProb : IsProbabilityMeasure π := hπNorm ▸
    deletionTorusBase_probability b.side atAnchor f' hs hsr (div_nonneg hM hD.le)
      hf' hSupp' hNeighbor hSmall hη hη₁
  refine ⟨hProb, ?_⟩
  dsimp only [P₁, P₂]
  rw [hπeq]
  exact deletionCanonicalActualMaskedRouteTilts_totalVariation_le b tag mark k held e recorded
    fixed center atAnchor f g hs hsr hM hRatio hf hg hfPoint hSupp
    (fun j ↦ (hgData j).2.2.2.1) (fun j ↦ (hgData j).2.2.2.2) hNeighbor hCount hη₁
    hD hSmall hη (hπeq ▸ hProb)

end
end BoseEinstein
