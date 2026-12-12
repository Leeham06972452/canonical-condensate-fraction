import BoseEinstein.DeletionTransportConditionalPairOverlap
import BoseEinstein.DeletionTransportTorusOverlap
import BoseEinstein.DeletionTransportTorusEncounterCounts
import BoseEinstein.DeletionTransportRouteProjection

/-! # The physical conditional route-pair overlap on the torus -/

namespace BoseEinstein

open MeasureTheory Set

noncomputable section

variable {I K : Type*} [Fintype I] [DecidableEq I]

/-- The already fixed centers whose balls can meet the (6r) support of a
retained weight. Centers initially frozen and the subsequently exposed
positions of other labels have distinct indices. -/
def deletionRouteLocalCenters (L : SideLength) (r : ℝ) (U : Finset I)
    (fixed : Finset K) (center : K → Torus L) (y : {i // i ∉ U} → Torus L)
    (a : Torus L) : Finset (K ⊕ {i // i ∉ U}) := by
  classical
  exact (fixed.disjSum Finset.univ).filter fun k ↦ torusDistance L a (Sum.elim center y k) ≤ 7 * r

/-- The exact conditional unary equals the localization of the frozen mask
and the mask attached to the exposed complement. -/
theorem deletionRetainedPositionUnary_eq_localCenters (L : SideLength) (U : Finset I)
    (fixed : Finset K) (center : K → Torus L) (y : {i // i ∉ U} → Torus L)
    (anchor : I → Torus L) {r s : ℝ} (hs : s ≤ r) (f : I → Torus L → ℝ)
    (i : U) (hSupport : ∀ x, f i x ≠ 0 → torusDistance L (anchor i) x ≤ 6 * r) :
    deletionRetainedPositionUnary U (fun x z ↦ torusDistance L x z ≤ s)
      (fun i ↦ (⋃ k ∈ fixed, deletionTorusExclusionBall L (center k) s)ᶜ.indicator (f i)) y i =
    (⋃ k ∈ deletionRouteLocalCenters L r U fixed center y (anchor i),
      deletionTorusExclusionBall L (Sum.elim center y k) s)ᶜ.indicator (f i) := by
  classical
  funext x
  rw [deletionRetainedPositionUnary, deletionRetainedPositionMask_torus,
    Set.indicator_indicator, ← Set.compl_union]
  by_cases hx : f i x = 0
  · simp [Set.indicator_apply, hx]
  have hBall (z : Torus L) (hz : x ∈ deletionTorusExclusionBall L z s) :
      torusDistance L (anchor i) z ≤ 7 * r := by
    change torusDistance L z x ≤ s at hz
    rw [torusDistance_comm L z x] at hz
    linarith only [hSupport x hx, hz, hs, torusDistance_triangle L (anchor i) x z]
  have hIn :
      x ∈ (⋃ j : {i // i ∉ U}, deletionTorusExclusionBall L (y j) s) ∪
          (⋃ k ∈ fixed, deletionTorusExclusionBall L (center k) s) ↔
        x ∈ ⋃ k ∈ deletionRouteLocalCenters L r U fixed center y (anchor i),
          deletionTorusExclusionBall L (Sum.elim center y k) s := by
    simp only [deletionRouteLocalCenters, Set.mem_union, Set.mem_iUnion, Finset.mem_filter]
    constructor
    · rintro (⟨j, hj⟩ | ⟨k, hk, hxk⟩)
      · exact ⟨Sum.inr j, ⟨Finset.inr_mem_disjSum.mpr (Finset.mem_univ j), hBall (y j) hj⟩, hj⟩
      · exact ⟨Sum.inl k, ⟨Finset.inl_mem_disjSum.mpr hk, hBall (center k) hxk⟩, hxk⟩
    · rintro ⟨k, ⟨hk, _⟩, hxk⟩
      cases k with
      | inl k => exact Or.inr ⟨k, Finset.inl_mem_disjSum.mp hk, hxk⟩
      | inr j => exact Or.inl ⟨j, hxk⟩
  simp only [Set.indicator_apply, Set.mem_compl_iff, hIn]

omit [Fintype I] in
private theorem deletionLabelEdges_torusAnchorEdges (L : SideLength)
    (S₁ S₂ : Finset I) (anchor : I → Torus L) (r s : ℝ) :
    deletionLabelEdges S₁ S₂
        (deletionTorusAnchorEdges L (fun i : ↥(S₁ ∪ S₂) ↦ anchor i) r s) =
      deletionTorusAnchorEdges L
        (fun a ↦ anchor (deletionLabelBlockEquiv S₁ S₂ a)) r s := by
  ext e
  simp only [mem_deletionLabelEdges, mem_deletionTorusAnchorEdges, ne_eq, Equiv.apply_eq_iff_eq]

omit [Fintype I] [DecidableEq I] in
private theorem integrable_masked_torusGibbsOverlap
    {J : Type*} {V : J → Type*} [Fintype J] [DecidableEq J] [∀ j, Fintype (V j)]
    [DecidableEq (Σ j, V j)] (L : SideLength) (S T : Finset J)
    (anchor : (Σ j, V j) → Torus L) (r s : ℝ) (hs₀ : 0 ≤ s) (hs : s ≤ r)
    (f g₁ g₂ : (j : J) → V j → Torus L → ℝ)
    (ext : (j : J) → V j → Finset K) (center : K → Torus L)
    {M ε G : ℝ} {d dExt : ℕ} (hM : 0 ≤ M) (hε₁ : ε < 1) (hG : 0 ≤ G)
    (hf : DeletionGibbsUnaryBounds volume M f) (hg₁ : DeletionGibbsUnaryBounds volume M g₁)
    (hg₂ : DeletionGibbsUnaryBounds volume M g₂)
    (hExt : ∀ j a, (ext j a).card ≤ dExt)
    (hCap : ∀ a, (deletionTorusAnchorNeighbors L anchor (50 * r) a).card ≤ d)
    (h₁ : ∀ j ∉ S, g₁ j = f j) (h₂ : ∀ j ∉ T, g₂ j = f j)
    (hDom₁ : ∀ j a x, g₁ j a x ≤ G * f j a x) (hDom₂ : ∀ j a x, g₂ j a x ≤ G * f j a x) :
    let vol := 4 * Real.pi * s ^ 3
    let m := 1 - M * ((dExt : ℝ) * vol)
    let E := deletionTorusAnchorEdges L anchor r s
    let μB := fun j ↦ Measure.pi (fun _ : V j ↦ (volume : Measure (Torus L)))
    let mask (w : (j : J) → V j → Torus L → ℝ) j a :=
      (⋃ k ∈ ext j a, deletionTorusExclusionBall L (center k) s)ᶜ.indicator (w j a)
    let H := fun x z : Torus L ↦ if torusDistance L x z ≤ s then (0 : ℝ) else 1
    0 < m →
    0 < 1 - (M / m) * (((2 * d : ℕ) : ℝ) * vol) →
    (M / m) * vol / (1 - (M / m) * (((2 * d : ℕ) : ℝ) * vol)) ≤ ε →
    Integrable (deletionGibbsOverlapIntegrand μB S T
      (deletionGibbsWeight E (mask f) H) (deletionGibbsWeight E (mask g₁) H)
      (deletionGibbsWeight E (mask g₂) H)) (Measure.pi μB) := by
  intro vol m E μB mask H hm hSmall hLoss
  let μ := (volume : Measure (Torus L))
  let bad := fun x z : Torus L ↦ torusDistance L x z ≤ s
  let ball := fun k ↦ deletionTorusExclusionBall L (center k) s
  let norm (w : (j : J) → V j → Torus L → ℝ) j a := deletionNormalizedDensity μ (mask w j a)
  let mass (w : (j : J) → V j → Torus L → ℝ) j a := ∫ x, mask w j a x ∂μ
  have hVol₀ : 0 ≤ vol := by dsimp [vol]; positivity
  have hBallMeas (k : K) : MeasurableSet (ball k) :=
    measurableSet_deletionTorusExclusionBall L (center k) s
  have hBallVol (k : K) : μ.real (ball k) ≤ vol :=
    volume_deletionTorusExclusionBall_le L (center k) hs₀
  have hNorm (w : (j : J) → V j → Torus L → ℝ) (hw : DeletionGibbsUnaryBounds μ M w) :
      DeletionGibbsUnaryBounds μ (M / m) (norm w) := by
    have h (j : J) (a : V j) := deletionNormalizedExterior_bounds (ext j a) ball (hExt j a)
      (hw.integrable j a) (hw.nonneg j a) (hw.normalized j a) (fun k _ ↦ hBallMeas k)
      hVol₀ (fun k _ ↦ hBallVol k) hM (hw.upper j a) hm
    exact ⟨fun j a ↦ measurable_deletionNormalizedExterior (ext j a) ball
      (hw.measurable j a) (fun k _ ↦ hBallMeas k), fun j a ↦ (h j a).2.2.1,
      fun j a ↦ (h j a).2.1, fun j a ↦ (h j a).2.2.2⟩
  have hDom (g : (j : J) → V j → Torus L → ℝ) (hg : DeletionGibbsUnaryBounds μ M g)
      (hgDom : ∀ j a x, g j a x ≤ G * f j a x) (j : J) (a : V j) (x : Torus L) :
      norm g j a x ≤ (G / m) * norm f j a x :=
    deletionNormalizedExterior_tilt_le (ext j a) ball (hExt j a)
      (hf.integrable j a) (hg.integrable j a) (hf.nonneg j a) (hg.nonneg j a)
      (hf.normalized j a) (hg.normalized j a) (fun k _ ↦ hBallMeas k) hVol₀
      (fun k _ ↦ hBallVol k) hM (hf.upper j a) (hg.upper j a) hG (hgDom j a) hm x
  have hEq (g : (j : J) → V j → Torus L → ℝ) (j : J) (hg : g j = f j) (a : V j) :
      norm g j a = norm f j a := by
    change deletionNormalizedDensity μ ((⋃ k ∈ ext j a, ball k)ᶜ.indicator (g j a)) = _
    rw [hg]
  have hMass (w : (j : J) → V j → Torus L → ℝ) (hw : DeletionGibbsUnaryBounds μ M w)
      (j : J) (a : V j) : mass w j a ≠ 0 :=
    (hm.trans_le (deletionExteriorMass_bounds (ext j a) ball (hExt j a)
      (hw.integrable j a) (hw.nonneg j a) (hw.normalized j a) (fun k _ ↦ hBallMeas k)
      hVol₀ (fun k _ ↦ hBallVol k) hM (hw.upper j a)).1).ne'
  have hScale (w : (j : J) → V j → Torus L → ℝ) (hw : DeletionGibbsUnaryBounds μ M w) :
      (fun j a x ↦ mass w j a * norm w j a x) = mask w := by
    funext j a x
    change mass w j a * (mask w j a x / mass w j a) = mask w j a x
    rw [← mul_div_assoc, mul_comm (mass w j a), mul_div_cancel_right₀ _ (hMass w hw j a)]
  have hFixed := hNorm f hf
  have hTilt₁ := hNorm g₁ hg₁
  have hTilt₂ := hNorm g₂ hg₂
  have hNormInt := integrable_deletionGibbsOverlapIntegrand μ S T E (norm f) (norm g₁) (norm g₂)
    bad (fun e he ↦ ((mem_deletionTorusAnchorEdges L anchor r s e).1 he).1)
    (measurableSet_le (continuous_torusDistance L).measurable measurable_const)
    (fun x z ↦ by dsimp [bad]; rw [torusDistance_comm L x z])
    hFixed.integrable hTilt₁.integrable hTilt₂.integrable
    hFixed.measurable hTilt₁.measurable hTilt₂.measurable
    hFixed.normalized hTilt₁.normalized hTilt₂.normalized
    hFixed.nonneg hTilt₁.nonneg hTilt₂.nonneg (div_nonneg hM hm.le) hTilt₁.upper hTilt₂.upper
    hVol₀ (fun z ↦ by simpa only [bad, deletionTorusExclusionBall, torusDistance_comm L]
      using volume_deletionTorusExclusionBall_le L z hs₀)
    (fun a ↦ card_deletionIncidentEdges_torusAnchorEdges_le_of_anchorCap L anchor (hs₀.trans hs) hs a (hCap a))
    hSmall hLoss hε₁ (fun j hj ↦ hEq g₁ j (h₁ j hj)) (fun j hj ↦ hEq g₂ j (h₂ j hj))
    (hDom g₁ hg₁ hDom₁) (hDom g₂ hg₂ hDom₂)
  refine hNormInt.congr ?_
  filter_upwards with u
  have h := deletionGibbsOverlapIntegrand_mul_factors μB S T E (norm f) (norm g₁)
    (norm g₂) H (mass f) (mass g₁) (mass g₂) (hMass f hf) (hMass g₁ hg₁) (hMass g₂ hg₂) u
  rw [hScale f hf, hScale g₁ hg₁, hScale g₂ hg₂] at h
  exact h.symm

/-- The product of the two actual retained-section likelihoods obeys the
finite overlap bound after exposing the complement of the route union.
The unary bounds concern the unmasked mark and edge-target densities. -/
theorem integral_deletionSectionLikelihood_pair_conditional_torus_le
    (L : SideLength) (S₁ S₂ : Finset I) (initial : I) (anchor : I → Torus L)
    (fixed : Finset K) (center : K → Torus L) (r s : ℝ) (hs₀ : 0 ≤ s) (hs : s ≤ r)
    (f g₁ g₂ : I → Torus L → ℝ)
    (h₁ : ∀ i ∉ S₁, g₁ i = f i) (h₂ : ∀ i ∉ S₂, g₂ i = f i)
    (hInitial : g₁ initial = f initial)
    (hSupport : ∀ i x, f i x ≠ 0 → torusDistance L (anchor i) x ≤ 6 * r)
    (hfMeas : ∀ i, Measurable (f i)) (hfInt : ∀ i, Integrable (f i) volume)
    (hf₀ : ∀ i x, 0 ≤ f i x)
    (y : {i // i ∉ S₁ ∪ S₂} → Torus L)
    {M ε G : ℝ} {d dExt N : ℕ} (hM : 0 ≤ M) (hε : ε ≤ 1 / 2) (hG : 1 ≤ G)
    (hDom₁ : ∀ i x, g₁ i x ≤ G * f i x) (hDom₂ : ∀ i x, g₂ i x ≤ G * f i x)
    (hg₁₀ : ∀ i x, 0 ≤ g₁ i x) (hg₂₀ : ∀ i x, 0 ≤ g₂ i x) :
    let U := S₁ ∪ S₂
    let B (i : DeletionLabelBlock S₁ S₂) := DeletionBlockLabels S₁ S₂ i
    let inUnion := fun a : Σ i, B i ↦ deletionLabelBlockEquiv S₁ S₂ a
    let aB := fun a : Σ i, B i ↦ anchor (inUnion a)
    let ext := fun i : U ↦ deletionRouteLocalCenters L r U fixed center y (anchor i)
    let C := deletionCommonNoninitialBlocks S₁ S₂ initial
    let E := deletionTorusAnchorEdges L aB r s
    let vol := 4 * Real.pi * s ^ 3
    let m := 1 - M * ((dExt : ℝ) * vol)
    let w := fun (z : I → Torus L → ℝ) i a ↦ z (inUnion ⟨i, a⟩)
    let fix := fun (z : I → Torus L → ℝ) i ↦
      (⋃ k ∈ fixed, deletionTorusExclusionBall L (center k) s)ᶜ.indicator (z i)
    let bad := fun x z : Torus L ↦ torusDistance L x z ≤ s
    let F := deletionCompleteGibbsWeight bad (fix f)
    let G₁ := deletionCompleteGibbsWeight bad (fix g₁)
    let G₂ := deletionCompleteGibbsWeight bad (fix g₂)
    let split := splitConfinedGroups (fun _ : I ↦ Torus L) U
    let μU := Measure.pi (fun _ : U ↦ (volume : Measure (Torus L)))
    let pair := fun v ↦ deletionSectionLikelihood (fun _ : I ↦ volume) S₁ F G₁ (split.symm (y, v)) *
      deletionSectionLikelihood (fun _ : I ↦ volume) S₂ F G₂ (split.symm (y, v))
    let conditional := deletionExteriorConditional μU (F ∘ split.symm) y
    0 < m →
    0 < 1 - (M / m) * (((2 * d : ℕ) : ℝ) * vol) →
    (M / m) * vol / (1 - (M / m) * (((2 * d : ℕ) : ℝ) * vol)) ≤ ε →
    (∀ i : U, (ext i).card ≤ dExt) →
    (∀ a, (deletionTorusAnchorNeighbors L aB (50 * r) a).card ≤ d) →
    (deletionCrossBlockEdges E).card ≤ 2 * N →
    C.card ≤ N →
    DeletionGibbsUnaryBounds volume M (w f) →
    DeletionGibbsUnaryBounds volume M (w g₁) →
    DeletionGibbsUnaryBounds volume M (w g₂) →
    0 < (∫ v, F (split.symm (y, v)) ∂μU) →
    Integrable pair conditional ∧
      (∫ v, pair v ∂conditional) ≤ Real.exp (14 * ε * (N : ℝ)) * (G / m) ^ C.card := by
  classical
  intro U B inUnion aB ext C E vol m w fix bad F G₁ G₂ split μU pair conditional
    hm hSmall hLoss hExt hCap hEdges hCommon hf hg₁ hg₂ hZ
  let E₀ := deletionTorusAnchorEdges L (fun i : U ↦ anchor i) r s
  let mask (z : I → Torus L → ℝ) (i : U) :=
    (⋃ k ∈ ext i, deletionTorusExclusionBall L (Sum.elim center y k) s)ᶜ.indicator (z i)
  let t := (⋃ k ∈ fixed, deletionTorusExclusionBall L (center k) s)ᶜ
  have hT : MeasurableSet t := by
    exact (MeasurableSet.biUnion (Finset.countable_toSet fixed)
      (fun k _ ↦ measurableSet_deletionTorusExclusionBall L (center k) s)).compl
  have hF := deletionCompleteGibbsWeight_properties (μ := volume) bad
    (measurableSet_le (continuous_torusDistance L).measurable measurable_const)
    (fix f) (fun i ↦ (hfMeas i).indicator hT) (fun i ↦ (hfInt i).indicator hT)
    (fun i ↦ Set.indicator_nonneg (fun x _ ↦ hf₀ i x))
  have hOutside (z : I → Torus L → ℝ) (S : Finset I) (hz : ∀ i ∉ S, z i = f i) :
      ∀ i ∉ S, fix z i = fix f i := by
    intro i hi
    dsimp only [fix]
    rw [hz i hi]
  have hW (z : I → Torus L → ℝ)
      (hz : ∀ i x, z i x ≠ 0 → torusDistance L (anchor i) x ≤ 6 * r)
      (v : U → Torus L) :
      deletionRetainedPositionWeight U bad (fix z) (y, v) =
        deletionPositionGibbsWeight E₀ (mask z) (fun x z ↦ if bad x z then 0 else 1) v := by
    have hz' (i : I) (x : Torus L) (hx : fix z i x ≠ 0) :
        torusDistance L (anchor i) x ≤ 6 * r := by
      apply hz i x
      intro h
      exact hx (by simp [fix, Set.indicator_apply, h])
    have hLocal : deletionRetainedPositionUnary U bad (fix z) y = mask z := by
      funext i
      exact deletionRetainedPositionUnary_eq_localCenters L U fixed center y anchor hs z i (hz i)
    rw [deletionRetainedPositionWeight_torusAnchorEdges L U anchor r s _ y v hz', hLocal]
  have hTiltSupport (z : I → Torus L → ℝ) (hz₀ : ∀ i x, 0 ≤ z i x)
      (hz : ∀ i x, z i x ≤ G * f i x) (i : I) (x : Torus L) (hx : z i x ≠ 0) :
      torusDistance L (anchor i) x ≤ 6 * r := by
    apply hSupport i x
    intro hfz
    have := hz i x
    rw [hfz, mul_zero] at this
    exact hx (le_antisymm this (hz₀ i x))
  have hEq := deletionSectionLikelihood_pair_conditional_gibbsOverlap volume S₁ S₂ bad
    (fix f) (fix g₁) (fix g₂) (hOutside g₁ S₁ h₁) (hOutside g₂ S₂ h₂)
    hF.1 hF.2.2 y E₀ (mask f) (mask g₁) (mask g₂) (hW f hSupport)
    (hW g₁ (hTiltSupport g₁ hg₁₀ hDom₁)) (hW g₂ (hTiltSupport g₂ hg₂₀ hDom₂)) hZ
  have hGraph : deletionLabelEdges S₁ S₂ E₀ = E := deletionLabelEdges_torusAnchorEdges L S₁ S₂ anchor r s
  have hBlocks := deletionLabelBlockTilts_unchanged S₁ S₂ initial
    (fun i ↦ f i) (fun i ↦ g₁ i) (fun i ↦ g₂ i)
    (fun i hi ↦ h₁ i hi) (fun i hi ↦ h₂ i hi) (fun i hi ↦ hi ▸ hInitial)
  have hBound := integral_deletionTorusGibbsOverlapIntegrand_le L (fun _ _ ↦ 0)
    (deletionSelectedBlocks S₁ S₂ false) (deletionSelectedBlocks S₁ S₂ true) C aB r s hs₀ hs
    (w f) (w g₁) (w g₂) (fun i a ↦ ext (inUnion ⟨i, a⟩)) (fun _ _ ↦ Sum.elim center y)
    hf hg₁ hg₂ hM (fun i a ↦ hExt (inUnion ⟨i, a⟩)) hCap hε hG hEdges hCommon
    (fun _ h ↦ subsingleton_of_mem_deletionCommonNoninitialBlocks h)
    hBlocks.1 hBlocks.2.1 hBlocks.2.2
    (fun i a x ↦ hDom₁ (inUnion ⟨i, a⟩) x) (fun i a x ↦ hDom₂ (inUnion ⟨i, a⟩) x)
    hm hSmall hLoss
  have hInt := integrable_masked_torusGibbsOverlap L
    (deletionSelectedBlocks S₁ S₂ false) (deletionSelectedBlocks S₁ S₂ true)
    aB r s hs₀ hs (w f) (w g₁) (w g₂) (fun i a ↦ ext (inUnion ⟨i, a⟩)) (Sum.elim center y)
    hM (by linarith) (zero_le_one.trans hG) hf hg₁ hg₂ (fun i a ↦ hExt (inUnion ⟨i, a⟩))
    hCap hBlocks.1 hBlocks.2.1 (fun i a x ↦ hDom₁ (inUnion ⟨i, a⟩) x)
    (fun i a x ↦ hDom₂ (inUnion ⟨i, a⟩) x) hm hSmall hLoss
  exact ⟨hEq.2.mpr (by simpa only [hGraph] using hInt),
    hEq.1.le.trans (by simpa only [hGraph] using hBound)⟩

end
end BoseEinstein
