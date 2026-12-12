import BoseEinstein.DeletionTransportCanonicalStratumComparison
import BoseEinstein.DeletionTransportMaskedCanonicalRouteComparison
import BoseEinstein.DeletionTransportSubperiodCanonicalComparison

/-! # The two actual changes inside a retained physical stratum -/

namespace BoseEinstein

open GoodSiteRouting MeasureTheory
open scoped Classical ENNReal

open private deletionTorusAnchorNeighbors_emb_le from BoseEinstein.DeletionTransportAcceptedTorusMixture

noncomputable section

variable {A K : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable (b : Box) (t : SubperiodRemainderTag b)

local notation "Pos" => Torus b.side
local notation "Left" =>
  CanonicalAvailableAnchors (subperiodSplitRecordedMarkSet b t.frozen t.selection) t.leftAssignment

omit [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem deletionCanonicalUniformRouteLaw_congr (k : A ↪ Left) {i i' : A} (hi : i = i')
    (held : {i : Left // i ∉ Set.range k} → Pos) (z : SubperiodFrozenMarkExterior b t.frozen)
    (recorded : CanonicalSubperiodRecordedLiveMark b t.frozen t.selection → Pos)
    {P Q : Measure (A → Pos)} [IsFiniteMeasure P] [IsFiniteMeasure Q] (h : P = Q) :
    deletionCanonicalUniformRouteLaw b t k i held z recorded P =
      deletionCanonicalUniformRouteLaw b t k i' held z recorded Q := by
  subst i' Q
  rfl

set_option maxHeartbeats 1750000 in
/-- At a fixed measured retained Gibbs stratum, exact Changes 1 and 2
compare the two original endpoint deletion mixtures. The quantity on
the right uses the accepted encounter moment and the exclusion volume. -/
theorem canonicalFrozenStratumTerminal_totalVariation_le
    {base depth j : ℕ} {Good : (i : ℕ) → Child (base ^ i) → Prop}
    {O : (i : ℕ) → Child (base ^ i) → Option (Obstacle base)} {x y : ℕ → Child base}
    (hb : 4 ≤ base) (hj : j < depth) (hb30 : 30 < base) (hAccept : Accepted depth Good O x y)
    (hChild : ∀ i < depth, ∀ (v : Child (base ^ i)) (u : Child base), Good i v → Safe (O i v) u →
      Good (i + 1) (nextPoint base i (v, u)))
    (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    (k : A ↪ Left) (held : {i : Left // i ∉ Set.range k} → Pos)
    (z : SubperiodFrozenMarkExterior b t.frozen)
    (recorded : CanonicalSubperiodRecordedLiveMark b t.frozen t.selection → Pos)
    (fixed : Finset K) (center : K → Pos) (anchor : A → Pos)
    (home : A → Child (base ^ (j + 1)))
    (hHome : ∀ i, anchor i ∈ torusMeshCell b.side (home i))
    (f : A → Pos → ℝ) (target : Child (base ^ (j + 1)) → Pos → ℝ)
    {s M G q : ℝ} {d dExt : ℕ}
    (hs : 0 ≤ s) (hsr : s ≤ torusMeshWidth b.side (base ^ (j + 1)))
    (hM : 0 ≤ M) (hG : 1 ≤ G) (hq : 0 ≤ q)
    (endpoint : Bool → PMF A)
    (draw : GoodRoutePath Good x y (j + 1) → Child (base ^ (j + 1)) → PMF A) :
    let level := j + 1
    let site (two : Bool) := if two then ancestor y level else ancestor x level
    let P := GoodRoutePath Good x y level
    let r := torusMeshWidth b.side (base ^ level)
    let v := 4 * Real.pi * s ^ 3
    let D := 1 - M * ((dExt : ℝ) * v)
    let η := 4 * M * v
    let κ := 14 * η + q * (G / D - 1)
    let μ : Measure Pos := volume
    let μA := Measure.pi (fun _ : A ↦ μ)
    let W := deletionFrozenTorusWeight b.side s fixed center f
    let π := μA.withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity μA W u))
    let B (i : A) (hP : IsFiniteMeasure π) := @deletionCanonicalUniformRouteLaw A b t k i held z recorded π hP
    (hEndpoint : ∀ two p, draw p (site two) = endpoint two) →
    (∀ p : P, ∀ a ∈ p.val.val.support.toFinset, ∀ i ∈ (draw p a).support, home i = a) →
    (∀ p : P, ∀ a ∈ p.val.val.support.toFinset, ∀ i, (draw p a).toMeasure.real {i} ≤ q) →
    DeletionGibbsUnaryBounds μ M (fun i (_ : Unit) ↦ f i) →
    (∀ i u, f i u ≤ M) →
    (∀ i u, f i u ≠ 0 → torusDistance b.side (anchor i) u ≤ 6 * r) →
    (∀ i i', (periodicGrid (base ^ level)).Adj (home i) (home i') →
      Measurable (target (home i)) ∧ (∫ u, target (home i) u ∂μ) = 1 ∧
        (∀ u, 0 ≤ target (home i) u ∧ target (home i) u ≤ M) ∧
        (∀ u, target (home i) u ≤ G * f i u ∧ target (home i) u ≤ G * f i' u) ∧
        (∀ u, target (home i) u ≠ 0 → u ∈ deletionRetainedFixedAllowed b.side fixed center s)) →
    (∀ i, (deletionTorusAnchorNeighbors b.side anchor (50 * r) i).card ≤ d) →
    (∀ i, (fixed.filter fun l ↦ torusDistance b.side (anchor i) (center l) ≤ 7 * r).card ≤ dExt) →
    (∀ S : Finset A, ∀ᵐ e ∂deletionExteriorMeasure (Measure.pi (fun _ : {i // i ∉ S} ↦ μ))
        (Measure.pi (fun _ : S ↦ μ)) (W ∘ (splitConfinedGroups (fun _ : A ↦ Pos) S).symm),
      ∀ i : S, (deletionRouteLocalCenters b.side r S fixed center e (anchor i)).card ≤ dExt) →
    (hProb : IsProbabilityMeasure π) →
    M * ((dExt : ℝ) * v) ≤ 1 / 2 → M * (((2 * d : ℕ) : ℝ) * v) ≤ 1 / 4 → M * v ≤ 1 / 8 →
    κ * (379 * (base : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (base : ℝ)))⁻¹ →
    let C := Real.exp ((54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1) *
      (κ * (379 * (base : ℝ) * 61 ^ 3))) - 1
    let bound := ENNReal.ofReal (Real.sqrt C)
    let hFinite : IsFiniteMeasure π := ⟨hProb.measure_univ.trans_lt ENNReal.one_lt_top⟩
    ((∑ i, (endpoint false).toMeasure.real {i} • B i hFinite) -
        ∑ i, (endpoint true).toMeasure.real {i} • B i hFinite).totalVariation
      Set.univ ≤ bound + ENNReal.ofReal (6 * M * (d : ℝ) * v) + bound := by
  intro level site P r v D η κ μ μA W π B hEndpoint hDraw hAtom hf hfPoint hSupp hg hCap hCount hExt
    hProb hOuter hInner hOne hκ C bound hFinite
  let J := Child (base ^ level)
  let sites (p : P) := p.val.val.support.toFinset
  let valid (p : P) (a : J → A) := ∀ l ∈ sites p, home (a l) = l
  let targets (p : P) (e : Fin p.val.val.length) := target (deletionAcceptedOrderedSites p e.castSucc)
  let tilt (two : Bool) (p : P) (a : J → A) :=
    if h : valid p a then deletionAcceptedEdgeTilt p a home two (a (site two)) ⟨rfl, h⟩ f (targets p) else f
  let R (two : Bool) (p : P) (a : J → A) := if valid p a then
    deletionSectionLikelihood (fun _ : A ↦ μ) ((sites p).image a) W (deletionFrozenTorusWeight b.side s fixed center (tilt two p a))
    else fun _ ↦ 1
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hη₀ : 0 ≤ η := by dsimp [η]; positivity
  obtain ⟨hD, _, hSmall, hLoss, hηHalf⟩ := deletionRouteExteriorRatio_bounds hM (zero_le_one.trans hG)
    hv hOuter hInner hOne
  have hη₁ : η < 1 := hηHalf.trans_lt (by norm_num)
  have hTarget (p : P) (a : J → A) (h : valid p a) (e : Fin p.val.val.length) :
      Measurable (targets p e) ∧ (∫ u, targets p e u ∂μ) = 1 ∧
        (∀ u, 0 ≤ targets p e u ∧ targets p e u ≤ M) ∧
        (∀ u, targets p e u ≤ G * f (a (deletionAcceptedOrderedSites p e.castSucc)) u ∧
          targets p e u ≤ G * f (a (deletionAcceptedOrderedSites p e.succ)) u) ∧
        (∀ u, targets p e u ≠ 0 → u ∈ deletionRetainedFixedAllowed b.side fixed center s) := by
    have hAdj := deletionAcceptedOrderedLabels_adj p a home h e
    obtain ⟨hMeas, hNorm, hUpper, hDom, hMask⟩ := hg _ _ hAdj
    have he : home (deletionAcceptedOrderedLabels p a home h e.castSucc) = deletionAcceptedOrderedSites p e.castSucc :=
      h _ (deletionAcceptedOrderedSites_mem p e.castSucc)
    rw [he] at hMeas hNorm hUpper hDom hMask
    exact ⟨hMeas, hNorm, hUpper, hDom, hMask⟩
  have hgBounds (p : P) (a : J → A) (h : valid p a) :
      DeletionGibbsUnaryBounds μ M (fun e (_ : Unit) ↦ targets p e) :=
    ⟨fun e _ ↦ (hTarget p a h e).1, fun e _ ↦ (hTarget p a h e).2.1,
      fun e _ u ↦ ((hTarget p a h e).2.2.1 u).1, fun e _ ↦ ae_of_all _ fun u ↦ ((hTarget p a h e).2.2.1 u).2⟩
  have hTilt (two : Bool) (p : P) (a : J → A) (h : valid p a) :
      DeletionGibbsUnaryBounds μ M (fun i (_ : Unit) ↦ tilt two p a i) ∧
      (∀ i ∉ (sites p).image a, tilt two p a i = f i) ∧
      tilt two p a (a (site two)) = f (a (site two)) ∧
      ∀ i u, tilt two p a i u ≤ G * f i u := by
    simpa only [tilt, dite_eq_left h] using deletionAcceptedEdgeTilt_properties μ p a home two (a (site two))
      ⟨rfl, h⟩ f (targets p) hG hf (hgBounds p a h) (fun e ↦ (hTarget p a h e).2.2.2.1)
  have hMean (two : Bool) (p : P) (a : J → A) : Integrable (R two p a) π := by
    by_cases h : valid p a
    · have hT := hTilt two p a h
      exact (by
        simpa only [R, ite_eq_left h, W, π, μA, μ, deletionFrozenTorusWeight] using
          (deletionSectionLikelihood_torus_integrable_mean_one b.side ((sites p).image a) anchor r s
            hs hsr fixed center f (tilt two p a) hT.2.1 hSupp hM hη₁ hf hT.1 hT.2.2.2
            (fun i ↦ (deletionTorusAnchorNeighbors_emb_le b.side anchor
              (⟨Subtype.val, Subtype.val_injective⟩ : ↥((sites p).image a) ↪ A) (50 * r) i).trans (hCap i.val))
            hD hSmall hLoss hProb (hExt ((sites p).image a))).1)
    · simp [R, h]
  have hNN (d' : A → Pos → ℝ) (hh : ∀ i x, 0 ≤ d' i x) (u : A → Pos) :
      0 ≤ deletionFrozenTorusWeight b.side s fixed center d' u := by
    unfold deletionFrozenTorusWeight
    rw [deletionCompleteGibbsWeight_eq_indicator]
    split
    · exact Finset.prod_nonneg fun i _ ↦ Set.indicator_nonneg (fun x _ ↦ hh i x) (u i)
    · exact le_rfl
  have hNonneg (two : Bool) (p : P) (a : J → A) : 0 ≤ᵐ[π] R two p a := by
    apply ae_of_all
    intro u
    by_cases h : valid p a
    · have hW := hNN f (fun i ↦ hf.nonneg i ())
      have hW' := hNN (tilt two p a) (fun i ↦ (hTilt two p a h).1.nonneg i ())
      simp only [R, ite_eq_left h, deletionSectionLikelihood]
      exact mul_nonneg (div_nonneg (integral_nonneg fun _ ↦ hW _) (integral_nonneg fun _ ↦ hW' _))
        (div_nonneg (hW' _) (hW _))
    · simp [R, h]
  -- The conditional likelihood moment uses a pure draw at the deleted endpoint.
  have hMoment (two : Bool) (i : A) (hi : 0 < (endpoint two).toMeasure.real {i}) :
      let w₀ (d' : P × (J → A)) := acceptedRouteMass hb hAccept hChild level d'.1 *
        deletionLabelAssignmentMass (fun a ↦ (deletionConditionedSitePMF (draw d'.1) (site two) i a).toMeasure) d'.2
      let L := averagedDeletionLikelihood Finset.univ w₀ (fun d' ↦ R two d'.1 d'.2)
      Integrable (fun u ↦ (L u - 1) ^ 2) π ∧ (∫ u, (L u - 1) ^ 2 ∂π) ≤ C := by
    intro w₀ L
    let cond (p : P) := deletionConditionedSitePMF (draw p) (site two) i
    have hiSupp (p : P) : i ∈ (draw p (site two)).support := by
      rw [hEndpoint two p]
      apply ((endpoint two).mem_support_iff i).mpr
      intro hz
      exact hi.ne' (by rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hz,
        ENNReal.toReal_zero])
    have hHomeCond (p : P) (a : J) (ha : a ∈ sites p) (l : A) (hl : l ∈ (cond p a).support) : home l = a := by
      by_cases he : a = site two
      · subst a
        have hEq : l = i := by simpa [cond, deletionConditionedSitePMF, PMF.support_pure] using hl
        subst l
        exact hDraw p _ ha _ (hiSupp p)
      · exact hDraw p a ha l (by simpa only [cond, deletionConditionedSitePMF, ite_eq_right he] using hl)
    let vld (p : P) (a : J → A) := deletionValidSiteLabels (sites p) (site two) i home a
    let RR (p : P) (a : J → A) := if vld p a then
      deletionSectionLikelihood (fun _ : A ↦ μ) ((sites p).image a) W (deletionFrozenTorusWeight b.side s fixed center (tilt two p a))
      else fun _ ↦ 1
    have hMnt := deletionAcceptedTorusMixture_secondMoment_le hb hj hb30 hAccept hChild hContract b.side
      s hs hsr (site two) i home anchor hHome fixed center f hM hη₀ hηHalf hG hq cond (tilt two)
      (fun p ↦ deletionAcceptedEndpoint_mem p two) (fun p ↦ by simp [cond, deletionConditionedSitePMF]) hHomeCond
      (fun p a ha l ↦ by
        have hA := Finset.mem_erase.mp ha
        exact (by simpa only [cond, deletionConditionedSitePMF, ite_eq_right hA.1] using hAtom p a hA.2 l))
      hf hSupp (fun p a ha ↦ (hTilt two p a ha.2).1) (fun p a ha ↦ (hTilt two p a ha.2).2.1)
      (fun p a ha ↦ ha.1 ▸ (hTilt two p a ha.2).2.2.1) (fun p a ha ↦ (hTilt two p a ha.2).2.2.2)
      hCap hExt hProb hD hSmall hLoss hκ
    let L' := averagedDeletionLikelihood Finset.univ (acceptedRouteMass hb hAccept hChild level)
      (fun p ↦ deletionSampledLabelLikelihood (fun a ↦ (cond p a).toMeasure) (RR p))
    have hEq : L = L' := by
      funext u
      simp only [L, L', averagedDeletionLikelihood, Fintype.sum_prod_type, deletionSampledLabelLikelihood,
        Finset.mul_sum, ← mul_assoc]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro a _
      let m := deletionLabelAssignmentMass (fun l ↦ (cond p l).toMeasure) a
      by_cases hp : 0 < m
      · have ha : a (site two) = i := by
          have hS := deletionLabelAssignmentMass_pos_support (cond p) a hp (site two)
          simpa [cond, deletionConditionedSitePMF, PMF.support_pure] using hS
        by_cases h : valid p a
        · have hV : vld p a := ⟨ha, h⟩
          simp only [w₀, cond, R, RR, ite_eq_left h, ite_eq_left hV]
        · have hV : ¬ vld p a := fun hh ↦ h hh.2
          simp only [w₀, cond, R, RR, ite_eq_right h, ite_eq_right hV]
      · have hm : m = 0 := le_antisymm (le_of_not_gt hp) (deletionLabelAssignmentMass_nonneg _ _)
        change (acceptedRouteMass hb hAccept hChild level p * m) * R two p a u =
          (acceptedRouteMass hb hAccept hChild level p * m) * RR p a u
        rw [hm, mul_zero, zero_mul, zero_mul]
    rw [hEq]
    exact hMnt.2
  let δ := ENNReal.ofReal (6 * M * (d : ℝ) * v)
  let ε := (M / D) * (d : ℝ) * v
  have hMiddle (p : P) (a : J → A)
      (hW : 0 < acceptedRouteMass hb hAccept hChild level p *
        deletionLabelAssignmentMass (fun j ↦ (draw p j).toMeasure) a) :
      let π₁ := π.withDensity (fun u ↦ ENNReal.ofReal (R false p a u))
      let π₂ := π.withDensity (fun u ↦ ENNReal.ofReal (R true p a u))
      let hπ₁ := isFiniteMeasure_withDensity_ofReal (hMean false p a).2
      let hπ₂ := isFiniteMeasure_withDensity_ofReal (hMean true p a).2
      (@deletionCanonicalUniformRouteLaw A b t k (a (site false)) held z recorded π₁ hπ₁ -
        @deletionCanonicalUniformRouteLaw A b t k (a (site true)) held z recorded π₂ hπ₂).totalVariation Set.univ ≤ δ := by
    intro π₁ π₂ hπ₁ hπ₂
    have hMass := pos_of_mul_pos_right hW (acceptedRouteMass_nonneg hb hAccept hChild level p)
    have ha : valid p a := fun l hl ↦ hDraw p l hl (a l) (deletionLabelAssignmentMass_pos_support _ a hMass l)
    let mark := deletionAcceptedOrderedLabels p a home ha
    have hS : deletionOrderedRouteSupport mark = (sites p).image a := deletionAcceptedOrderedLabels_range p a home ha
    have hFirst : mark 0 = a (site false) := by
      change a (p.val.val.getVert 0) = _
      rw [p.val.val.getVert_zero]
      rfl
    have hLast : mark (Fin.last p.val.val.length) = a (site true) := by
      change a (p.val.val.getVert p.val.val.length) = _
      rw [p.val.val.getVert_length]
      rfl
    obtain ⟨hP₁, hP₂, hCompare⟩ := deletionCanonicalActualMaskedRouteTilts_totalVariation_le b t mark k held z recorded
      fixed center anchor f (targets p) hs hsr hM hG hf (hgBounds p a ha) hfPoint hSupp
      (fun e ↦ (hTarget p a ha e).2.2.2.1) (fun e ↦ (hTarget p a ha e).2.2.2.2)
      hCap hCount hη₁ hD hSmall hLoss hProb
    have hFinal := hCompare.trans (ENNReal.ofReal_le_ofReal (deletionRouteEndpointPenalty_le hM hv hOuter hInner))
    have hR₁ : R false p a = deletionSectionLikelihood (fun _ : A ↦ μ) (deletionOrderedRouteSupport mark) W
        (deletionFrozenTorusWeight b.side s fixed center (deletionRouteChange1 mark f (targets p))) := by
      simp only [R, tilt, deletionAcceptedEdgeTilt, ite_eq_left ha, dite_eq_left ha, Bool.false_eq_true, ite_false, hS]
      rfl
    have hR₂ : R true p a = deletionSectionLikelihood (fun _ : A ↦ μ) (deletionOrderedRouteSupport mark) W
        (deletionFrozenTorusWeight b.side s fixed center (deletionRouteChange2 mark f (targets p))) := by
      simp only [R, tilt, deletionAcceptedEdgeTilt, ite_eq_left ha, dite_eq_left ha, ite_true, hS]
      rfl
    let Q₁ := π.withDensity (fun u ↦ ENNReal.ofReal
      (deletionSectionLikelihood (fun _ : A ↦ μ) (deletionOrderedRouteSupport mark) W
        (deletionFrozenTorusWeight b.side s fixed center (deletionRouteChange1 mark f (targets p))) u))
    let Q₂ := π.withDensity (fun u ↦ ENNReal.ofReal
      (deletionSectionLikelihood (fun _ : A ↦ μ) (deletionOrderedRouteSupport mark) W
        (deletionFrozenTorusWeight b.side s fixed center (deletionRouteChange2 mark f (targets p))) u))
    have he₁ : π₁ = Q₁ := by dsimp only [π₁, Q₁]; rw [hR₁]
    have he₂ : π₂ = Q₂ := by dsimp only [π₂, Q₂]; rw [hR₂]
    have hRead₁ := @deletionCanonicalUniformRouteLaw_congr A b t k _ _ hFirst.symm held z recorded π₁ Q₁ hπ₁ hP₁ he₁
    have hRead₂ := @deletionCanonicalUniformRouteLaw_congr A b t k _ _ hLast.symm held z recorded π₂ Q₂ hπ₂ hP₂ he₂
    rw [hRead₁, hRead₂]
    exact hFinal
  let := hProb
  exact canonicalSubperiodAcceptedStratum_totalVariation_le b t hb hAccept (Nat.succ_le_of_lt hj) hChild
    k held z recorded π site endpoint draw hEndpoint R hMean hNonneg (fun _ ↦ C) δ hMoment hMiddle

end
end BoseEinstein
