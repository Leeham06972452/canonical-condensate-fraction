import BoseEinstein.WarmTransportEndpointFlatnessPermitted

/-! The Gaussian variation scale independent of the cutoff multiplier. -/

namespace BoseEinstein

open MeasureTheory Set ProbabilityTheory OpenArmFreezeContext MarkedSegment
open scoped ENNReal BigOperators Classical

open private exists_freeTorusHeatKernel_fixedSide_bound from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss
open private torusLocalPosition_coord_projects from BoseEinstein.DeletionTransportPhysicalTerminalPair
open private crossedRootAnchor from BoseEinstein.OpenArmWholePeriodCanonicalTerminalProfile

noncomputable section

/-- A terminal density summand with two Gaussian factors is at most the cube average
times the direct Gaussian variation, the kernel comparison ratio, and the inverse
allowed fraction of the cube. -/
private theorem deletionPairedTerminalDensity_le_mean_of_variation {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Integrable f μ)
    (hf₀ : ∀ x, 0 ≤ f x) {G : Set X} (hG : MeasurableSet G)
    {δ : ℝ} (hδ : δ < 1) (hVol : 1 - δ ≤ (μ G).toReal)
    {osc r width a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (t : Fin 2 → ℝ) (ht : ∀ i, 0 < t i) (hWidth : ∀ i, r * width ≤ osc * t i)
    (z : Fin 2 → X → EuclideanSpace ℝ (Fin 3)) (x : X)
    (hx : ∀ i, ‖z i x‖ ≤ 4 * r) (hy : ∀ i y, y ∈ G → ‖z i y‖ ≤ 4 * r)
    (hNear : ∀ i y, y ∈ G → ‖z i x - z i y‖ ≤ width)
    (hUpper : f x ≤ b * ∏ i, (deletionArmDirectGaussian (t i) (z i x)).toReal)
    (hLower : ∀ y ∈ G, a * ∏ i, (deletionArmDirectGaussian (t i) (z i y)).toReal ≤ f y) :
    f x ≤ (b * Real.exp (4 * osc) / a) / (1 - δ) * ∫ y, f y ∂μ := by
  let P (y : X) := ∏ i, (deletionArmDirectGaussian (t i) (z i y)).toReal
  let C := b * Real.exp (4 * osc) / a
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hKernel (i : Fin 2) (y : X) (h : y ∈ G) :
      (deletionArmDirectGaussian (t i) (z i x)).toReal ≤
        Real.exp (2 * osc) * (deletionArmDirectGaussian (t i) (z i y)).toReal := by
    have hPos := ht i
    have hFinite : deletionArmDirectGaussian (t i) (z i y) ≠ ⊤ := by
      rw [deletionArmDirectGaussian_eq hPos]
      exact ENNReal.ofReal_ne_top
    have hCompare₀ := deletionArmDirectGaussian_le_exp_mul hPos (z i x) (z i y) (hx i) (hy i y h) (hNear i y h)
    have hExp : (4 * r) * width / (2 * t i) ≤ 2 * osc := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * t i)).mpr
      nlinarith only [hWidth i]
    have hCompare₁ := hCompare₀.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hExp)) le_rfl)
    have hCompare := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFinite) hCompare₁
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hCompare
  have hRatio (y : X) (h : y ∈ G) : f x ≤ C * f y := by
    have hProd : P x ≤ Real.exp (4 * osc) * P y := by
      calc
        P x ≤ ∏ i : Fin 2, Real.exp (2 * osc) * (deletionArmDirectGaussian (t i) (z i y)).toReal :=
          Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) (fun i _ ↦ hKernel i y h)
        _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            pow_two, ← Real.exp_add]
          congr 2
          ring
    calc
      f x ≤ b * P x := hUpper
      _ ≤ b * (Real.exp (4 * osc) * P y) := mul_le_mul_of_nonneg_left hProd hb
      _ = C * (a * P y) := by dsimp [C]; field_simp
      _ ≤ C * f y := mul_le_mul_of_nonneg_left (hLower y h) hC
  have hI : Integrable (G.indicator (fun _ ↦ f x)) μ := (integrable_const _).indicator hG
  have hInt : f x * (1 - δ) ≤ C * ∫ y, f y ∂μ := by
    calc
      _ ≤ f x * (μ G).toReal := mul_le_mul_of_nonneg_left hVol (hf₀ x)
      _ = ∫ y, G.indicator (fun _ ↦ f x) y ∂μ := by
        rw [integral_indicator hG, setIntegral_const, measureReal_def, smul_eq_mul, mul_comm]
      _ ≤ ∫ y, C * f y ∂μ := by
        apply integral_mono hI (hf.const_mul C)
        intro y
        by_cases h : y ∈ G
        · simpa only [indicator_of_mem h] using hRatio y h
        · simpa only [indicator_of_notMem h] using mul_nonneg hC (hf₀ y)
      _ = _ := integral_const_mul C f
  calc
    f x ≤ (C * ∫ y, f y ∂μ) / (1 - δ) := (le_div_iff₀ (sub_pos.mpr hδ)).mpr hInt
    _ = _ := by dsimp [C]; ring


set_option maxHeartbeats 900000 in
/-- The upper bound applies to the actual summand throughout the cube.
The free-lift lower estimate may use any measurable permitted subset of
the cube with the stated mass. -/
private theorem warmTerminalPairedSummand_le_mean_of_permitted_variation
    (L : SideLength) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n) {w : ℝ} (hw₀ : 0 ≤ w) (hw : w < 1 / 2)
    {osc : ℝ} (t : ℝ) (ht : 0 < t) (a : Fin 2 → Torus L)
    (K : Fin 2 → Torus L → ℝ≥0∞) (hK : ∀ i, Measurable (K i))
    (A G : Set (Torus L)) (hA : MeasurableSet A) (hG : MeasurableSet G)
    {δ : ℝ} (hδ : δ < 1) (fraction : Fin 2 → ℝ) (hFraction : ∀ i, 0 < fraction i) :
    let R := torusMeshWidth L m
    let U := torusTerminalCube L site w sub
    let μ := terminalEndpointMeasure volume U
    let f := deletionTerminalPairedSummand L A K
    let D := deletionTerminalPairFactor osc (fun _ ↦ deletionTerminalWindingRemainder L t) fraction δ
    4 * R ≤ L.val / 4 → R * (2 * torusTerminalCubeWidth L m n w) ≤ osc * t →
    G ⊆ A ∩ U → 1 - δ ≤ (μ G).toReal →
    (∀ i x, x ∈ U → torusDistance L (a i) x ≤ 4 * R) →
    (∀ i x, K i x ≤ freeTorusHeatKernel L t (a i) x) →
    (∀ i x, x ∈ G →
      ENNReal.ofReal (fraction i) * deletionArmDirectGaussian t (torusLocalPosition L (a i) x) ≤ K i x) →
    Integrable f μ ∧ ∀ x ∈ U, f x ≤ D * ∫ y, f y ∂μ := by
  intro R U μ f D hSide hWidth hGA hVol hNear hUpper hLower
  have hU₀ : (volume : Measure (Torus L)) U ≠ 0 := by
    change volume (torusTerminalCube L site w sub) ≠ 0
    rw [volume_torusTerminalCube L hm hn site sub hw₀ hw.le]
    exact (ENNReal.ofReal_pos.mpr (pow_pos (torusTerminalCubeWidth_pos L hm hn hw) _)).ne'
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_terminalEndpointMeasure volume hU₀
  let z (i : Fin 2) := torusLocalPosition L (a i)
  let B : ℝ := (1 + deletionTerminalWindingRemainder L t) ^ 3
  have hB : 0 ≤ B := pow_nonneg (add_nonneg zero_le_one (deletionTerminalWindingRemainder_nonneg L ht)) _
  have hF₀ (x : Torus L) : 0 ≤ f x :=
    indicator_nonneg (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) x
  have hMeas : Measurable f :=
    (Finset.measurable_prod Finset.univ (fun i _ ↦ (hK i).ennreal_toReal)).indicator hA
  obtain ⟨H, hH, hHeat⟩ := exists_freeTorusHeatKernel_fixedSide_bound L ht
  have hKI (i : Fin 2) (y : Torus L) : K i y ≠ ∞ :=
    ne_top_of_le_ne_top hH ((hUpper i y).trans (hHeat _ _))
  have hI : Integrable f μ := by
    apply (integrable_const (∏ _ : Fin 2, H.toReal)).mono' hMeas.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (hF₀ x)]
    change A.indicator (fun x ↦ ∏ i, (K i x).toReal) x ≤ _
    refine (indicator_le_self' (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) x).trans ?_
    exact Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg)
      (fun i _ ↦ ENNReal.toReal_mono hH ((hUpper i x).trans (hHeat _ _)))
  have hLift (i : Fin 2) := terminalCube_anchorLift_bounds L site sub hw.le hSide (a i) (hNear i)
  have hUp (i : Fin 2) (x : Torus L) (hx : x ∈ U) :
      (K i x).toReal ≤ B * (deletionArmDirectGaussian t (z i x)).toReal := by
    have hFinite : deletionArmDirectGaussian t (z i x) ≠ ∞ := by
      rw [deletionArmDirectGaussian_eq ht]
      exact ENNReal.ofReal_ne_top
    have hW := freeTorusHeatKernel_le_deletionArmDirectGaussian_mul_winding L ht (a i) x (z i x)
      (torusLocalPosition_coord_projects L (a i) x) ((hLift i).1 x hx).2
    change _ ≤ deletionArmDirectGaussian t (z i x) * ENNReal.ofReal B at hW
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, mul_comm] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top hFinite ENNReal.ofReal_ne_top) ((hUpper i x).trans hW)
  have hfUp (x : Torus L) (hx : x ∈ U) :
      f x ≤ (∏ _ : Fin 2, B) * ∏ i, (deletionArmDirectGaussian t (z i x)).toReal := by
    rw [← Finset.prod_mul_distrib]
    change A.indicator (fun x ↦ ∏ i, (K i x).toReal) x ≤ _
    exact (indicator_le_self' (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) x).trans
      (Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) (fun i _ ↦ hUp i x hx))
  have hfLo (x : Torus L) (hx : x ∈ G) :
      (∏ i, fraction i) * ∏ i, (deletionArmDirectGaussian t (z i x)).toReal ≤ f x := by
    rw [← Finset.prod_mul_distrib, show f x = _ from indicator_of_mem (hGA hx).1 _]
    refine Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (hFraction i).le ENNReal.toReal_nonneg) fun i _ ↦ ?_
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hFraction i).le] using
      ENNReal.toReal_mono (hKI i x) (hLower i x hx)
  exact ⟨hI, fun x hx ↦ deletionPairedTerminalDensity_le_mean_of_variation hI hF₀ hG hδ hVol
    (Finset.prod_pos fun i _ ↦ hFraction i) (Finset.prod_nonneg fun _ _ ↦ hB) (fun _ ↦ t) (fun _ ↦ ht) (fun _ ↦ hWidth)
    z x (fun i ↦ ((hLift i).1 x hx).1) (fun i y hy ↦ ((hLift i).1 y (hGA hy).2).1)
    (fun i y hy ↦ (hLift i).2 x hx y (hGA hy).2) (hfUp x hx) hfLo⟩

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
  (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "Raw" => WholePeriodCanonicalRawBranch b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k
local notation "stitch" => WholePeriodCanonicalRawBranch.stitch
local notation "tag" => WholePeriodCanonicalRawBranch.tag
local notation "root" => OpenArmWholePeriodStitch.FreeRootTag.root
local notation "fill" => fun p : Raw ↦ OpenArmWholePeriodStitch.canonicalFreezeFill (stitch p) (root (tag p))
local notation "S" => WholePeriodCanonicalRawBranch.crossedStitch
local notation "t" => WholePeriodCanonicalRawBranch.crossedTag
local notation "K" => fun (p : Raw) a c z ↦ OpenArmWholePeriodStitch.warmTransportRootArmKernel
  (S p a c) (t p a c) v r reg clearance cap visitors (fill p) (warmTerminalCrossedRecord p a c z)
local notation "A" => fun (p : Raw) a c z ↦ deletionRetainedFixedAllowed b.side
  (Finset.univ.erase (root (t p a c)))
  (OpenArmWholePeriodStitch.openRootDeletionCenter (S p a c) (t p a c) (warmTerminalCrossedRecord p a c z)) clearance
local notation "anchor" => crossedRootAnchor b T k

set_option maxHeartbeats 1400000 in
/-- The normalized physical profile has a common terminal factor even when
each assignment needs its own exclusions for the direct lift comparison. -/
theorem warmTransportTerminalDensity_le_cubeMean_of_permitted_variation
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n)
    {w : ℝ} (hw₀ : 0 ≤ w) (hw : w < 1 / 2) {osc : ℝ}
    {δ : ℝ} (hδ : δ < 1) (fraction : Fin 2 → ℝ) (hFraction : ∀ i, 0 < fraction i)
    {q ρ : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hρ : 0 < ρ)
    (z : WholePeriodCanonicalRemainder b T k) :
    let p := rep z.1
    let R := torusMeshWidth b.side m
    let U := torusTerminalCube b.side site w sub
    let home := torusMeshCell b.side site
    let μ := terminalEndpointMeasure volume U
    let τ := wholePeriodSegmentDuration T k / 2
    let D := deletionTerminalPairFactor osc (fun _ ↦ deletionTerminalWindingRemainder b.side τ) fraction δ
    let active := fun a c ↦ z.2 ∈ wholePeriodCanonicalRetainedRootSet b T k r p a c home ∧
      ∃ x ∈ U, ((S p a c).openRootPositiveBranchWeight (t p a c) v x x r reg clearance cap visitors
        (fill p) q (t p a c).selection (warmTerminalCrossedRecord p a c z.2)).toReal ≠ 0
    r ≤ R → 4 * R ≤ b.side.val / 4 →
    R * (2 * torusTerminalCubeWidth b.side m n w) ≤ osc * τ →
    (∀ a c, active a c → ∃ G : Set X, MeasurableSet G ∧ G ⊆ (A p a c z.2) ∩ U ∧
      1 - δ ≤ (μ G).toReal ∧ ∀ i x, x ∈ G →
        ENNReal.ofReal (fraction i) * deletionArmDirectGaussian τ
          (torusLocalPosition b.side (anchor p a c i z.2) x) ≤ K p a c z.2 i x) →
    ∀ x ∈ U, warmTransportTerminalDensity b T k v r reg clearance cap visitors q home ρ (z, x) ≤
      D * warmTransportTerminalMean b T k v r reg clearance cap visitors q home U ρ z := by
  intro p R U home μ τ D active hr hSide hWidth hPermitted
  have hU : MeasurableSet U := measurableSet_torusTerminalCube b.side site w sub
  have hAE : ∀ᵐ x ∂μ, x ∈ U := by
    change μ Uᶜ = 0
    simp [μ, terminalEndpointMeasure, Measure.restrict_apply hU.compl]
  apply warmTransportTerminalDensity_le_mean_of_realProfile b T k v r reg clearance cap visitors hq hq₁ home U z hρ
  refine (warmTerminalRealProfile_le_mean_of_summands v r reg clearance cap visitors q home U z μ hAE ?_).2
  intro a c ha
  have hKeep : anchor p a c 0 z.2 ∈ home ∧
      torusDistance b.side (anchor p a c 0 z.2) (anchor p a c 1 z.2) ≤ r := ha.1
  have hNear := terminalCube_retainedAnchors_distance_le b.side hm hn site sub hw₀ hw.le
    (fun i ↦ anchor p a c i z.2) hKeep.1 (hKeep.2.trans hr)
  obtain ⟨G, hG, hAG, hVol, hLower⟩ := hPermitted a c ha
  have hDuration : (S p a c).armDuration.val = τ := p.armDuration_eq_halfSegment
  refine warmTerminalPairedSummand_le_mean_of_permitted_variation b.side hm hn site sub hw₀ hw τ
    (div_pos (wholePeriodSegmentDuration_pos T k) (by norm_num))
    (fun i ↦ anchor p a c i z.2) (K p a c z.2)
    (fun i ↦ (S p a c).measurable_warmTerminalRootArmKernel_at (t p a c) v r reg clearance cap visitors
      (fill p) (warmTerminalCrossedRecord p a c z.2) i) (A p a c z.2) G
    (measurableSet_deletionRetainedFixedAllowed b.side _ _ clearance) hG hδ fraction hFraction
    hSide hWidth hAG hVol hNear ?_ hLower
  intro i x
  rw [← hDuration]
  exact (S p a c).warmTransportRootArmKernel_le_free (t p a c) v r reg clearance cap visitors (fill p)
    (warmTerminalCrossedRecord p a c z.2) i x

end
end BoseEinstein
