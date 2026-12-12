import BoseEinstein.DeletionTransportMutualArmBridge
import BoseEinstein.OpenArmCanonicalEndpointModel

/-! # The physical mutual deficit of two normalized arm laws -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge
open scoped ENNReal

noncomputable section

private abbrev ArmPath (L : SideLength) := ConfigurationPath 1 L

/-- Both physical pair weights equal one in the absence of contact. The
soft comparison measure only charges the admitted equal-phase slices. -/
theorem openArmCanonicalPairDeficit_eq_zero_of_notMem_contact (L : SideLength)
    (interaction : Interaction) (times : OpenArmComparisonTimes)
    (hPhase : ∀ᵐ τ ∂times.phase, ∃ n, τ ∈ times.overlap n)
    (γ : ArmPath L × ArmPath L)
    (hAvoid : γ ∉ openArmCanonicalContact L times.overlap (confinementRange interaction)) :
    openArmCanonicalPairDeficit L interaction times.overlap times.phase γ = 0 := by
  cases interaction with
  | hardSphere a =>
    change 1 - (openArmCanonicalContact L times.overlap a.val)ᶜ.indicator (fun _ ↦ (1 : ℝ)) γ = 0
    rw [indicator_of_mem hAvoid, sub_self]
  | bounded w =>
    have hAction : openArmCanonicalSoftAction L w times.phase γ = 0 := by
      calc
        _ = ∫ _ : Time × Time, (0 : ℝ) ∂times.phase := by
          unfold openArmCanonicalSoftAction
          apply integral_congr_ae
          filter_upwards [hPhase] with τ hτ
          obtain ⟨n, hn⟩ := hτ
          exact boundedRepulsion_periodize_eq_zero_of_range_lt L w _ _
            (lt_of_not_ge fun hc ↦ hAvoid ⟨n, τ, hn, hc⟩)
        _ = 0 := integral_zero _ _
    simp [openArmCanonicalPairDeficit, openArmCanonicalPairWeight, hAction]

/-- Two confined arms have zero mutual deficit whenever the separation
of their anchors exceeds the sum of their confinement radii and the range. -/
theorem openArmCanonicalPairDeficit_eq_zero_of_anchorDistance (L : SideLength)
    (interaction : Interaction) (times : OpenArmComparisonTimes)
    (hPhase : ∀ᵐ τ ∂times.phase, ∃ n, τ ∈ times.overlap n)
    (γ : ArmPath L × ArmPath L) (a₁ a₂ : Torus L) {R₁ R₂ : ℝ}
    (h₁ : γ.1 ∈ deletionArmConfined L a₁ R₁) (h₂ : γ.2 ∈ deletionArmConfined L a₂ R₂)
    (hDist : R₁ + R₂ + confinementRange interaction < torusDistance L a₁ a₂) :
    openArmCanonicalPairDeficit L interaction times.overlap times.phase γ = 0 := by
  apply openArmCanonicalPairDeficit_eq_zero_of_notMem_contact L interaction times hPhase γ
  rintro ⟨_, τ, _, hc⟩
  have hTri₁ := torusDistance_triangle L a₁ (γ.1 τ.1 0) a₂
  have hTri₂ := torusDistance_triangle L (γ.1 τ.1 0) (γ.2 τ.2 0) a₂
  rw [torusDistance_comm L (γ.2 τ.2 0) a₂] at hTri₂
  linarith only [hTri₁, hTri₂, hDist, hc, h₁ τ.1, h₂ τ.2]

/-- The mutual contact test at a particular pair of sample times. -/
def deletionArmPairBall (L : SideLength) (q : Time × Time) (δ : ℝ) :
    Set (ArmPath L × ArmPath L) :=
  {γ | torusDistance L (γ.1 q.1 0) (γ.2 q.2 0) ≤ δ}

set_option maxHeartbeats 1000000 in
theorem measurableSet_deletionArmPairBall (L : SideLength) (q : Time × Time) (δ : ℝ) :
    MeasurableSet (deletionArmPairBall L q δ) := by
  have h (s : Time) : Continuous (fun γ : ArmPath L ↦ γ s 0) :=
    (continuous_apply (0 : Fin 1) : Continuous (fun X : Fin 1 → Torus L ↦ X 0)).comp
      (continuous_eval_const s)
  have h₁ (j : Fin 3) : Continuous (fun γ : ArmPath L × ArmPath L ↦ γ.1 q.1 0 j) :=
    (continuous_apply j : Continuous (fun X : Torus L ↦ X j)).comp ((h q.1).comp continuous_fst)
  have h₂ (j : Fin 3) : Continuous (fun γ : ArmPath L × ArmPath L ↦ γ.2 q.2 0 j) :=
    (continuous_apply j : Continuous (fun X : Torus L ↦ X j)).comp ((h q.2).comp continuous_snd)
  have hDist : Continuous (fun γ : ArmPath L × ArmPath L ↦ torusDistance L (γ.1 q.1 0) (γ.2 q.2 0)) := by
    unfold torusDistance
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ ↦ ((h₁ j).dist (h₂ j)).pow 2)
  exact measurableSet_le hDist.measurable measurable_const

/-- There is no contact in the overlapping pin buffers of a separated
pair. At any other overlap, the sample times and both modulus bounds
control the distance to a sampled contact. -/
theorem openArmCanonicalContact_subset_mutualMesh {J : Type*} (L : SideLength)
    (times : OpenArmComparisonTimes) (q : J → Time × Time) (good₁ good₂ : Set (ArmPath L))
    (pin₁ pin₂ : Bool → Time) (pos₁ pos₂ : Bool → Torus L)
    {buffer₁ buffer₂ step₁ step₂ gap radius pinError osc : ℝ} (hSep : radius + 2 * pinError < gap)
    (hCover : ∀ n τ, τ ∈ times.overlap n →
      (∃ a b, |(τ.1 : ℝ) - (pin₁ a : ℝ)| ≤ buffer₁ ∧
        |(τ.2 : ℝ) - (pin₂ b : ℝ)| ≤ buffer₂ ∧ gap ≤ torusDistance L (pos₁ a) (pos₂ b)) ∨
      ∃ j, |(τ.1 : ℝ) - ((q j).1 : ℝ)| ≤ step₁ ∧ |(τ.2 : ℝ) - ((q j).2 : ℝ)| ≤ step₂)
    (hPin₁ : ∀ γ ∈ good₁, ∀ a (s : Time), |(s : ℝ) - (pin₁ a : ℝ)| ≤ buffer₁ →
      torusDistance L (pos₁ a) (γ s 0) ≤ pinError)
    (hPin₂ : ∀ γ ∈ good₂, ∀ b (s : Time), |(s : ℝ) - (pin₂ b : ℝ)| ≤ buffer₂ →
      torusDistance L (γ s 0) (pos₂ b) ≤ pinError)
    (hStep₁ : ∀ γ ∈ good₁, ∀ s v : Time, |(s : ℝ) - (v : ℝ)| ≤ step₁ →
      torusDistance L (γ v 0) (γ s 0) ≤ osc)
    (hStep₂ : ∀ γ ∈ good₂, ∀ s v : Time, |(s : ℝ) - (v : ℝ)| ≤ step₂ →
      torusDistance L (γ s 0) (γ v 0) ≤ osc) :
    (good₁ ×ˢ good₂) ∩ openArmCanonicalContact L times.overlap radius ⊆
      ⋃ j, deletionArmPairBall L (q j) (radius + 2 * osc) := by
  rintro γ ⟨⟨hg₁, hg₂⟩, n, τ, hτ, hc⟩
  obtain ⟨a, b, ha, hb, hGap⟩ | ⟨j, h₁, h₂⟩ := hCover n τ hτ
  · have h₁ := torusDistance_triangle L (pos₁ a) (γ.1 τ.1 0) (pos₂ b)
    have h₂ := torusDistance_triangle L (γ.1 τ.1 0) (γ.2 τ.2 0) (pos₂ b)
    linarith only [hSep, hGap, h₁, h₂, hPin₁ γ.1 hg₁ a τ.1 ha, hPin₂ γ.2 hg₂ b τ.2 hb, hc]
  · apply mem_iUnion.mpr
    refine ⟨j, ?_⟩
    have h₁' := torusDistance_triangle L (γ.1 (q j).1 0) (γ.1 τ.1 0) (γ.2 (q j).2 0)
    have h₂' := torusDistance_triangle L (γ.1 τ.1 0) (γ.2 τ.2 0) (γ.2 (q j).2 0)
    change torusDistance L (γ.1 (q j).1 0) (γ.2 (q j).2 0) ≤ radius + 2 * osc
    linarith only [h₁', h₂', hStep₁ γ.1 hg₁ τ.1 (q j).1 h₁, hStep₂ γ.2 hg₂ τ.2 (q j).2 h₂, hc]

private theorem pinnedPathWeightMean_le_one {L : SideLength} {t : ℝ} (ht : 0 < t)
    {w : LabelledEndpoints ⟨1, L⟩ × ArmPath L → ℝ≥0∞} (p : LabelledEndpoints ⟨1, L⟩)
    (hw₁ : ∀ γ, w (p, γ) ≤ 1) : pinnedPathWeightMean ⟨1, L⟩ t w p ≤ 1 := by
  have := isProbabilityMeasure_freePinnedPathLaw ⟨1, L⟩ ht p
  calc
    _ ≤ ∫⁻ _ : ArmPath L, (1 : ℝ≥0∞) ∂freePinnedPathLaw ⟨1, L⟩ t p := lintegral_mono hw₁
    _ = 1 := by simp

/-- The half-kernel lower bound is the same lower bound on the mean
individual weight under the free pinned law. -/
theorem pinnedPathWeightMean_half_le_of_lowerKernel {L : SideLength} {t : ℝ} (ht : 0 < t)
    {w : LabelledEndpoints ⟨1, L⟩ × ArmPath L → ℝ≥0∞} (hw : Measurable w)
    (p : LabelledEndpoints ⟨1, L⟩)
    (hLower : bridgeEndpointKernel ⟨1, L⟩ t (fun _ ↦ 1) p * (2 : ℝ≥0∞)⁻¹ ≤
      bridgeEndpointKernel ⟨1, L⟩ t (fun γ ↦ w (p, γ)) p) :
    (2 : ℝ≥0∞)⁻¹ ≤ pinnedPathWeightMean ⟨1, L⟩ t w p := by
  let Z := bridgeEndpointKernel ⟨1, L⟩ t (fun _ ↦ 1) p
  have hZ := freeEndpointKernel_pos_ne_top ⟨1, L⟩ ht p
  rw [bridgeEndpointKernel_eq_mul_pinnedPathWeightMean ⟨1, L⟩ ht hw p] at hLower
  have h := mul_le_mul_of_nonneg_left hLower (show 0 ≤ Z⁻¹ from bot_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hZ.1.ne' hZ.2, one_mul, Z] using h

set_option maxHeartbeats 1000000 in
/-- A half-kernel lower bound lets a normalized weighted pinned law charge
each event by at most twice its free pinned probability. -/
theorem weightedPinnedPathKernel_le_two_smul_freePinnedPathLaw {L : SideLength} {t : ℝ} (ht : 0 < t)
    {w : LabelledEndpoints ⟨1, L⟩ × ArmPath L → ℝ≥0∞} (hw : Measurable w)
    (p : LabelledEndpoints ⟨1, L⟩) (hw₁ : ∀ γ, w (p, γ) ≤ 1)
    (hFrac : (2 : ℝ≥0∞)⁻¹ ≤ pinnedPathWeightMean ⟨1, L⟩ t w p) :
    weightedPinnedPathKernel ⟨1, L⟩ ht hw p ≤ (2 : ℝ≥0∞) • freePinnedPathLaw ⟨1, L⟩ t p := by
  have hPos : 0 < pinnedPathWeightMean ⟨1, L⟩ t w p := (by norm_num : (0 : ℝ≥0∞) < 2⁻¹).trans_le hFrac
  have hTop := ((pinnedPathWeightMean_le_one ht p hw₁).trans_lt ENNReal.one_lt_top).ne
  have hInv : (pinnedPathWeightMean ⟨1, L⟩ t w p)⁻¹ ≤ 2 := by
    simpa only [inv_inv] using ENNReal.inv_le_inv.mpr hFrac
  have hW : (freePinnedPathLaw ⟨1, L⟩ t p).withDensity (fun γ ↦ w (p, γ)) ≤
      freePinnedPathLaw ⟨1, L⟩ t p := by
    calc
      _ ≤ (freePinnedPathLaw ⟨1, L⟩ t p).withDensity 1 := withDensity_mono (ae_of_all _ hw₁)
      _ = _ := withDensity_one
  rw [weightedPinnedPathKernel_apply ⟨1, L⟩ ht hw p hPos.ne' hTop]
  intro S
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul' hInv (hW S)

private theorem weightedPinnedPathKernel_ae_mem {L : SideLength} {t : ℝ} (ht : 0 < t)
    {w : LabelledEndpoints ⟨1, L⟩ × ArmPath L → ℝ≥0∞} (hw : Measurable w)
    (p : LabelledEndpoints ⟨1, L⟩) (hw₁ : ∀ γ, w (p, γ) ≤ 1)
    (hFrac : (2 : ℝ≥0∞)⁻¹ ≤ pinnedPathWeightMean ⟨1, L⟩ t w p)
    {good : Set (ArmPath L)} (hGood : MeasurableSet good) (hSupp : ∀ γ ∉ good, w (p, γ) = 0) :
    ∀ᵐ γ ∂weightedPinnedPathKernel ⟨1, L⟩ ht hw p, γ ∈ good := by
  have hPos : 0 < pinnedPathWeightMean ⟨1, L⟩ t w p := (by norm_num : (0 : ℝ≥0∞) < 2⁻¹).trans_le hFrac
  have hTop := ((pinnedPathWeightMean_le_one ht p hw₁).trans_lt ENNReal.one_lt_top).ne
  rw [ae_iff]
  change weightedPinnedPathKernel ⟨1, L⟩ ht hw p goodᶜ = 0
  rw [weightedPinnedPathKernel_apply ⟨1, L⟩ ht hw p hPos.ne' hTop, Measure.smul_apply,
    withDensity_apply _ hGood.compl, smul_eq_mul]
  have hI : ∫⁻ γ in goodᶜ, w (p, γ) ∂freePinnedPathLaw ⟨1, L⟩ t p = 0 := by
    rw [← lintegral_zero (μ := (freePinnedPathLaw ⟨1, L⟩ t p).restrict goodᶜ)]
    exact lintegral_congr_ae ((ae_restrict_mem hGood.compl).mono hSupp)
  rw [hI, mul_zero]

/-- Under the independent normalized arm laws, a sample has small contact
probability if either of its two times is outside the pin buffers. -/
theorem weightedPinnedPathKernel_prod_deletionArmPairBall_le {L : SideLength} {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (p₁ p₂ : LabelledEndpoints ⟨1, L⟩)
    {w₁ w₂ : LabelledEndpoints ⟨1, L⟩ × ArmPath L → ℝ≥0∞} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (hW₁ : ∀ γ, w₁ (p₁, γ) ≤ 1) (hW₂ : ∀ γ, w₂ (p₂, γ) ≤ 1)
    (hFrac₁ : (2 : ℝ≥0∞)⁻¹ ≤ pinnedPathWeightMean ⟨1, L⟩ t₁ w₁ p₁)
    (hFrac₂ : (2 : ℝ≥0∞)⁻¹ ≤ pinnedPathWeightMean ⟨1, L⟩ t₂ w₂ p₂)
    (z : Torus L) {R δ b : ℝ} (hSide : 2 * R ≤ L.val / 2)
    (hConf₁ : ∀ γ ∉ deletionArmConfined L z R, w₁ (p₁, γ) = 0)
    (hConf₂ : ∀ γ ∉ deletionArmConfined L z R, w₂ (p₂, γ) = 0)
    (q : Time × Time) (hδ : 0 ≤ δ) (hb : 0 < b)
    (hVar : b ≤ (legVariance t₁ q.1 : ℝ) ∨ b ≤ (legVariance t₂ q.2 : ℝ)) :
    ((weightedPinnedPathKernel ⟨1, L⟩ ht₁ hw₁ p₁).prod (weightedPinnedPathKernel ⟨1, L⟩ ht₂ hw₂ p₂))
      (deletionArmPairBall L q δ) ≤ 2 * ENNReal.ofReal ((2 * δ * (Real.sqrt (2 * Real.pi * b))⁻¹) ^ 3) := by
  let ν₁ := weightedPinnedPathKernel ⟨1, L⟩ ht₁ hw₁ p₁
  let ν₂ := weightedPinnedPathKernel ⟨1, L⟩ ht₂ hw₂ p₂
  let _ : IsProbabilityMeasure ν₁ := (weightedPinnedPathKernel_isMarkov ⟨1, L⟩ ht₁ hw₁).isProbabilityMeasure p₁
  let _ : IsProbabilityMeasure ν₂ := (weightedPinnedPathKernel_isMarkov ⟨1, L⟩ ht₂ hw₂).isProbabilityMeasure p₂
  let C := deletionArmConfined L z R
  let M := ENNReal.ofReal ((2 * δ * (Real.sqrt (2 * Real.pi * b))⁻¹) ^ 3)
  have hMeas : MeasurableSet C := measurableSet_deletionArmConfined L z R
  have ha₁ : ∀ᵐ γ ∂ν₁, γ ∈ C := weightedPinnedPathKernel_ae_mem ht₁ hw₁ p₁ hW₁ hFrac₁ hMeas hConf₁
  have ha₂ : ∀ᵐ γ ∂ν₂, γ ∈ C := weightedPinnedPathKernel_ae_mem ht₂ hw₂ p₂ hW₂ hFrac₂ hMeas hConf₂
  have hAe₁ (S : Set (ArmPath L)) : ν₁ S = ν₁ (C ∩ S) := by
    apply measure_congr
    filter_upwards [ha₁] with γ hγ
    change (γ ∈ S) = (γ ∈ C ∩ S)
    simp [hγ]
  have hAe₂ (S : Set (ArmPath L)) : ν₂ S = ν₂ (C ∩ S) := by
    apply measure_congr
    filter_upwards [ha₂] with γ hγ
    change (γ ∈ S) = (γ ∈ C ∩ S)
    simp [hγ]
  change (ν₁.prod ν₂) (deletionArmPairBall L q δ) ≤ 2 * M
  rcases hVar with hVar | hVar
  · have hDom := weightedPinnedPathKernel_le_two_smul_freePinnedPathLaw ht₁ hw₁ p₁ hW₁ hFrac₁
    rw [Measure.prod_apply_symm (measurableSet_deletionArmPairBall L q δ)]
    calc
      _ ≤ ∫⁻ _γ, 2 * M ∂ν₂ := by
        apply lintegral_mono_ae
        filter_upwards [ha₂] with γ hγ
        rw [hAe₁]
        change ν₁ (C ∩ {ω | torusDistance L (ω q.1 0) (γ q.2 0) ≤ δ}) ≤ _
        exact (hDom _).trans (mul_le_mul_of_nonneg_left
          (freePinnedPathLaw_deletionArmConfinedBall_le L ht₁ p₁ z _ hSide (hγ q.2) q.1 hδ hb hVar) bot_le)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  · have hDom := weightedPinnedPathKernel_le_two_smul_freePinnedPathLaw ht₂ hw₂ p₂ hW₂ hFrac₂
    rw [Measure.prod_apply (measurableSet_deletionArmPairBall L q δ)]
    calc
      _ ≤ ∫⁻ _γ, 2 * M ∂ν₁ := by
        apply lintegral_mono_ae
        filter_upwards [ha₁] with γ hγ
        rw [hAe₂]
        change ν₂ (C ∩ {ω | torusDistance L (γ q.1 0) (ω q.2 0) ≤ δ}) ≤ _
        simp_rw [torusDistance_comm L (γ q.1 0)]
        exact (hDom _).trans (mul_le_mul_of_nonneg_left
          (freePinnedPathLaw_deletionArmConfinedBall_le L ht₂ p₂ z _ hSide (hγ q.1) q.2 hδ hb hVar) bot_le)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]

set_option maxHeartbeats 1400000 in
/-- The actual hard or soft deficit under two independently sampled
canonical individual laws is bounded by the contact mesh cost. -/
theorem integral_weightedPinnedPathKernel_mutualDeficit_le {J : Type*} [Fintype J] {L : SideLength}
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (p₁ p₂ : LabelledEndpoints ⟨1, L⟩)
    {w₁ w₂ : LabelledEndpoints ⟨1, L⟩ × ArmPath L → ℝ≥0∞} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (hW₁ : ∀ γ, w₁ (p₁, γ) ≤ 1) (hW₂ : ∀ γ, w₂ (p₂, γ) ≤ 1)
    (hFrac₁ : (2 : ℝ≥0∞)⁻¹ ≤ pinnedPathWeightMean ⟨1, L⟩ t₁ w₁ p₁)
    (hFrac₂ : (2 : ℝ≥0∞)⁻¹ ≤ pinnedPathWeightMean ⟨1, L⟩ t₂ w₂ p₂)
    (z : Torus L) {R δ b : ℝ} (hSide : 2 * R ≤ L.val / 2)
    (good₁ good₂ : Set (ArmPath L)) (hGood₁ : MeasurableSet good₁) (hGood₂ : MeasurableSet good₂)
    (hConf₁ : good₁ ⊆ deletionArmConfined L z R) (hConf₂ : good₂ ⊆ deletionArmConfined L z R)
    (hSupp₁ : ∀ γ ∉ good₁, w₁ (p₁, γ) = 0) (hSupp₂ : ∀ γ ∉ good₂, w₂ (p₂, γ) = 0)
    (interaction : Interaction) (times : OpenArmComparisonTimes)
    (hPhase : ∀ᵐ τ ∂times.phase, ∃ n, τ ∈ times.overlap n)
    (q : J → Time × Time) (hδ : 0 ≤ δ) (hb : 0 < b)
    (hVar : ∀ j, b ≤ (legVariance t₁ (q j).1 : ℝ) ∨ b ≤ (legVariance t₂ (q j).2 : ℝ))
    (hCover : (good₁ ×ˢ good₂) ∩ openArmCanonicalContact L times.overlap (confinementRange interaction) ⊆
      ⋃ j, deletionArmPairBall L (q j) δ) :
    let ν₁ := weightedPinnedPathKernel ⟨1, L⟩ ht₁ hw₁ p₁
    let ν₂ := weightedPinnedPathKernel ⟨1, L⟩ ht₂ hw₂ p₂
    (∫ γ, openArmCanonicalPairDeficit L interaction times.overlap times.phase γ ∂(ν₁.prod ν₂)) ≤
      (Fintype.card J : ℝ) * (2 * (2 * δ * (Real.sqrt (2 * Real.pi * b))⁻¹) ^ 3) := by
  intro ν₁ ν₂
  let _ : IsProbabilityMeasure ν₁ := (weightedPinnedPathKernel_isMarkov ⟨1, L⟩ ht₁ hw₁).isProbabilityMeasure p₁
  let _ : IsProbabilityMeasure ν₂ := (weightedPinnedPathKernel_isMarkov ⟨1, L⟩ ht₂ hw₂).isProbabilityMeasure p₂
  let ν := ν₁.prod ν₂
  let S (j : J) := deletionArmPairBall L (q j) δ
  let D := openArmCanonicalPairDeficit L interaction times.overlap times.phase
  let M := 2 * (2 * δ * (Real.sqrt (2 * Real.pi * b))⁻¹) ^ 3
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have := times.sfinite_phase
  have hD : Measurable D := measurable_openArmCanonicalPairDeficit L interaction times.closed_overlap times.phase
  have hD₀ (γ : ArmPath L × ArmPath L) : 0 ≤ D γ :=
    (openArmCanonicalPairDeficit_mem_Icc L interaction times.overlap times.phase γ).1
  have hD₁ (γ : ArmPath L × ArmPath L) : D γ ≤ 1 :=
    (openArmCanonicalPairDeficit_mem_Icc L interaction times.overlap times.phase γ).2
  have hInt : Integrable D ν := (integrable_const (1 : ℝ)).mono' hD.aestronglyMeasurable
    (ae_of_all _ fun γ ↦ by rw [Real.norm_of_nonneg (hD₀ γ)]; exact hD₁ γ)
  have ha₁ : ∀ᵐ γ ∂ν₁, γ ∈ good₁ := weightedPinnedPathKernel_ae_mem ht₁ hw₁ p₁ hW₁ hFrac₁ hGood₁ hSupp₁
  have ha₂ : ∀ᵐ γ ∂ν₂, γ ∈ good₂ := weightedPinnedPathKernel_ae_mem ht₂ hw₂ p₂ hW₂ hFrac₂ hGood₂ hSupp₂
  have ha : ∀ᵐ γ ∂ν, γ ∈ good₁ ×ˢ good₂ :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hGood₁.prod hGood₂)).mpr
      (ha₁.mono fun _ h₁ ↦ ha₂.mono fun _ h₂ ↦ ⟨h₁, h₂⟩)
  have hS : MeasurableSet (⋃ j, S j) := MeasurableSet.iUnion fun j ↦
    measurableSet_deletionArmPairBall L (q j) δ
  have hEach (j : J) : ν.real (S j) ≤ M := by
    have h := weightedPinnedPathKernel_prod_deletionArmPairBall_le ht₁ ht₂ p₁ p₂ hw₁ hw₂ hW₁ hW₂
      hFrac₁ hFrac₂ z hSide (fun γ hγ ↦ hSupp₁ γ fun ha ↦ hγ (hConf₁ ha))
        (fun γ hγ ↦ hSupp₂ γ fun ha ↦ hγ (hConf₂ ha)) (q j) hδ hb (hVar j)
    have h' : ν (S j) ≤ ENNReal.ofReal M := by simpa only [M, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat] using h
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h').trans_eq (ENNReal.toReal_ofReal hM)
  calc
    _ ≤ ∫ γ, (⋃ j, S j).indicator (fun _ ↦ (1 : ℝ)) γ ∂ν := by
      apply integral_mono_ae hInt ((integrable_const (1 : ℝ)).indicator hS)
      filter_upwards [ha] with γ hγ
      by_cases hs : γ ∈ ⋃ j, S j
      · rw [indicator_of_mem hs]
        exact hD₁ γ
      · rw [indicator_of_notMem hs]
        exact (openArmCanonicalPairDeficit_eq_zero_of_notMem_contact L interaction times hPhase γ
          (fun hc ↦ hs (hCover ⟨hγ, hc⟩))).le
    _ = ν.real (⋃ j, S j) := by rw [integral_indicator_const _ hS, smul_eq_mul, mul_one]
    _ ≤ ∑ j, ν.real (S j) := measureReal_iUnion_fintype_le S
    _ ≤ ∑ _j : J, M := Finset.sum_le_sum fun j _ ↦ hEach j
    _ = _ := by simp [M, nsmul_eq_mul]

/-- The mutual mesh cost is of order `u^(11/40)` for the manuscript's
mesh count, padded contact radius and interior variance threshold. -/
theorem deletionMutualArmMeshCost_le_dilute {u A B δ n : ℝ} (hu : 0 < u) (hδ : 0 ≤ δ)
    (hn : 0 ≤ n) (hRadius : δ ≤ A * u ^ (4 / 5 : ℝ))
    (hCount : n ≤ B * u ^ (-(7 / 4) : ℝ)) :
    n * (2 * (2 * δ * (Real.sqrt (2 * Real.pi * u ^ (1 / 4 : ℝ)))⁻¹) ^ 3) ≤
      (2 * B * (2 * A * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * u ^ (11 / 40 : ℝ) := by
  let C := (Real.sqrt (2 * Real.pi * u ^ (1 / 4 : ℝ)))⁻¹
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hLarge : 0 ≤ B * u ^ (-(7 / 4) : ℝ) := hn.trans hCount
  calc
    _ ≤ (B * u ^ (-(7 / 4) : ℝ)) * (2 * (2 * (A * u ^ (4 / 5 : ℝ)) * C) ^ 3) :=
      mul_le_mul hCount
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRadius (by norm_num)) hC) 3) (by norm_num))
        (by positivity) hLarge
    _ = _ := by
      have hSqrt : Real.sqrt (2 * Real.pi * u ^ (1 / 4 : ℝ)) =
          Real.sqrt (2 * Real.pi) * u ^ (1 / 8 : ℝ) := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le]
        norm_num
      have hRadius' : 2 * (A * u ^ (4 / 5 : ℝ)) * C =
          (2 * A * (Real.sqrt (2 * Real.pi))⁻¹) * u ^ (27 / 40 : ℝ) := by
        dsimp only [C]
        rw [hSqrt, mul_inv_rev, ← Real.rpow_neg hu.le]
        calc
          _ = (2 * A * (Real.sqrt (2 * Real.pi))⁻¹) * (u ^ (4 / 5 : ℝ) * u ^ (-(1 / 8) : ℝ)) := by ring
          _ = _ := by rw [← Real.rpow_add hu]; norm_num
      rw [hRadius', mul_pow]
      calc
        _ = (2 * B * (2 * A * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) *
            (u ^ (-(7 / 4) : ℝ) * (u ^ (27 / 40 : ℝ)) ^ 3) := by ring
        _ = _ := by rw [← Real.rpow_mul_natCast hu.le, ← Real.rpow_add hu]; norm_num

end
end BoseEinstein
