import BoseEinstein.DeletionTransportMutualArmDeficit

/-! # Brownian contact mesh under domination by free pinned laws -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge
open scoped ENNReal

noncomputable section

private abbrev ArmPath (L : SideLength) := ConfigurationPath 1 L

/-- A normalized tested bridge need not be defined on the projected path
space. Domination and almost-sure confinement suffice for the mesh ball. -/
theorem prod_deletionArmPairBall_le_of_domination {L : SideLength} {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (p₁ p₂ : LabelledEndpoints ⟨1, L⟩)
    (ν₁ ν₂ : Measure (ArmPath L)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hDom₁ : ν₁ ≤ (2 : ℝ≥0∞) • freePinnedPathLaw ⟨1, L⟩ t₁ p₁)
    (hDom₂ : ν₂ ≤ (2 : ℝ≥0∞) • freePinnedPathLaw ⟨1, L⟩ t₂ p₂)
    (z : Torus L) {R δ b : ℝ} (hSide : 2 * R ≤ L.val / 2)
    (ha₁ : ∀ᵐ γ ∂ν₁, γ ∈ deletionArmConfined L z R)
    (ha₂ : ∀ᵐ γ ∂ν₂, γ ∈ deletionArmConfined L z R)
    (q : Time × Time) (hδ : 0 ≤ δ) (hb : 0 < b)
    (hVar : b ≤ (legVariance t₁ q.1 : ℝ) ∨ b ≤ (legVariance t₂ q.2 : ℝ)) :
    (ν₁.prod ν₂) (deletionArmPairBall L q δ) ≤
      2 * ENNReal.ofReal ((2 * δ * (Real.sqrt (2 * Real.pi * b))⁻¹) ^ 3) := by
  let C := deletionArmConfined L z R
  let M := ENNReal.ofReal ((2 * δ * (Real.sqrt (2 * Real.pi * b))⁻¹) ^ 3)
  have hAe₁ (S : Set (ArmPath L)) : ν₁ S = ν₁ (C ∩ S) := by
    apply measure_congr
    filter_upwards [ha₁] with γ hγ
    change γ ∈ C at hγ
    change (γ ∈ S) = (γ ∈ C ∩ S)
    simp [hγ]
  have hAe₂ (S : Set (ArmPath L)) : ν₂ S = ν₂ (C ∩ S) := by
    apply measure_congr
    filter_upwards [ha₂] with γ hγ
    change γ ∈ C at hγ
    change (γ ∈ S) = (γ ∈ C ∩ S)
    simp [hγ]
  change (ν₁.prod ν₂) (deletionArmPairBall L q δ) ≤ 2 * M
  rcases hVar with hVar | hVar
  · rw [Measure.prod_apply_symm (measurableSet_deletionArmPairBall L q δ)]
    calc
      _ ≤ ∫⁻ _γ, 2 * M ∂ν₂ := by
        apply lintegral_mono_ae
        filter_upwards [ha₂] with γ hγ
        rw [hAe₁]
        change ν₁ (C ∩ {ω | torusDistance L (ω q.1 0) (γ q.2 0) ≤ δ}) ≤ _
        exact (hDom₁ _).trans (mul_le_mul_of_nonneg_left
          (freePinnedPathLaw_deletionArmConfinedBall_le L ht₁ p₁ z _ hSide (hγ q.2) q.1 hδ hb hVar) bot_le)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  · rw [Measure.prod_apply (measurableSet_deletionArmPairBall L q δ)]
    calc
      _ ≤ ∫⁻ _γ, 2 * M ∂ν₁ := by
        apply lintegral_mono_ae
        filter_upwards [ha₁] with γ hγ
        rw [hAe₂]
        change ν₂ (C ∩ {ω | torusDistance L (γ q.1 0) (ω q.2 0) ≤ δ}) ≤ _
        simp_rw [torusDistance_comm L (γ q.1 0)]
        exact (hDom₂ _).trans (mul_le_mul_of_nonneg_left
          (freePinnedPathLaw_deletionArmConfinedBall_le L ht₂ p₂ z _ hSide (hγ q.1) q.2 hδ hb hVar) bot_le)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]


set_option maxHeartbeats 1400000 in
/-- The exact pair deficit is controlled by the whole contact mesh for
any two pinned laws with the stated domination and support. -/
theorem integral_mutualDeficit_le_of_pinned_domination {J : Type*} [Fintype J] {L : SideLength}
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (p₁ p₂ : LabelledEndpoints ⟨1, L⟩)
    (ν₁ ν₂ : Measure (ArmPath L)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hDom₁ : ν₁ ≤ (2 : ℝ≥0∞) • freePinnedPathLaw ⟨1, L⟩ t₁ p₁)
    (hDom₂ : ν₂ ≤ (2 : ℝ≥0∞) • freePinnedPathLaw ⟨1, L⟩ t₂ p₂)
    (z : Torus L) {R δ b : ℝ} (hSide : 2 * R ≤ L.val / 2)
    (good₁ good₂ : Set (ArmPath L)) (hGood₁ : MeasurableSet good₁) (hGood₂ : MeasurableSet good₂)
    (hConf₁ : good₁ ⊆ deletionArmConfined L z R) (hConf₂ : good₂ ⊆ deletionArmConfined L z R)
    (ha₁ : ∀ᵐ γ ∂ν₁, γ ∈ good₁) (ha₂ : ∀ᵐ γ ∂ν₂, γ ∈ good₂)
    (interaction : Interaction) (times : OpenArmComparisonTimes)
    (hPhase : ∀ᵐ τ ∂times.phase, ∃ n, τ ∈ times.overlap n)
    (q : J → Time × Time) (hδ : 0 ≤ δ) (hb : 0 < b)
    (hVar : ∀ j, b ≤ (legVariance t₁ (q j).1 : ℝ) ∨ b ≤ (legVariance t₂ (q j).2 : ℝ))
    (hCover : (good₁ ×ˢ good₂) ∩ openArmCanonicalContact L times.overlap (confinementRange interaction) ⊆
      ⋃ j, deletionArmPairBall L (q j) δ) :
    (∫ γ, openArmCanonicalPairDeficit L interaction times.overlap times.phase γ ∂(ν₁.prod ν₂)) ≤
      (Fintype.card J : ℝ) * (2 * (2 * δ * (Real.sqrt (2 * Real.pi * b))⁻¹) ^ 3) := by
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
  have ha : ∀ᵐ γ ∂ν, γ ∈ good₁ ×ˢ good₂ :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hGood₁.prod hGood₂)).mpr
      (ha₁.mono fun _ h₁ ↦ ha₂.mono fun _ h₂ ↦ ⟨h₁, h₂⟩)
  have hS : MeasurableSet (⋃ j, S j) := MeasurableSet.iUnion fun j ↦
    measurableSet_deletionArmPairBall L (q j) δ
  have hEach (j : J) : ν.real (S j) ≤ M := by
    have h := prod_deletionArmPairBall_le_of_domination ht₁ ht₂ p₁ p₂ ν₁ ν₂ hDom₁ hDom₂ z hSide
      (ha₁.mono fun _ h ↦ hConf₁ h) (ha₂.mono fun _ h ↦ hConf₂ h) (q j) hδ hb (hVar j)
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

end
end BoseEinstein
