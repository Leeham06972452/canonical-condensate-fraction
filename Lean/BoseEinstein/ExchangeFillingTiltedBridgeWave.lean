import BoseEinstein.CanonicalExchangeCoarseFill
import BoseEinstein.CanonicalTerminalTotalCountLimit
import BoseEinstein.ExchangeFillingTiltedShortCycles
import BoseEinstein.StaticProbeExchangePosition

/-! Transporting the exchange filling mean to the active path law. -/

namespace BoseEinstein

open Classical Filter MeasureTheory Set GoodSiteRouting
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped Topology
open private localNumber_relabelConfiguration from BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower

noncomputable section

/-- The exchange Gibbs trial in an active quarter-probe field has exactly the
same local count mean as the actual path at the phase-zero cut, including
for coarse observation regions larger than the probes. -/
theorem exists_activeQuarterProbeExchangeTerminalCountLaw (b : Box) (a : {a : ℝ // 0 < a})
    (T : Temperature) {m : ℕ} (hm : 0 < m) (S : Finset (Child m)) {ε : ℝ} (hε : 0 ≤ ε)
    (μ : ℝ) (j : Fin (b.particles + 1)) (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (hSupport : canonicalFreeEnergy b (.hardSphere a) T - μ * ((b.particles : ℝ) - j.val) ≤
      canonicalFreeEnergy (b.withParticles j) (.hardSphere a) T) :
    let radius := torusMeshWidth b.side m
    let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
    let f := inner.indicator (1 : Torus b.side → ℝ)
    let s := ε / radius ^ 2
    let B := b.withParticles j
    staticFieldMaxSectorRatio b (.hardSphere a) T f (-s) μ = staticFieldSectorRatio b (.hardSphere a) T f (-s) μ j →
    ∃ U : SectorSpectralTrial B (.hardSphere a),
      U.energy - T.val * U.entropy - canonicalFreeEnergy b (.hardSphere a) T + μ * ((b.particles : ℝ) - j.val) ∈
        Icc 0 (ε * b.density * (S.card : ℝ) * radius / 64) ∧
      ∀ {A : Set (Torus b.side)}, MeasurableSet A →
        (∫ X, (localNumber A X : ℝ) ∂U.exchangePositionMeasure) =
          ∫ p, canonicalTerminalCount B A (fun _ ↦ univ) p
            ∂canonicalStaticFieldTiltedLaw B (.hardSphere a) T f (-s) := by
  intro radius inner f s B hActive
  obtain ⟨U, hE, hTests⟩ := exists_activeQuarterProbeExchangePositionLaw b a T hm S hε μ j hZ hSupport hActive
  refine ⟨U, hE, ?_⟩
  intro A hA
  let ν := canonicalStaticFieldTiltedLaw B (.hardSphere a) T f (-s)
  let G (X : Configuration B) := (localNumber A X : ℝ)
  have hG : Measurable G := (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_localNumber hA)
  have hG₀ (X : Configuration B) : 0 ≤ G X := Nat.cast_nonneg _
  have hG₁ (X : Configuration B) : G X ≤ B.particles := by
    change (localNumber A X : ℝ) ≤ (B.particles : ℝ)
    exact_mod_cast (show localNumber A X ≤ B.particles from by
      simpa only [Fintype.card_fin] using localNumber_le_card A X)
  have hSym σ X : G (relabelConfiguration B σ X) = G X := by
    exact congrArg (fun k : ℕ ↦ (k : ℝ)) (localNumber_relabelConfiguration B A σ X)
  rw [hTests hG hG₀ hG₁ hSym false 1]
  let Q (p : CanonicalLoopSample B) := canonicalLoopHalfPath B T false p
  have hQ : ∀ᵐ p ∂ν, pathEndpoints B (Q p) = (p.2.1.1, p.2.1.2) := by
    have h := canonicalLoopHalfPath_endpoints_ae B (.hardSphere a) T false
    simp only [Bool.false_eq_true, ite_false] at h
    exact (withDensity_absolutelyContinuous _ _).ae_le h
  apply integral_congr_ae
  filter_upwards [hQ] with p hp
  rw [canonicalTerminalTotalCount_eq_localNumber]
  exact congrArg G (congrArg Prod.snd hp)

/-- Exchange filling on a sequence of trial laws bounds the actual tilted
phase-zero count whenever the active-sector position test identifies the
input mean. The normalization is the volume of the coarse region. -/
theorem eventually_exchangeFilling_tiltedTerminalCount
    (B : ℕ → Box) (v : ℕ → Interaction) (T : ℕ → Temperature)
    (A : ∀ n, Set (Torus (B n).side)) (f : ∀ n, Torus (B n).side → ℝ) (field : ℕ → ℝ)
    {d input e slope thermal err shellErr V : ℕ → ℝ} {b₀ M A₀ C δ : ℝ}
    (hδ : 0 < δ) (hGap : ∀ᶠ n in atTop, thermal n + δ ≤ 1)
    (hD : ∀ᶠ n in atTop, d n ∈ Icc 0 M)
    (hb : Tendsto thermal atTop (𝓝 b₀))
    (hs : Tendsto slope atTop (𝓝 (2 * (1 + b₀))))
    (herr : Tendsto err atTop (𝓝 0)) (hShellErr : Tendsto shellErr atTop (𝓝 0))
    (hShell : ∀ᶠ n in atTop, |d n - input n| ≤ C / A₀ + shellErr n)
    (hUpper : ∀ᶠ n in atTop,
      e n - slope n * d n ≤ localScatteringPolynomial (thermal n) 1 - slope n + C / A₀ + err n)
    (hLower : ∀ (φ : ℕ → ℕ) (d₀ : ℝ), StrictMono φ →
      Tendsto (d ∘ φ) atTop (𝓝 d₀) →
      ∀ ε > 0, ∀ᶠ n in atTop, localScatteringPolynomial b₀ d₀ - ε ≤ e (φ n))
    (hCost : C / A₀ < (δ / 4) ^ 2) (hShellCost : C / A₀ < δ / 4)
    (hInput : ∀ᶠ n in atTop, 0 < V n ∧
      input n = (∫ p, canonicalTerminalCount (B n) (A n) (fun _ ↦ univ) p
        ∂canonicalStaticFieldTiltedLaw (B n) (v n) (T n) (f n) (field n)) / V n) :
    ∀ᶠ n in atTop, (thermal n + δ / 2) * V n ≤
      ∫ p, canonicalTerminalCount (B n) (A n) (fun _ ↦ univ) p
        ∂canonicalStaticFieldTiltedLaw (B n) (v n) (T n) (f n) (field n) := by
  filter_upwards [eventually_localExchange_fill hδ hGap hD hb hs herr hShellErr hShell hUpper hLower
    hCost hShellCost, hInput] with n hFill hCount
  exact (le_div_iff₀ hCount.1).mp (hCount.2 ▸ hFill)

/-- At phase zero, subtract the actual mean of short-cycle roots from
the total mean to obtain the long-root supply. -/
theorem exchangeFilling_activeLongRootMean_lower
    (b : Box) (v : Interaction) (T : Temperature)
    {A D : Set (Torus b.side)} (hA : MeasurableSet A) (hD : MeasurableSet D)
    {s : ℝ} (hs : 0 ≤ s) (μ : ℝ) (j : Fin (b.particles + 1)) (P : ℕ)
    (hZ : 0 < interactionPartitionFunction b v T)
    (hActive : staticFieldMaxSectorRatio b v T (D.indicator 1) (-s) μ =
      staticFieldSectorRatio b v T (D.indicator 1) (-s) μ j)
    {thermal δ : ℝ}
    (hThermal : (∑ n ∈ Finset.range P,
        (freeTorusHeatKernel b.side ((n + 1 : ℕ) * T.val⁻¹) 0 0).toReal *
          Real.exp (μ * (n + 1 : ℕ) / T.val)) ≤ thermal + δ / 6) :
    let B := b.withParticles j
    let ν := canonicalStaticFieldTiltedLaw B v T (D.indicator 1) (-s)
    let V := (volume : Measure (Torus b.side)).real A
    (thermal + δ / 2) * V ≤ (∫ p, canonicalTerminalCount B A (fun _ ↦ univ) p ∂ν) →
    (δ / 3) * V ≤ ∫ p, canonicalTerminalCount B A (fun i ↦ {σ | P < rootedCycleLength σ i}) p ∂ν := by
  intro B ν V hFill
  let f := D.indicator (1 : Torus b.side → ℝ)
  have hf : Measurable f := measurable_const.indicator hD
  have hC (x : Torus b.side) : |f x| ≤ 1 := by by_cases hx : x ∈ D <;> simp [f, hx]
  have hZj : 0 < interactionPartitionFunction B v T :=
    interactionPartitionFunction_pos_of_staticFieldSectorRatio_pos b v T (f := f) (-s) μ j
      (hActive ▸ staticFieldMaxSectorRatio_pos b v T hf hC (-s) μ hZ)
  let _ := isProbabilityMeasure_canonicalLoopMeasure B v T hZj
  let _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_staticFieldTiltedLaw (canonicalLoopMeasure B v T)
      (measurable_canonicalStaticFieldOccupation B T hf) (abs_canonicalStaticFieldOccupation_le B T hC) (-s / T.val)
  let L := canonicalTerminalCount B A (fun i ↦ {σ | P < rootedCycleLength σ i})
  let S := canonicalTerminalCount B A (fun i ↦ {σ | rootedCycleLength σ i ≤ P})
  have hPartition (p : CanonicalLoopSample B) :
      canonicalTerminalCount B A (fun _ ↦ univ) p = L p + S p := by
    unfold L S canonicalTerminalCount
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : canonicalPhaseZeroPosition B i p ∈ A <;>
      by_cases hP : P < rootedCycleLength p.1 i
    all_goals
      simp [h, hP, not_le.mpr, le_of_not_gt]
  simp_rw [hPartition] at hFill
  have hLInt : Integrable L ν := canonicalTerminalCount_integrable B A hA _ ν
  have hSInt : Integrable S ν := canonicalTerminalCount_integrable B A hA _ ν
  rw [integral_add hLInt hSInt] at hFill
  have hShort : (∫ p, S p ∂ν) ≤ (thermal + δ / 6) * V := by
    refine (integral_exchangeFilling_activeShortCount_le b v T hA hD hs μ j P hZ hActive).trans ?_
    rw [mul_comm (thermal + δ / 6)]
    exact mul_le_mul_of_nonneg_left hThermal measureReal_nonneg
  change _ ≤ ∫ p, L p ∂ν
  linarith only [hFill, hShort]

end
end BoseEinstein
