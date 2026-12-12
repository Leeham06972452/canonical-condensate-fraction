import BoseEinstein.CanonicalDilationTerminalRectangles

/-! # Below-critical endpoint bounds from density-one rectangles -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

/-- Dilating to density one preserves the reduced ideal condensate fraction. -/
theorem idealFraction_densityDilationTemperature {ρ : ℝ} (hρ : 0 < ρ) (T : Temperature) :
    idealFraction 1 (densityDilationTemperature hρ T) = idealFraction ρ T := by
  have hτ : scaledInverseTemperature 1 (densityDilationTemperature hρ T) =
      scaledInverseTemperature ρ T := by
    rw [scaledInverseTemperature]
    change (4 * Real.pi) / (densityLength 1 ^ 2 *
      (scaledInverseTemperature ρ T * rescaledKineticCoefficient)⁻¹) = _
    simp only [densityLength, Real.one_rpow, one_pow, one_mul, div_inv_eq_mul, rescaledKineticCoefficient]
    rw [mul_left_comm, mul_inv_cancel₀ (by positivity : (4 * Real.pi : ℝ) ≠ 0), mul_one]
  unfold idealFraction
  rw [← scaledIdealDensity_eq one_pos, ← scaledIdealDensity_eq hρ, hτ]

/-- The finite comparison can be proved entirely on the density-one tori.
The thermodynamic and dilute filters are those of the original interaction. -/
theorem eventually_openCycleEndpointAverage_ge_of_densityUnitTerminalCubeBounds
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ atTop (𝓝[>] 0))
    {B : ℕ} (hB : 1 < B) {C c ηMax : ℝ} {L : ℕ → ℝ} {d tMax : ℝ → ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hηMax : 0 < ηMax) (hL : Tendsto L atTop atTop)
    (hd₀ : ∀ t > 0, 0 ≤ d t)
    (htMax : ∀ η ∈ Ioo (0 : ℝ) ηMax, 0 < tMax η)
    (hd : Tendsto d (𝓝[>] 0) (𝓝 0))
    (R : ℝ → ℝ → ℕ → ℝ → ℕ → Box → ℝ → ℝ)
    (hRem : ∀ η ∈ Ioo (0 : ℝ) ηMax, ∀ t ∈ Ioo (0 : ℝ) (tMax η), ∀ ζ > 0,
      CondensateScalesEventually atTop (fun i ↦ thermodynamic (ρ i)) (B : ℝ)
        fun M rNom i b r ↦ R η t M rNom i b r ∈ Ico 0 ζ)
    (hRect : ∀ η ∈ Ioo (0 : ℝ) ηMax, ∀ t ∈ Ioo (0 : ℝ) (tMax η),
      condensateTerminalMargin t < 1 / 8 →
      ∀ᶠ M : ℕ in atTop, ∀ᶠ rNom : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
        ∀ m : RoundedCondensateMesh (B : ℝ) (L i) rNom (scaledBox (hρ i) b).side.val,
          ∃ n > 0, TerminalCubeKernelLowerBound (scaledBox (hρ i) b) (v.densityDilation (hρ i))
            (densityDilationTemperature (hρ i) (T i)) m.siteCount n (condensateTerminalMargin t)
            ((idealFraction 1 (densityDilationTemperature (hρ i) (T i)) -
              (C * (η + Real.exp (-c / Real.sqrt t)) + R η t M rNom i b m.fineSide)) / (1 + d t))) :
    ∀ ε > 0, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
      ENNReal.ofReal (ρ i * (idealFraction (ρ i) (T i) - ε)) ≤ openCycleEndpointAverage b v (T i) := by
  apply eventually_openCycleEndpointAverage_ge_of_terminalCubeBounds v ρ T hρ hρ₀ hB
    (scale := fun i ↦ (densityDilationScale (hρ i)).val) (fun i ↦ (densityDilationScale (hρ i)).property)
    hC hc hηMax hL hd₀ htMax hd R hRem
  intro η hη t ht hw
  filter_upwards [hRect η hη t ht hw] with M hM
  filter_upwards [hM] with rNom hrNom
  filter_upwards [hrNom] with i hi
  filter_upwards [hi] with b hb
  have hSide : (scaledBox (hρ i) b).side.val = (densityDilationScale (hρ i)).val * b.side.val :=
    congrArg (fun b : Box ↦ b.side.val) (canonicalDilationBox_density b (hρ i)).symm
  rw [hSide] at hb
  intro m
  obtain ⟨n, hn, hLower⟩ := hb m
  rw [idealFraction_densityDilationTemperature (hρ i)] at hLower
  exact ⟨n, hn, hLower.of_densityDilation (hρ i)⟩

/-- Arbitrarily small absolute rectangle loss and trim suffice along a dilute
sequence. This form also allows the auxiliary parameters to be chosen before
stating the rectangle estimate. -/
theorem eventually_openCycleEndpointAverage_ge_of_densityUnitSmallLoss
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ atTop (𝓝[>] 0))
    {B : ℕ} (hB : 1 < B) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hRect : ∀ ζ > 0, ∃ w ∈ Icc (0 : ℝ) (min ζ (1 / 8)), ∃ rNom > 0,
      ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
        ∀ m : RoundedCondensateMesh (B : ℝ) (L i) rNom (scaledBox (hρ i) b).side.val,
          ∃ n > 0, TerminalCubeKernelLowerBound (scaledBox (hρ i) b) (v.densityDilation (hρ i))
            (densityDilationTemperature (hρ i) (T i)) m.siteCount n w
            (idealFraction 1 (densityDilationTemperature (hρ i) (T i)) - ζ)) :
    ∀ ε > 0, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
      ENNReal.ofReal (ρ i * (idealFraction (ρ i) (T i) - ε)) ≤ openCycleEndpointAverage b v (T i) := by
  intro ε hε
  let ζ := min (ε / 14) (1 / 2)
  have hζ : 0 < ζ := lt_min (by positivity) (by norm_num)
  have hζ' : ζ ≤ ε / 14 := min_le_left _ _
  have hζ₁ : ζ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨w, hw, rNom, hrNom, hLower⟩ := hRect ζ hζ
  have hB' : (1 : ℝ) < B := by exact_mod_cast hB
  have hw' : w ∈ Icc (0 : ℝ) (1 / 8) := ⟨hw.1, hw.2.trans (min_le_right _ _)⟩
  filter_upwards [hLower, (tendsto_atTop.1 hL) rNom,
    hρ₀.eventually (eventually_canonical_partition_pos v)] with i hi hLi hPi
  let S (b : Box) := (scaledBox (hρ i) b).side.val
  have hS : Tendsto S (thermodynamic (ρ i)) atTop :=
    (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  filter_upwards [hi, hPi, (tendsto_atTop.1 hS) (L i),
    eventually_condensate_sameSite_fraction_lt hS hB' hrNom hζ, eventually_particles_pos (hρ i)]
    with b hb hZ hSide hSame hN
  let e := idealFraction (ρ i) (T i)
  by_cases he : 0 ≤ e - ζ
  · obtain ⟨m⟩ := exists_roundedCondensateMesh hB' hrNom hLi hSide
    obtain ⟨n, hn, hCube⟩ := hb m
    rw [idealFraction_densityDilationTemperature (hρ i)] at hCube
    have hPhysical := hCube.of_densityDilation (hρ i)
    have hm := m.siteCount_pos (zero_lt_one.trans hB)
    have hDensity := canonicalCondensateDensity_ge_of_terminalCubeKernel b v (T i) (hZ (T i))
      ⟨0, hN⟩ hm hn hw.1 (by linarith [hw'.2]) (mul_nonneg (hρ i).le he) hPhysical
    have hSize := m.fineSide_div_side (zero_lt_one.trans hB) (scaledBox (hρ i) b).side.property
    have hSize3 : (m.fineSide / S b) ^ 3 = 1 / (m.siteCount : ℝ) ^ 3 := by
      dsimp only [S]
      rw [hSize, div_pow, one_pow]
    obtain ⟨hq, hq'⟩ := hSame _ m.fineSide_mem
    have hCoverage := condensate_coverage_lower (idealFraction_le_one (hρ i).le (T i)) hζ.le hw'
      ⟨hq, hq'.le.trans (hζ₁.trans (by norm_num))⟩ (le_refl (0 : ℝ))
    rw [hSize3, add_zero, add_zero, div_one] at hCoverage
    have hLoss : 12 * w + (m.fineSide / S b) ^ 3 + ζ ≤ ε := by
      linarith only [hw.2.trans (min_le_left _ _), hq', hζ']
    rw [hSize3] at hLoss
    have h := mul_le_mul_of_nonneg_left ((sub_le_sub_left hLoss e).trans hCoverage) (hρ i).le
    rw [← ofReal_canonicalCondensateDensity_eq_openCycleEndpointAverage b v (T i) (hZ (T i)) ⟨0, hN⟩]
    apply ENNReal.ofReal_le_ofReal
    refine h.trans ?_
    convert hDensity using 1
    ring
  · rw [ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos (hρ i).le
      (show e - ε ≤ 0 by linarith only [le_of_not_ge he, hζ', hε]))]
    exact bot_le

end
end BoseEinstein
