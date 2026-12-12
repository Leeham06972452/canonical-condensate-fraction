import BoseEinstein.CanonicalAnnularSaturation
import BoseEinstein.SharpScatteringHardSphereComparison

/-! # Finite canonical scattering budgets in the original scaling -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace
open private tendsto_volumeThenDilute_fst from BoseEinstein.CanonicalTerminalShortCycleThermodynamic

noncomputable section

private theorem same_boundedRepulsion {v w : BoundedRepulsion}
    (hValue : v.value = w.value) (hRange : v.range = w.range) : v = w := by
  cases v
  cases w
  cases hValue
  cases hRange
  rfl

private theorem densityDilationScale_eq {ρ : ℝ} (hρ : 0 < ρ) :
    (densityDilationScale hρ).val = ρ ^ (1 / 3 : ℝ) := by
  change (ρ ^ (-(1 / 3 : ℝ)))⁻¹ = _
  rw [Real.rpow_neg hρ.le, inv_inv]

private theorem bounded_densityDilation_eq_localTorusScaled (v : BoundedRepulsion)
    {ρ u : ℝ} (hρ : 0 < ρ) (hu : 0 < u) (hU : u = ρ ^ (1 / 3 : ℝ) * v.scatteringLength) :
    (Interaction.bounded v).densityDilation hρ = .bounded (v.localTorusScaled (div_pos hu v.scatteringLength_pos)) := by
  let s := densityDilationScale hρ
  have hS : u / v.scatteringLength = s.val := by
    rw [hU, mul_div_cancel_right₀ _ v.scatteringLength_pos.ne', densityDilationScale_eq hρ]
  change Interaction.bounded (v.canonicalDilation s (canonicalKineticDilationAmplitude s)) = _
  congr 1
  apply same_boundedRepulsion
  · funext x
    change (s.val ^ 2)⁻¹ * v.value (s.val⁻¹ • x) =
      ((u / v.scatteringLength) ^ 2)⁻¹ * v.radialValue (‖x‖ / (u / v.scatteringLength))
    have hn : ‖s.val⁻¹ • x‖ = ‖x‖ / s.val := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr s.property.le), div_eq_mul_inv, mul_comm]
    rw [hS, ← v.radialValue_norm (s.val⁻¹ • x), hn]
  · change s.val * v.range = (u / v.scatteringLength) * v.range
    rw [hS]

private theorem hardSphere_densityDilation_eq_radius (a : SideLength) {ρ u : ℝ}
    (hρ : 0 < ρ) (hu : 0 < u) (hU : u = ρ ^ (1 / 3 : ℝ) * a.val) :
    (Interaction.hardSphere a).densityDilation hρ = .hardSphere ⟨u, hu⟩ := by
  apply congrArg Interaction.hardSphere (Subtype.ext ?_)
  change (densityDilationScale hρ).val * a.val = u
  rw [densityDilationScale_eq hρ, hU]

theorem canonicalPhysicalAnnularShellMean_nonneg (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {l : ℝ} (hl : 0 < l) :
    0 ≤ canonicalPhysicalAnnularShellMean b v T hZ hl := by
  let s := canonicalPhysicalSectorTrial b v T hZ
  unfold canonicalPhysicalAnnularShellMean SectorSpectralTrial.sharpScatteringObservableMean
  apply tsum_nonneg
  intro i
  apply mul_nonneg (s.weight_nonneg i)
  rw [annularScatteringWindowOperator, isolatedShellSectorOperator_quadratic]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem exists_shellAttenuation {κ a : ℝ} (hκ : 0 < κ) (hκa : κ < a) (ha : a ≤ 1) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, κ ≤ (1 - ε) ^ 2 * a := by
  let ε := (a - κ) / 4
  have hε : 0 < ε := div_pos (sub_pos.mpr hκa) (by norm_num)
  have hε₁ : ε < 1 := by dsimp only [ε]; linarith
  have hA : 0 ≤ a := hκ.le.trans hκa.le
  refine ⟨ε, ⟨hε, hε₁⟩, ?_⟩
  nlinarith only [show 4 * ε = a - κ by dsimp only [ε]; ring,
    hε.le, mul_nonneg hε.le (sub_nonneg.mpr ha), mul_nonneg (sq_nonneg ε) hA]

/-- The physical free-energy excess in manuscript units, divided by the
positive dilute scale. -/
def canonicalNormalizedScatteringExcess (b : Box) (v : Interaction) (T : Temperature) (β u : ℝ) : ℝ :=
  (rescaledKineticCoefficient * canonicalSpecificFreeEnergy b v T + idealContinuumLogPressure β / β) / u

private theorem canonicalNormalizedScatteringExcess_densityDilation (b : Box) (v : Interaction) (T : Temperature)
    {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) :
    let β := scaledInverseTemperature ρ T
    let B := scaledBox hρ b
    canonicalNormalizedScatteringExcess B (v.densityDilation hρ) (densityDilationTemperature hρ T) β u =
      (canonicalFreeEnergy b v T / (β * T.val * B.volume) + idealContinuumLogPressure β / β) / u := by
  intro β B
  rw [canonicalNormalizedScatteringExcess, canonicalSpecificFreeEnergy_densityDilation b v T hρ]

/-- The normalized excess indexed by a density parameter and an original box. -/
def canonicalOriginalScatteringExcess {ι : Type*} (v : Interaction) (ρ : ι → ℝ)
    (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature) (p : ι × Box) : ℝ :=
  canonicalNormalizedScatteringExcess (scaledBox (hρ p.1) p.2) (v.densityDilation (hρ p.1))
    (densityDilationTemperature (hρ p.1) (T p.1)) (scaledInverseTemperature (ρ p.1) (T p.1))
    ((ρ p.1) ^ (1 / 3 : ℝ) * v.scatteringLength)

theorem canonicalNormalizedScatteringExcess_upper_from_original
    {ι : Type*} {dilute : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (hρ₀ : Tendsto ρ dilute (𝓝 0)) {β₀ b₀ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : ∀ᶠ i in dilute, β₀ ≤ scaledInverseTemperature (ρ i) (T i))
    (hb : Tendsto (fun i ↦ zetaThreeHalves * (scaledInverseTemperature (ρ i) (T i)) ^ (-(3 / 2 : ℝ))) dilute (𝓝 b₀))
    (hb₀ : b₀ < 1) : ∀ ε > 0, ∀ᶠ p in volumeThenDilute dilute ρ,
      canonicalOriginalScatteringExcess v ρ hρ T p ≤ localScatteringPolynomial b₀ 1 + ε := by
  intro ε hε
  have hUp := eventually_trialUpper_original_canonicalFreeEnergy_le v ρ hρ T hρ₀ hβ₀ hβ hb hb₀
    (ε / 2) (half_pos hε)
  have hPolynomial : Tendsto (fun b : ℝ ↦ localScatteringPolynomial b 1) (𝓝 b₀)
      (𝓝 (localScatteringPolynomial b₀ 1)) := by
    apply Continuous.tendsto
    unfold localScatteringPolynomial
    fun_prop
  have hClose := (hPolynomial.comp hb).eventually_lt_const
    (show localScatteringPolynomial b₀ 1 < localScatteringPolynomial b₀ 1 + ε / 2 by linarith)
  apply (eventually_volumeThenDilute ρ).2
  filter_upwards [hUp, hClose] with i hi hClosei
  filter_upwards [hi] with B hUpB
  rw [canonicalOriginalScatteringExcess, canonicalNormalizedScatteringExcess_densityDilation B v (T i) (hρ i)]
  refine hUpB.trans ?_
  change localScatteringPolynomial (zetaThreeHalves * scaledInverseTemperature (ρ i) (T i) ^ (-(3 / 2 : ℝ))) 1 <
    localScatteringPolynomial b₀ 1 + ε / 2 at hClosei
  linarith only [hClosei]

set_option maxHeartbeats 3000000 in
/-- Every fixed shell radius at most one has the physical sharp lower
budget, with one error constant uniform over the radii. -/
theorem canonicalNormalizedScatteringExcess_lower_from_original
    {ι κ : Type*} {dilute : Filter ι} {l : Filter κ}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (hρ₀ : Tendsto ρ dilute (𝓝 0)) {β₀ b₀ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : ∀ᶠ i in dilute, β₀ ≤ scaledInverseTemperature (ρ i) (T i))
    (hb : Tendsto (fun i ↦ zetaThreeHalves * (scaledInverseTemperature (ρ i) (T i)) ^ (-(3 / 2 : ℝ))) dilute (𝓝 b₀))
    (hb₀ : b₀ < 1) (γ : κ → ι × Box) (hγ : Tendsto γ l (volumeThenDilute dilute ρ)) :
    let i (j : κ) := (γ j).1
    let B (j : κ) := scaledBox (hρ (i j)) (γ j).2
    let w (j : κ) := v.densityDilation (hρ (i j))
    let τ (j : κ) := densityDilationTemperature (hρ (i j)) (T (i j))
    let β (j : κ) := scaledInverseTemperature (ρ (i j)) (T (i j))
    let u (j : κ) := (ρ (i j)) ^ (1 / 3 : ℝ) * v.scatteringLength
    ∀ (hZ : ∀ j, 0 < interactionPartitionFunction (B j) (w j) (τ j)),
    ∀ κ₀ : ℝ, 0 < κ₀ → κ₀ < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 0 < r), r ≤ 1 →
      ∀ᶠ j in l, κ₀ * canonicalPhysicalAnnularShellMean (B j) (w j) (τ j) (hZ j) hr -
        C * (r + (u j) ^ 2 / r ^ 3 + (u j) ^ (3 / 16 : ℝ)) ≤
        canonicalNormalizedScatteringExcess (B j) (w j) (τ j) (β j) (u j) := by
  intro i B w τ β u hZ κ₀ hκ hκ₁
  have hL : Tendsto (fun j ↦ (B j).side.val) l atTop :=
    (tendsto_scaledBox_side_volumeThenDilute dilute ρ hρ).comp hγ
  have hu₀ : Tendsto u l (𝓝 0) := by
    have hρ' := hρ₀.comp ((tendsto_volumeThenDilute_fst dilute ρ).comp hγ)
    have hPow := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ'
    simpa only [Function.comp_apply, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), zero_mul] using
      hPow.mul_const v.scatteringLength
  have hData := hγ.eventually (eventually_canonicalPhysicalWeyl_freeEnergy_inputs v ρ hρ T hρ₀ hβ₀ hβ hb hb₀)
  have hGeo (R a a₀ : ℝ) (ha : 0 < a) (ha₀ : 0 < a₀) {r : ℝ} (hr : 0 < r) :
      ∀ᶠ j in l, β₀ ≤ β j ∧ 0 < u j ∧ 1 ≤ (B j).side.val ∧ u j ≤ a₀ ∧ u j ≤ r ∧
        3 * r ≤ (B j).side.val / 2 ∧ u j ^ (-(1 / 2 : ℝ)) ≤ (B j).side.val ∧
        (u j / a) * R < r / 2 ∧ (B j).density ≤ 2 ∧
        rescaledKineticCoefficient * canonicalFreeEnergy (B j) (w j) (τ j) / (B j).volume +
          idealContinuumLogPressure (β j) / β j ≤ 3 * u j := by
    have hRad : Tendsto (fun j ↦ (u j / a) * R) l (𝓝 0) := by
      simpa only [zero_div, zero_mul] using (hu₀.div_const a).mul_const R
    filter_upwards [hData, hL.eventually_ge_atTop 1, hu₀.eventually_lt_const ha₀, hu₀.eventually_lt_const hr,
      hL.eventually_ge_atTop (6 * r), hRad.eventually_lt_const (half_pos hr)]
      with j hj hjL hjU hjr hj3 hjR
    exact ⟨hj.1, hj.2.1, hjL, hjU.le, hjr.le, by linarith only [hj3], hj.2.2.2.1, hjR,
      hj.2.2.2.2.1, by simpa only [canonicalSpecificFreeEnergy, mul_div_assoc] using hj.2.2.2.2.2⟩
  cases v with
  | bounded v =>
    obtain ⟨ε, hε, hAtt⟩ := exists_shellAttenuation hκ hκ₁ le_rfl
    obtain ⟨C, hC, u₀, hU₀, hLower⟩ := exists_sharpScattering_canonicalBounded_freeEnergy_lower v
      v.scatteringLength_pos v.scatteringLength_pos hβ₀ (D := 2) (F := 3) (by norm_num) (by norm_num) hε
    refine ⟨C, hC.le, fun {r} hr hr₁ ↦ ?_⟩
    filter_upwards [hGeo v.range v.scatteringLength u₀ v.scatteringLength_pos hU₀ hr] with j hj
    obtain ⟨hβj, huj, hL₁, huU, hur, hChart, hHeal, hRad, hρj, hG⟩ := hj
    have hEq : w j = .bounded (v.localTorusScaled (div_pos huj v.scatteringLength_pos)) :=
      bounded_densityDilation_eq_localTorusScaled v (hρ (i j)) huj rfl
    have hZj := hZ j
    have hMean := canonicalPhysicalAnnularShellMean_nonneg (B j) (w j) (τ j) hZj hr
    change κ₀ * canonicalPhysicalAnnularShellMean (B j) (w j) (τ j) hZj hr - _ ≤ _
    generalize w j = wj at hEq hZj hMean hG ⊢
    subst wj
    have h := @hLower (B j) (u j) (β j) r huj hβj hr hL₁ huU hur hr₁ hChart hHeal hRad hρj hG
    have hMul := mul_le_mul_of_nonneg_right hAtt hMean
    simp only [mul_one] at hMul
    simp only [div_self v.scatteringLength_pos.ne', mul_one] at h
    apply (sub_le_sub_right hMul _).trans
    conv_rhs => rw [canonicalNormalizedScatteringExcess, canonicalSpecificFreeEnergy, ← mul_div_assoc]
    exact h
  | hardSphere a =>
    obtain ⟨a₀, M, ha₀, hM, hRange, hGreat, hRatio⟩ := exists_boundedStepRepulsion_scatteringLength_ratio_gt a.property hκ₁
    let v := boundedStepRepulsion a₀ M ha₀ hM
    obtain ⟨ε, hε, hAtt⟩ := exists_shellAttenuation hκ hGreat hRatio.le
    obtain ⟨C, hC, u₀, hU₀, hLower⟩ := exists_sharpScattering_canonicalHardSphere_freeEnergy_lower v
      a.property (show v.range ≤ a.val from hRange.le) v.scatteringLength_pos hβ₀
      (D := 2) (F := 3) (by norm_num) (by norm_num) hε
    refine ⟨C, hC.le, fun {r} hr hr₁ ↦ ?_⟩
    filter_upwards [hGeo v.range a.val u₀ a.property hU₀ hr] with j hj
    obtain ⟨hβj, huj, hL₁, huU, hur, hChart, hHeal, hRad, hρj, hG⟩ := hj
    have hEq : w j = .hardSphere ⟨u j, huj⟩ := hardSphere_densityDilation_eq_radius a (hρ (i j)) huj rfl
    have hZj := hZ j
    have hMean := canonicalPhysicalAnnularShellMean_nonneg (B j) (w j) (τ j) hZj hr
    change κ₀ * canonicalPhysicalAnnularShellMean (B j) (w j) (τ j) hZj hr - _ ≤ _
    generalize w j = wj at hEq hZj hMean hG ⊢
    subst wj
    have h := @hLower (B j) (u j) (β j) r huj hβj hr hL₁ huU hur hr₁ hChart hHeal hRad hρj hZj hG
    apply (sub_le_sub_right (mul_le_mul_of_nonneg_right hAtt hMean) _).trans
    conv_rhs => rw [canonicalNormalizedScatteringExcess, canonicalSpecificFreeEnergy, ← mul_div_assoc]
    exact h

end
end BoseEinstein
