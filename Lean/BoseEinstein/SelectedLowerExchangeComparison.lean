import BoseEinstein.WarmSelectedQuarterFillingRegime

/-! The finite selected lower output and its common dilute limit. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- The data exposed by the exact finite lower exchange. The cost is
centered by the canonical supporting slope and divided by the actual tested
volume. The count gap is measured before dividing by that volume. -/
structure SelectedLowerExchangeComparison {H : SideLength} {v : Interaction} {β : ℝ}
    (hβ : 0 < β) (trial : FockSpectralTrial H v) (sites : ℕ)
    (u slope excess shell coarseCount countCap kineticCap discardCap : ℝ) where
  average : FockSpectralTrial H v
  energy : Summable average.weightedSectorEnergy
  localCount : ℝ
  kineticCost : ℝ
  discarded : ℝ
  localCount_nonneg : 0 ≤ localCount
  discarded_nonneg : 0 ≤ discarded
  count_le : localCount ≤ countCap * ((sites : ℝ) * H.val ^ 3)
  coarseCount_le : coarseCount ≤ countCap * ((sites : ℝ) * H.val ^ 3)
  kinetic_le : kineticCost ≤ kineticCap * u * shell
  discarded_le : discarded ≤ discardCap * u ^ 3 * shell
  count_gap : |(sites : ℝ) * average.meanParticles - coarseCount| ≤ shell
  balance :
    let p := idealContinuumLogPressure β / β
    (average.rescaledFreeEnergy hβ / H.val ^ 3 + p) / u -
        (slope / u) * (average.meanParticles / H.val ^ 3) ≤
      (trial.rescaledFreeEnergy hβ / H.val ^ 3 + p) / u -
        (slope / u) * (trial.meanParticles / H.val ^ 3) +
      exchangeFillingJointCost β u ((sites : ℝ) * H.val ^ 3) slope excess localCount kineticCost 0
        discarded (exchangeDiscardPressureBound (Finset.range sites) (fun _ ↦ H) β u)

set_option maxHeartbeats 3800000 in
/-- The finite lower outputs give filling in either subcritical thermal
regime once the coarse factor makes the surface costs small. -/
theorem eventually_selectedLowerExchange_fills
    {I : Type} {l : Filter I} (v : Interaction) (ρ : I → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ l (𝓝 0)) (H : I → SideLength) (sites : I → ℕ)
    (K β : I → ℝ) (hβ : ∀ i, 0 < β i) (hK : Tendsto K l atTop)
    (hTemp : (∃ βlim : ℝ, 0 < βlim ∧ Tendsto β l (𝓝 βlim)) ∨ Tendsto β l atTop)
    (slope excess shell coarseCount trialErr : I → ℝ)
    {A R B D kineticCap discardCap countCap slopeCap β₀ δ : ℝ}
    (hA : 1 ≤ A) (hR : 1 ≤ R) (hB : 0 ≤ B) (hD : 0 ≤ D) (hβ₀ : 0 < β₀)
    (hKineticCap : 0 ≤ kineticCap) (hDiscardCap : 0 ≤ discardCap) (hCountCap : 0 ≤ countCap)
    (hSlopeCap : 0 ≤ slopeCap) (hδ : 0 < δ)
    (hCost : kineticCap * (B / A) < (δ / 4) ^ 2) (hShellCost : B / A < δ / 4)
    (trial : ∀ i, FockSpectralTrial (H i) (v.densityDilation (hρ i))) :
    let u (i : I) := ρ i ^ (1 / 3 : ℝ) * v.scatteringLength
    let thermal (i : I) := zetaThreeHalves * β i ^ (-(3 / 2 : ℝ))
    let volume (i : I) := (sites i : ℝ) * (H i).val ^ 3
    ∀ (_output : ∀ i, SelectedLowerExchangeComparison (hβ i) (trial i) (sites i) (u i) (slope i)
      (excess i) (shell i) (coarseCount i) countCap kineticCap discardCap),
      (∀ᶠ i in l, 0 < sites i ∧ β₀ ≤ β i ∧ A * K i ≤ (H i).val ∧ (H i).val ≤ R * K i ∧
        u i * K i ^ 2 = 1) →
      (∀ᶠ i in l, 0 ≤ excess i ∧ slope i ≤ slopeCap * u i ∧
        shell i ≤ B * ((sites i : ℝ) * (H i).val ^ 2 * K i) + D * (excess i / u i)) →
      (∀ᶠ i in l, thermal i + δ ≤ 1) →
      Tendsto (fun i ↦ excess i / ((sites i : ℝ) * K i)) l (𝓝 0) →
      Tendsto (fun i ↦ slope i / u i - 2 * (1 + thermal i)) l (𝓝 0) →
      Tendsto (fun i ↦ (trial i).meanParticles / (H i).val ^ 3) l (𝓝 1) →
      Tendsto trialErr l (𝓝 0) →
      (∀ᶠ i in l, ((trial i).rescaledFreeEnergy (hβ i) / (H i).val ^ 3 +
        idealContinuumLogPressure (β i) / β i) / u i ≤
          localScatteringPolynomial (thermal i) 1 + trialErr i) →
      ∀ᶠ i in l, (thermal i + δ / 2) * volume i ≤ coarseCount i := by
  intro u thermal volume output hScale hBounds hGap hExcess hSlope hTrialDensity hTrialErr hTrial
  have hu : ∀ i, 0 < u i := fun i ↦ mul_pos (Real.rpow_pos_of_pos (hρ i) _) v.scatteringLength_pos
  have huLim : Tendsto u l (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [u, Function.comp_apply, zero_mul] using h.mul_const v.scatteringLength
  have hScale' : ∀ᶠ i in l, 0 < (Finset.range (sites i)).card ∧ β₀ ≤ β i ∧ 0 < u i ∧
      A * K i ≤ (H i).val ∧ (H i).val ≤ R * K i ∧ u i * K i ^ 2 = 1 := by
    filter_upwards [hScale] with i hi
    exact ⟨by simpa only [Finset.card_range] using hi.1, hi.2.1, hu i, hi.2.2⟩
  let average (i : I) := (output i).average
  let d (i : I) := (average i).meanParticles / (H i).val ^ 3
  let f (i : I) := ((average i).rescaledFreeEnergy (hβ i) / (H i).val ^ 3 +
    idealContinuumLogPressure (β i) / β i) / u i
  let q (i : I) := ((trial i).rescaledFreeEnergy (hβ i) / (H i).val ^ 3 +
    idealContinuumLogPressure (β i) / β i) / u i
  obtain ⟨err, shellErr, hErr, hShellErr, hCostErr, hShellErrBound⟩ :=
    eventually_exchangeFilling_cost_and_collar (fun i ↦ Finset.range (sites i)) H
      (screenCost := fun i ↦ (output i).kineticCost) (rotateCost := fun _ ↦ 0)
      (localCount := fun i ↦ (output i).localCount) (discardCount := fun i ↦ (output i).discarded)
      hβ₀ hA hR hB hD hCountCap hKineticCap hDiscardCap hSlopeCap huLim hK
      (by simpa only [Finset.card_range] using hExcess) hScale' (by
        filter_upwards [hBounds] with i hi
        simpa only [Finset.card_range, add_zero] using
          (show _ from ⟨hi.1, (output i).localCount_nonneg, (output i).discarded_nonneg, hi.2.2,
            (output i).count_le, (output i).kinetic_le, (output i).discarded_le, hi.2.1⟩))
  have hShell : ∀ᶠ i in l, |d i - coarseCount i / volume i| ≤ B / A + shellErr i := by
    filter_upwards [hShellErrBound, hScale] with i hi hs
    have hv : 0 < volume i := mul_pos (Nat.cast_pos.mpr hs.1) (pow_pos (H i).property 3)
    have h : d i - coarseCount i / volume i =
        ((sites i : ℝ) * (average i).meanParticles - coarseCount i) / volume i := by
      dsimp only [d, volume]
      field_simp [show (sites i : ℝ) ≠ 0 by exact_mod_cast hs.1.ne', (H i).property.ne']
    rw [h, abs_div, abs_of_pos hv]
    exact (div_le_div_of_nonneg_right (output i).count_gap hv.le).trans
      (by simpa only [Finset.card_range] using hi)
  have hDensity : ∀ᶠ i in l, d i ∈ Icc (0 : ℝ) (countCap + B / A + 1) := by
    filter_upwards [hShell, hShellErr.eventually_lt_const zero_lt_one, hScale] with i hi herr hs
    have hv : 0 < volume i := mul_pos (Nat.cast_pos.mpr hs.1) (pow_pos (H i).property 3)
    have hCount := (div_le_iff₀ hv).mpr (output i).coarseCount_le
    refine ⟨div_nonneg (tsum_nonneg (fun n ↦ mul_nonneg ((average i).numberWeight_nonneg n) (Nat.cast_nonneg _)))
      (pow_nonneg (H i).property.le 3), ?_⟩
    linarith only [(abs_le.mp hi).2, hCount, herr]
  have hBalance : ∀ᶠ i in l,
      f i - (slope i / u i) * d i ≤ q i - (slope i / u i) * ((trial i).meanParticles / (H i).val ^ 3) +
        kineticCap * (B / A) + err i := by
    filter_upwards [hCostErr] with i hi
    have h := (output i).balance
    simp only [Finset.card_range] at hi
    dsimp only [f, q, d]
    linarith only [h, hi]
  have hLower := exchangeFilling_physicalAuxiliarySharpLower v ρ hρ hρ₀ H K β hβ hTemp hK average hR
    (Eventually.of_forall fun i ↦ (output i).energy) (by
      filter_upwards [hScale, hK.eventually_ge_atTop 1] with i hi hKi
      exact ⟨(le_mul_of_one_le_left (zero_le_one.trans hKi) hA).trans hi.2.2.1, hi.2.2.2⟩)
  have hFill := eventually_exchangeFilling_of_boundedThermalDensity_filter hδ
    (Eventually.of_forall fun i ↦ mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg (hβ i).le _))
    hGap hDensity hSlope hTrialDensity hErr hTrialErr hShellErr hShell hTrial hBalance hLower hCost hShellCost
  filter_upwards [hFill, hScale] with i hi hs
  exact (le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hs.1) (pow_pos (H i).property 3))).mp hi

end
end BoseEinstein
