import BoseEinstein.CanonicalPhysicalCountTail
import BoseEinstein.LocalEquilibriumEntropyDefect

/-! # Local number control on a finite healing-scale auxiliary torus -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology
open private exists_densityDilation_countProfile from BoseEinstein.CanonicalPhysicalCountTail

noncomputable section

/-- The physical auxiliary Fock state at healing scale has uniformly
integrable particle counts on every fixed cube. The estimate uses a bounded
normalized energy and holds uniformly through the cold regime. -/
theorem exists_eventually_auxiliaryFockTail_of_densityDilation
    {ι : Type*} {l : Filter ι} (v : Interaction)
    (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ l (𝓝 0))
    (L : ι → SideLength) (β : ι → ℝ) (hβ : ∀ i, 0 < β i)
    (s : ∀ i, FockSpectralTrial (L i) (v.densityDilation (hρ i)))
    {β₀ D F : ℝ} (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hL : Tendsto (fun i ↦ (L i).val) l atTop)
    (hInv : ∀ i, (s i).translationInvariantCellCounts)
    (A : SideLength) :
    let u (i : ι) := ρ i ^ (1 / 3 : ℝ) * v.scatteringLength
    (∀ᶠ i in l, β₀ ≤ β i ∧ u i ^ (-(1 / 2 : ℝ)) ≤ (L i).val ∧
      Summable (s i).weightedSectorEnergy ∧ (s i).meanParticles / (L i).val ^ 3 ≤ D ∧
      (s i).rescaledFreeEnergy (hβ i) / (L i).val ^ 3 +
        idealContinuumLogPressure (β i) / β i ≤ F * u i) →
    ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ᶠ i in l,
      (s i).localNumberTailMean (localTorusPositionLift (L i) ⁻¹' localHalfOpenCube 0 A.val) N < ε := by
  intro u hg
  let δ (i : ι) := ρ i ^ (1 / 3 : ℝ)
  let m (i : ι) := (u i) ^ (5 / 4 : ℝ)
  let c := rescaledKineticCoefficient
  have hc : 0 < c := rescaledKineticCoefficient_pos
  have ha := v.scatteringLength_pos
  have hδ (i : ι) : 0 < δ i := Real.rpow_pos_of_pos (hρ i) _
  have hu (i : ι) : 0 < u i := mul_pos (hδ i) ha
  have hδ₀ : Tendsto δ l (𝓝 0) := by
    have hPow := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    simpa only [δ, Function.comp_def, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using hPow
  have hu₀ : Tendsto u l (𝓝 0) := by simpa only [zero_mul] using hδ₀.mul_const v.scatteringLength
  obtain ⟨f, M, R₀, hf, hf₀, hM, hSupp, hPos, hProfile⟩ := exists_densityDilation_countProfile v
  obtain ⟨C, hC, hBudget⟩ := exists_localEquilibrium_defect_add_interaction_le hβ₀ hD hF
  let K := (C * v.scatteringLength) * max 1 c⁻¹
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hC.le ha.le) (zero_le_one.trans (le_max_left _ _))
  let w (i : ι) := v.densityDilation (hρ i)
  have hData : ∀ᶠ i in l, 0 < δ i ∧ β₀ ≤ β i ∧ 0 < m i ∧
      LocalTorusComparisonProfile (w i) f (δ i) R₀ ∧ Summable (s i).weightedSectorEnergy ∧
      (s i).massiveReferenceDefect (β i) (m i) ≤ K * (δ i * (L i).val ^ 3) ∧
      (s i).pairEnergyMean ≤ K * (δ i * (L i).val ^ 3) := by
    filter_upwards [hg, hu₀.eventually_lt_const one_pos] with i hi hui
    obtain ⟨hbi, hBox, hE, hN, hFree⟩ := hi
    obtain ⟨hRef, hPair, hTotal⟩ := hBudget (L i) (w i) (s i) hbi (hu i) hui.le hBox hE hN hFree
    change _ + _ ≤ C * u i * (L i).val ^ 3 at hTotal
    have h₁ : (s i).massiveReferenceDefect (β i) (m i) ≤ C * u i * (L i).val ^ 3 :=
      (le_add_of_nonneg_right hPair).trans hTotal
    have h₂ : c * (s i).pairEnergyMean ≤ C * u i * (L i).val ^ 3 := by
      have h := (le_add_of_nonneg_left hRef).trans hTotal
      rwa [(s i).rescaledEnergyAboveKinetic_eq_pairEnergyMean hE] at h
    have hVol := mul_nonneg (hδ i).le (pow_nonneg (L i).property.le 3)
    have hFactor : 0 ≤ C * v.scatteringLength * (δ i * (L i).val ^ 3) :=
      mul_nonneg (mul_nonneg hC.le ha.le) hVol
    refine ⟨hδ i, hbi, Real.rpow_pos_of_pos (hu i) _, hProfile (hρ i), hE, h₁.trans ?_, ?_⟩
    · have h := mul_le_mul_of_nonneg_left (le_max_left (1 : ℝ) c⁻¹) hFactor
      simpa only [u, K, δ, one_mul, mul_comm, mul_left_comm, mul_assoc] using h
    · have hPair' : (s i).pairEnergyMean ≤ C * u i * (L i).val ^ 3 / c :=
        (le_div_iff₀ hc).2 (by simpa only [mul_comm] using h₂)
      apply hPair'.trans
      have h := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) c⁻¹) hFactor
      simpa only [u, K, δ, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have hFit : ∀ᶠ i in l, localHalfOpenCube 0 A.val ⊆ localHalfOpenCube 0 (L i).val :=
    (hL.eventually_ge_atTop A.val).mono fun _ hi ↦ localHalfOpenCube_subset_of_le hi
  exact exists_eventually_fockTail_of_dilute_defect f hf hf₀ hM hSupp hPos hβ₀ hK
    L w s δ β m hL hδ₀ hData hInv 0 A.property hFit

end
end BoseEinstein
