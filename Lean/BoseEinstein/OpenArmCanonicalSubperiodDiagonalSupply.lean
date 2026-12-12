import BoseEinstein.OpenArmCanonicalSubperiodSelectionLoss

/-! # Cycle-activity supply of the retained diagonal affinity -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

set_option synthInstance.maxSize 512

variable (b : Box) (v : Interaction) (T : Temperature)
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)

local notation "I" => Fin b.particles
local notation "P" => Equiv.Perm I
local notation "X" => Torus b.side
local notation "Record" => OpenArmPhysicalFreezeRecord I (I × Fin 2) b.side

/-- Any real lower bound for the surviving diagonal density supplies the
retained affinity, with the region volume and selection fraction included. -/
theorem canonicalSubperiodRecordedAffinity_diag_of_survivingDensity_ae {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (hElapsed : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T) (baseline : Record) (fill : SubperiodSplitArm b)
    {Q : Set X} (hQ : MeasurableSet Q) (hVol : 0 < (volume : Measure X).real Q)
    (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hScale : ε ≤ η ^ (4 * (anchorCap + 1))) (hηSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * η ≤ 1 / 3)
    (hMean : ∀ x ∈ Q, ∀ (i : I) (τ σ : P) F (hF : i ∉ F),
      SubperiodSplitDeficitBoundAE b i v l hr τ σ F hF radius regularity clearance anchorCap visitorCap baseline fill ε x x)
    {ρ : ℝ} (hSupply : ρ ≤ canonicalSubperiodSurvivingDiagonalDensity b v T r radius regularity clearance anchorCap
      visitorCap l hr baseline fill Q) :
    ENNReal.ofReal (1 - 6 * η) * ENNReal.ofReal (ρ * (volume : Measure X).real Q) ≤
      ∫⁻ x in Q, canonicalSubperiodRecordedAffinity b v l hr radius regularity clearance anchorCap visitorCap
        baseline fill T η x x ∂volume := by
  let μ := canonicalSubperiodLiftedMeasure b v T l hr
  let count := canonicalSubperiodSurvivingCount b r radius regularity clearance anchorCap visitorCap baseline Finset.univ Q
  let mass := ∫⁻ p, (count p : ℝ≥0∞) ∂μ
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalSubperiodLiftedMeasure b v T hl hr hElapsed hZ
  have hMass : mass ≠ ∞ := by
    have hCrowd (p : CanonicalSubperiodArmArray b) : (count p : ℝ≥0∞) ≤ b.particles := by
      have h : count p ≤ b.particles := (Finset.card_le_univ _).trans_eq (Fintype.card_fin b.particles)
      exact_mod_cast h
    refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top b.particles) ?_
    exact (lintegral_mono hCrowd).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  have hD : canonicalSubperiodSurvivingDiagonalDensity b v T r radius regularity clearance anchorCap
      visitorCap l hr baseline fill Q = mass.toReal / (volume : Measure X).real Q := by
    unfold canonicalSubperiodSurvivingDiagonalDensity mass μ count
    rw [lintegral_canonicalSubperiodSurvivingCount_eq_diagonal b r radius regularity clearance anchorCap visitorCap
      v T hl hr baseline fill Q hQ]
  rw [hD] at hSupply
  have hCount : ENNReal.ofReal (ρ * (volume : Measure X).real Q) ≤ mass :=
    (ENNReal.ofReal_le_iff_le_toReal hMass).mpr ((le_div_iff₀ hVol).mp hSupply)
  exact (mul_le_mul' le_rfl hCount).trans
    (lintegral_canonicalSubperiodRecordedAffinity_diag_ge_ae b v l hr radius regularity clearance anchorCap visitorCap
      baseline fill T hl hQ hRange hRad hε hη hη₁ hScale hηSmall hMean)

/-- The checked cycle-activity supply and the expected physical path
losses give a direct finite-volume bound on the retained diagonal. -/
theorem canonicalSubperiodRecordedAffinity_diag_lower_of_cycleActivities_ae {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (hElapsed : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T) (baseline : Record) (fill : SubperiodSplitArm b)
    {Q : Set X} (hQ : MeasurableSet Q) (hVol : 0 < (volume : Measure X).real Q)
    (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hScale : ε ≤ η ^ (4 * (anchorCap + 1))) (hηSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * η ≤ 1 / 3)
    (hMean : ∀ x ∈ Q, ∀ (i : I) (τ σ : P) F (hF : i ∉ F),
      SubperiodSplitDeficitBoundAE b i v l hr τ σ F hF radius regularity clearance anchorCap visitorCap baseline fill ε x x)
    {shortCut longCut periods : ℕ} (hPQ : shortCut ≤ longCut) (hPeriods : periods ≤ longCut)
    (α : Icc (0 : ℝ) 1) (hα : 0 < (α : ℝ)) (a q : ℕ → ℝ) {thermal : ℝ} (hThermal : 0 ≤ thermal)
    (ha : ∀ n < min b.particles shortCut, 0 ≤ a n) (hq : ∀ n < min b.particles shortCut, 0 ≤ q n)
    (hBath : ∀ n < min b.particles shortCut,
      0 < interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T)
    (hAccept : ∀ n < min b.particles shortCut, ENNReal.ofReal (q n) ≤
      cycleInsertionAcceptance b v T (b.particles - (n + 1)) (Nat.succ_pos n))
    (hRatio : ∀ n < min b.particles shortCut, ∀ m < min b.particles shortCut,
      m + 1 ≤ b.particles - (n + 1) →
      interactionPartitionFunction (b.withParticles (b.particles - (n + 1) - (m + 1))) v T /
        interactionPartitionFunction b v T ≤ a n * a m) :
    let V := (volume : Measure X).real Q
    let ρ := (b.particles : ℝ) / b.volume
    let total := canonicalTerminalCount b Q (fun _ ↦ univ)
    let upper := ∑ n ∈ Finset.range (min b.particles shortCut), canonicalTerminalCycleActivity b v T n
    let lower := canonicalTerminalShortLowerActivity b v T shortCut q
    let pair := canonicalTerminalShortPairActivity b T shortCut a
    let band := ∑ n ∈ terminalCycleBand b shortCut longCut, canonicalTerminalCycleActivity b v T n
    let supplyError := (∫ p, |total p / V - ρ| ∂canonicalLoopMeasure b v T) +
      Real.sqrt (pair ^ 2 + ((shortCut : ℝ) / V) * upper - 2 * thermal * lower + thermal ^ 2) +
      band + Real.sqrt (ρ / ((α : ℝ) * V)) + 2 * (periods : ℝ) * (α : ℝ) * ρ
    let diameterLoss := canonicalSubperiodBranchAverage b v T l hr (fun _ _ p ↦
      (canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap Q p : ℝ) / V)
    let freezingLoss := canonicalSubperiodBranchAverage b v T l hr (fun _ _ p ↦
      (canonicalSubperiodShortFreezeLoss b r radius regularity clearance anchorCap visitorCap baseline Q p : ℝ) / V)
    ENNReal.ofReal (1 - 6 * η) * ENNReal.ofReal ((ρ - thermal - supplyError - diameterLoss - freezingLoss) * V) ≤
      ∫⁻ x in Q, canonicalSubperiodRecordedAffinity b v l hr radius regularity clearance anchorCap visitorCap
        baseline fill T η x x ∂volume := by
  intro V ρ total upper lower pair band supplyError diameterLoss freezingLoss
  exact canonicalSubperiodRecordedAffinity_diag_of_survivingDensity_ae b v T radius regularity clearance anchorCap visitorCap
    hl hr hElapsed hZ baseline fill hQ hVol hRange hRad hε hη hη₁ hScale hηSmall hMean
    (canonicalSubperiodSurvivingDiagonalDensity_lower_of_cycleActivities b v T r radius regularity clearance
      anchorCap visitorCap hl hr hElapsed hZ baseline fill hQ hVol hPQ hPeriods α hα a q hThermal ha hq hBath hAccept hRatio)

theorem canonicalSubperiodRecordedAffinity_diag_of_survivingDensity {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (hElapsed : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T) (baseline : Record) (fill : SubperiodSplitArm b)
    {Q : Set X} (hQ : MeasurableSet Q) (hVol : 0 < (volume : Measure X).real Q)
    (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hScale : ε ≤ η ^ (4 * (anchorCap + 1))) (hηSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * η ≤ 1 / 3)
    (hMean : ∀ x ∈ Q, ∀ (i : I) (τ σ : P) F (hF : i ∉ F),
      SubperiodSplitDeficitBound b i v l hr τ σ F hF radius regularity clearance anchorCap visitorCap baseline fill ε x x)
    {ρ : ℝ} (hSupply : ρ ≤ canonicalSubperiodSurvivingDiagonalDensity b v T r radius regularity clearance anchorCap
      visitorCap l hr baseline fill Q) :
    ENNReal.ofReal (1 - 6 * η) * ENNReal.ofReal (ρ * (volume : Measure X).real Q) ≤
      ∫⁻ x in Q, canonicalSubperiodRecordedAffinity b v l hr radius regularity clearance anchorCap visitorCap
        baseline fill T η x x ∂volume :=
  canonicalSubperiodRecordedAffinity_diag_of_survivingDensity_ae b v T radius regularity clearance anchorCap visitorCap
    hl hr hElapsed hZ baseline fill hQ hVol hRange hRad hε hη hη₁ hScale hηSmall
    (fun x hx i τ σ F hF ↦ Filter.Eventually.of_forall (hMean x hx i τ σ F hF)) hSupply

theorem canonicalSubperiodRecordedAffinity_diag_lower_of_cycleActivities {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (hElapsed : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T) (baseline : Record) (fill : SubperiodSplitArm b)
    {Q : Set X} (hQ : MeasurableSet Q) (hVol : 0 < (volume : Measure X).real Q)
    (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hScale : ε ≤ η ^ (4 * (anchorCap + 1))) (hηSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * η ≤ 1 / 3)
    (hMean : ∀ x ∈ Q, ∀ (i : I) (τ σ : P) F (hF : i ∉ F),
      SubperiodSplitDeficitBound b i v l hr τ σ F hF radius regularity clearance anchorCap visitorCap baseline fill ε x x)
    {shortCut longCut periods : ℕ} (hPQ : shortCut ≤ longCut) (hPeriods : periods ≤ longCut)
    (α : Icc (0 : ℝ) 1) (hα : 0 < (α : ℝ)) (a q : ℕ → ℝ) {thermal : ℝ} (hThermal : 0 ≤ thermal)
    (ha : ∀ n < min b.particles shortCut, 0 ≤ a n) (hq : ∀ n < min b.particles shortCut, 0 ≤ q n)
    (hBath : ∀ n < min b.particles shortCut,
      0 < interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T)
    (hAccept : ∀ n < min b.particles shortCut, ENNReal.ofReal (q n) ≤
      cycleInsertionAcceptance b v T (b.particles - (n + 1)) (Nat.succ_pos n))
    (hRatio : ∀ n < min b.particles shortCut, ∀ m < min b.particles shortCut,
      m + 1 ≤ b.particles - (n + 1) →
      interactionPartitionFunction (b.withParticles (b.particles - (n + 1) - (m + 1))) v T /
        interactionPartitionFunction b v T ≤ a n * a m) :
    let V := (volume : Measure X).real Q
    let ρ := (b.particles : ℝ) / b.volume
    let total := canonicalTerminalCount b Q (fun _ ↦ univ)
    let upper := ∑ n ∈ Finset.range (min b.particles shortCut), canonicalTerminalCycleActivity b v T n
    let lower := canonicalTerminalShortLowerActivity b v T shortCut q
    let pair := canonicalTerminalShortPairActivity b T shortCut a
    let band := ∑ n ∈ terminalCycleBand b shortCut longCut, canonicalTerminalCycleActivity b v T n
    let supplyError := (∫ p, |total p / V - ρ| ∂canonicalLoopMeasure b v T) +
      Real.sqrt (pair ^ 2 + ((shortCut : ℝ) / V) * upper - 2 * thermal * lower + thermal ^ 2) +
      band + Real.sqrt (ρ / ((α : ℝ) * V)) + 2 * (periods : ℝ) * (α : ℝ) * ρ
    let diameterLoss := canonicalSubperiodBranchAverage b v T l hr (fun _ _ p ↦
      (canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap Q p : ℝ) / V)
    let freezingLoss := canonicalSubperiodBranchAverage b v T l hr (fun _ _ p ↦
      (canonicalSubperiodShortFreezeLoss b r radius regularity clearance anchorCap visitorCap baseline Q p : ℝ) / V)
    ENNReal.ofReal (1 - 6 * η) * ENNReal.ofReal ((ρ - thermal - supplyError - diameterLoss - freezingLoss) * V) ≤
      ∫⁻ x in Q, canonicalSubperiodRecordedAffinity b v l hr radius regularity clearance anchorCap visitorCap
        baseline fill T η x x ∂volume :=
  canonicalSubperiodRecordedAffinity_diag_lower_of_cycleActivities_ae b v T radius regularity clearance anchorCap visitorCap
    hl hr hElapsed hZ baseline fill hQ hVol hRange hRad hε hη hη₁ hScale hηSmall
    (fun x hx i τ σ F hF ↦ Filter.Eventually.of_forall (hMean x hx i τ σ F hF))
    hPQ hPeriods α hα a q hThermal ha hq hBath hAccept hRatio

end
end BoseEinstein
