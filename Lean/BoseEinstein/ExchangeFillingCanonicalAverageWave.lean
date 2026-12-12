import BoseEinstein.CanonicalPhysicalWeylData
import BoseEinstein.ExchangeFillingJointLimitWave
import BoseEinstein.LocalEquilibriumEntropyDefect
import BoseEinstein.LocalStateTranslationCovariance
import Mathlib.Analysis.Convex.Jensen

/-!
# Translation-invariant auxiliary comparison by canonical sectors

The auxiliary comparison only needs a trial with the averaged particle
number and a free energy no larger than the averaged output free energy.
Canonical Gibbs states of the same sectors give such a comparison
directly from the averaged particle-number distribution.
-/

namespace BoseEinstein

open scoped BigOperators

noncomputable section

private theorem exchangeCanonicalSector_freeEnergy {b : Box} {v : Interaction} (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) :
    (canonicalPhysicalSectorTrial b v T hZ).energy - T.val *
      (canonicalPhysicalSectorTrial b v T hZ).entropy = canonicalFreeEnergy b v T := by
  cases v with
  | bounded w => exact canonicalBoundedSectorTrial_energy_sub_entropy b w T
  | hardSphere a => exact canonicalHardSphereSectorTrial_energy_sub_entropy b a T hZ

private theorem exchangeCanonicalSector_waveCovariance {b : Box} {v : Interaction} (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) :
    (canonicalPhysicalSectorTrial b v T hZ).translationInvariantWaveCovariance := by
  cases v with
  | bounded w => exact canonicalBoundedSectorTrial_waveCovariance b w T
  | hardSphere a => exact canonicalHardSphereSectorTrial_waveCovariance b a T hZ

private def exchangeCanonicalNumberTrial (L : SideLength) (v : Interaction) (T : Temperature)
    (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hMass : HasSum p 1)
    (hNumber : Summable (fun n ↦ p n * (n : ℝ)))
    (hZ : ∀ n, 0 < p n → 0 < interactionPartitionFunction ⟨n, L⟩ v T) :
    FockSpectralTrial L v where
  numberWeight := p
  numberWeight_nonneg := hp
  numberWeight_sum := hMass
  number_summable := hNumber
  sector n hn := canonicalPhysicalSectorTrial ⟨n, L⟩ v T (hZ n hn)

private theorem exchangeCanonicalNumberTrial_energy_summable (L : SideLength) (v : Interaction)
    (T : Temperature) (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hMass : HasSum p 1)
    (hNumber : Summable (fun n ↦ p n * (n : ℝ)))
    (hZ : ∀ n, 0 < p n → 0 < interactionPartitionFunction ⟨n, L⟩ v T)
    (hF : Summable (fun n ↦ p n * canonicalFreeEnergy ⟨n, L⟩ v T)) :
    Summable (exchangeCanonicalNumberTrial L v T p hp hMass hNumber hZ).weightedSectorEnergy := by
  let s := exchangeCanonicalNumberTrial L v T p hp hMass hNumber hZ
  let T₂ := doubleTemperature T
  let F (n : ℕ) := canonicalFreeEnergy ⟨n, L⟩ v T
  let c := T₂.val * Real.log 2
  let d := T₂.val * oneParticleHeatTrace L T₂
  have hd : 0 ≤ d := mul_nonneg T₂.property.le (tsum_nonneg fun _ ↦ Real.exp_nonneg _)
  have hc : 0 ≤ c := mul_nonneg T₂.property.le (Real.log_nonneg (by norm_num))
  have hMajor := ((hF.abs.mul_left 2).add (hNumber.mul_left c)).add (hMass.summable.mul_left d)
  change Summable s.weightedSectorEnergy
  apply hMajor.of_nonneg_of_le
  · intro n
    by_cases hn : 0 < p n
    · change 0 ≤ (if h : 0 < p n then p n * (canonicalPhysicalSectorTrial ⟨n, L⟩ v T (hZ n h)).energy else 0)
      rw [dite_eq_left hn]
      exact mul_nonneg hn.le (tsum_nonneg (fun i ↦
        mul_nonneg ((canonicalPhysicalSectorTrial ⟨n, L⟩ v T (hZ n hn)).weight_nonneg i)
          (quadraticEnergy_nonneg ⟨n, L⟩ v _)))
    · change 0 ≤ (if h : 0 < p n then p n * (canonicalPhysicalSectorTrial ⟨n, L⟩ v T (hZ n h)).energy else 0)
      simp only [dite_eq_right hn, le_rfl]
  · intro n
    by_cases hn : 0 < p n
    · let b : Box := ⟨n, L⟩
      have hE := canonicalMeanEnergy_le_doubleFreeEnergy b v T (hZ n hn)
      have hZ₂ := interactionPartitionFunction_pos_of_pos b v T T₂ (hZ n hn)
      have hLo := canonicalFreeEnergy_ge_fugacity_affine b v T₂ hZ₂
      have hEn : (canonicalPhysicalSectorTrial b v T (hZ n hn)).energy ≤ 2 * F n + c * n + d := by
        rw [canonicalPhysicalSectorTrial_energy]
        change -(c * n + d) ≤ canonicalFreeEnergy b v T₂ at hLo
        linarith only [hE, hLo]
      have hP := mul_le_mul_of_nonneg_left hEn hn.le
      have hAbs := le_abs_self (p n * F n)
      change (if h : 0 < p n then p n * (canonicalPhysicalSectorTrial b v T (hZ n h)).energy else 0) ≤
        2 * |p n * F n| + c * (p n * (n : ℝ)) + d * p n
      rw [dite_eq_left hn]
      linarith only [hP, hAbs, show p n * (2 * F n + c * n + d) =
        2 * (p n * F n) + c * (p n * (n : ℝ)) + d * p n by ring]
    · have hz : p n = 0 := le_antisymm (le_of_not_gt hn) (hp n)
      change (if h : 0 < p n then p n * (canonicalPhysicalSectorTrial ⟨n, L⟩ v T (hZ n h)).energy else 0) ≤
        2 * |p n * F n| + c * (p n * (n : ℝ)) + d * p n
      rw [dite_eq_right hn]
      simp only [hz, zero_mul, mul_zero, abs_zero, add_zero, le_rfl]

private theorem exchangeCanonicalNumberTrial_freeEnergy (L : SideLength) (v : Interaction)
    (T : Temperature) (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hMass : HasSum p 1)
    (hNumber : Summable (fun n ↦ p n * (n : ℝ)))
    (hZ : ∀ n, 0 < p n → 0 < interactionPartitionFunction ⟨n, L⟩ v T)
    (hF : Summable (fun n ↦ p n * canonicalFreeEnergy ⟨n, L⟩ v T)) :
    (exchangeCanonicalNumberTrial L v T p hp hMass hNumber hZ).freeEnergy T =
      (∑' n, p n * canonicalFreeEnergy ⟨n, L⟩ v T) - T.val * ∑' n, Real.negMulLog (p n) := by
  let s := exchangeCanonicalNumberTrial L v T p hp hMass hNumber hZ
  have hE : Summable s.weightedSectorEnergy :=
    exchangeCanonicalNumberTrial_energy_summable L v T p hp hMass hNumber hZ hF
  have hS := (s.canonicalMixture_freeEnergy_le T hE).2.1
  have hSector (n : ℕ) : s.weightedSectorEnergy n - T.val * s.weightedSectorEntropy n =
      p n * canonicalFreeEnergy ⟨n, L⟩ v T := by
    by_cases hn : 0 < p n
    · let t := canonicalPhysicalSectorTrial ⟨n, L⟩ v T (hZ n hn)
      have h : 0 < s.numberWeight n := hn
      rw [FockSpectralTrial.weightedSectorEnergy, FockSpectralTrial.weightedSectorEntropy,
        dite_eq_left h, dite_eq_left h]
      change p n * t.energy - T.val * (p n * t.entropy) = _
      rw [show p n * t.energy - T.val * (p n * t.entropy) =
        p n * (t.energy - T.val * t.entropy) by ring, exchangeCanonicalSector_freeEnergy]
    · have h : ¬ 0 < s.numberWeight n := hn
      have hz : p n = 0 := le_antisymm (le_of_not_gt hn) (hp n)
      simp only [FockSpectralTrial.weightedSectorEnergy, FockSpectralTrial.weightedSectorEntropy,
        dite_eq_right h, hz, mul_zero, zero_mul, sub_zero]
  have hDiff :
      (∑' n, (s.weightedSectorEnergy n - T.val * s.weightedSectorEntropy n)) =
        (∑' n, s.weightedSectorEnergy n) - (∑' n, T.val * s.weightedSectorEntropy n) :=
    hE.tsum_sub (hS.mul_left T.val)
  rw [tsum_congr hSector, tsum_mul_left] at hDiff
  change s.freeEnergy T = _
  unfold FockSpectralTrial.freeEnergy
  change (∑' n, s.weightedSectorEnergy n) - T.val *
      ((∑' n, Real.negMulLog (p n)) + (∑' n, s.weightedSectorEntropy n)) = _
  linarith only [hDiff, mul_add T.val (∑' n, Real.negMulLog (p n)) (∑' n, s.weightedSectorEntropy n)]

private theorem exchangeSummable_finsetSum {I : Type*} (tori : Finset I) (q : I → ℕ → ℝ)
    (hq : ∀ i ∈ tori, Summable (q i)) : Summable (fun n ↦ ∑ i ∈ tori, q i n) := by
  classical
  induction tori using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hTail := ih (fun i hi ↦ hq i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using (hq a (Finset.mem_insert_self _ _)).add hTail

set_option maxHeartbeats 1200000 in
/-- The output family admits a translation-invariant canonical-sector
comparison with its exact mean particle count and no increase in the
summed free energy. -/
theorem exists_exchangeFilling_waveCovariantAverage {I : Type*} {L : SideLength}
    {v : Interaction} (T : Temperature) (tori : Finset I) (hTori : tori.Nonempty)
    (auxiliary : I → FockSpectralTrial L v)
    (hEnergy : ∀ i ∈ tori, Summable (auxiliary i).weightedSectorEnergy) :
    ∃ averaged : FockSpectralTrial L v, (∀ n hn, (averaged.sector n hn).translationInvariantWaveCovariance) ∧
      Summable averaged.weightedSectorEnergy ∧
      (tori.card : ℝ) * averaged.meanParticles = ∑ i ∈ tori, (auxiliary i).meanParticles ∧
      (tori.card : ℝ) * averaged.freeEnergy T ≤ ∑ i ∈ tori, (auxiliary i).freeEnergy T := by
  classical
  let h : ℝ := tori.card
  let p (i : I) := (auxiliary i).numberWeight
  let q (n : ℕ) := h⁻¹ * ∑ i ∈ tori, p i n
  let F (n : ℕ) := canonicalFreeEnergy ⟨n, L⟩ v T
  have hh : 0 < h := Nat.cast_pos.mpr hTori.card_pos
  have hp (i : I) (n : ℕ) : 0 ≤ p i n := (auxiliary i).numberWeight_nonneg n
  have hq (n : ℕ) : 0 ≤ q n :=
    mul_nonneg (inv_nonneg.mpr hh.le) (Finset.sum_nonneg fun i _ ↦ hp i n)
  have hWeighted (g : ℕ → ℝ) (hg : ∀ i ∈ tori, Summable (fun n ↦ p i n * g n)) :
      Summable (fun n ↦ q n * g n) ∧
      h * (∑' n, q n * g n) = ∑ i ∈ tori, ∑' n, p i n * g n := by
    have hW (n : ℕ) : q n * g n = h⁻¹ * ∑ i ∈ tori, p i n * g n := by
      change (h⁻¹ * ∑ i ∈ tori, p i n) * g n = _
      rw [mul_assoc, Finset.sum_mul]
    refine ⟨((exchangeSummable_finsetSum tori (fun i n ↦ p i n * g n) hg).mul_left h⁻¹).congr ?_, ?_⟩
    · exact fun n ↦ (hW n).symm
    · simp_rw [hW, tsum_mul_left, mul_inv_cancel_left₀ hh.ne']
      exact Summable.tsum_finsetSum hg
  have hMassInput (i : I) : HasSum (p i) 1 := (auxiliary i).numberWeight_sum
  have hMassAux := hWeighted (fun _ ↦ 1)
    (fun i _ ↦ by simpa only [mul_one] using (hMassInput i).summable)
  simp only [mul_one, (hMassInput _).tsum_eq, Finset.sum_const, nsmul_eq_mul] at hMassAux
  have hMassValue : (∑' n, q n) = 1 :=
    mul_left_cancel₀ hh.ne' (hMassAux.2.trans (mul_one h).symm)
  have hMass : HasSum q 1 := hMassValue ▸ hMassAux.1.hasSum
  have hNumber := hWeighted (fun n ↦ (n : ℝ)) (fun i _ ↦ (auxiliary i).number_summable)
  have hFInput (i : I) (hi : i ∈ tori) : Summable (fun n ↦ p i n * F n) :=
    ((auxiliary i).canonicalMixture_freeEnergy_le T (hEnergy i hi)).1
  have hF := hWeighted F hFInput
  have hZ (n : ℕ) (hn : 0 < q n) : 0 < interactionPartitionFunction ⟨n, L⟩ v T := by
    have hExists : ∃ i ∈ tori, 0 < p i n := by
      by_contra! hAll
      have hZero : (∑ i ∈ tori, p i n) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ le_antisymm (hAll i hi) (hp i n)
      exact hn.ne' (by simp only [q, hZero, mul_zero])
    obtain ⟨i, _, hi⟩ := hExists
    exact (auxiliary i).partition_pos T hi
  let s := exchangeCanonicalNumberTrial L v T q hq hMass hNumber.1 hZ
  have hEnergyOut : Summable s.weightedSectorEnergy :=
    exchangeCanonicalNumberTrial_energy_summable L v T q hq hMass hNumber.1 hZ hF.1
  refine ⟨s, fun n hn ↦ exchangeCanonicalSector_waveCovariance T (hZ n hn), hEnergyOut, hNumber.2, ?_⟩
  have hSInput (i : I) : Summable (fun n ↦ Real.negMulLog (p i n)) :=
    (particleNumber_entropy_le_log_mean (hp i) (hMassInput i) (auxiliary i).number_summable.hasSum).1
  have hSOut : Summable (fun n ↦ Real.negMulLog (q n)) :=
    (particleNumber_entropy_le_log_mean hq hMass hNumber.1.hasSum).1
  have hJensen (n : ℕ) : (∑ i ∈ tori, Real.negMulLog (p i n)) ≤ h * Real.negMulLog (q n) := by
    have hOne : (∑ i ∈ tori, h⁻¹) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ hh.ne'
    have hJ := Real.concaveOn_negMulLog.le_map_sum (t := tori) (w := fun _ ↦ h⁻¹) (p := fun i ↦ p i n)
      (fun _ _ ↦ inv_nonneg.mpr hh.le) hOne (fun i _ ↦ hp i n)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
    rwa [← div_eq_inv_mul, div_le_iff₀ hh, mul_comm] at hJ
  have hEntropyMean :
      (∑ i ∈ tori, ∑' n, Real.negMulLog (p i n)) ≤ h * ∑' n, Real.negMulLog (q n) := by
    rw [← Summable.tsum_finsetSum (fun i _ ↦ hSInput i), ← tsum_mul_left]
    exact (exchangeSummable_finsetSum tori (fun i n ↦ Real.negMulLog (p i n))
      (fun i _ ↦ hSInput i)).tsum_le_tsum hJensen (hSOut.mul_left h)
  have hInput :
      (∑ i ∈ tori, ∑' n, p i n * F n) - T.val * (∑ i ∈ tori, ∑' n, Real.negMulLog (p i n)) ≤
        ∑ i ∈ tori, (auxiliary i).freeEnergy T := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i hi ↦ ((auxiliary i).canonicalMixture_freeEnergy_le T (hEnergy i hi)).2.2
  have hOutput := exchangeCanonicalNumberTrial_freeEnergy L v T q hq hMass hNumber.1 hZ hF.1
  change h * s.freeEnergy T ≤ _
  rw [hOutput, mul_sub, hF.2, mul_left_comm h]
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hEntropyMean T.property.le) _).trans hInput

/-- The canonical-sector comparison has translation-invariant spatial
means in each occupied sector. -/
theorem exists_exchangeFilling_translationInvariantAverage {I : Type*} {L : SideLength}
    {v : Interaction} (T : Temperature) (tori : Finset I) (hTori : tori.Nonempty)
    (auxiliary : I → FockSpectralTrial L v)
    (hEnergy : ∀ i ∈ tori, Summable (auxiliary i).weightedSectorEnergy) :
    ∃ averaged : FockSpectralTrial L v, averaged.translationInvariantSpatialMeans ∧
      Summable averaged.weightedSectorEnergy ∧
      (tori.card : ℝ) * averaged.meanParticles = ∑ i ∈ tori, (auxiliary i).meanParticles ∧
      (tori.card : ℝ) * averaged.freeEnergy T ≤ ∑ i ∈ tori, (auxiliary i).freeEnergy T := by
  obtain ⟨s, hCov, hRest⟩ := exists_exchangeFilling_waveCovariantAverage T tori hTori auxiliary hEnergy
  exact ⟨s, s.translationInvariantSpatialMeans_of_waveCovariance hCov, hRest⟩

/-- The wave-covariant comparison in the manuscript's kinetic units. -/
theorem exists_exchangeFilling_waveCovariantAverage_rescaled {I : Type*} {L : SideLength}
    {v : Interaction} {β : ℝ} (hβ : 0 < β) (tori : Finset I) (hTori : tori.Nonempty)
    (auxiliary : I → FockSpectralTrial L v)
    (hEnergy : ∀ i ∈ tori, Summable (auxiliary i).weightedSectorEnergy) :
    ∃ averaged : FockSpectralTrial L v, (∀ n hn, (averaged.sector n hn).translationInvariantWaveCovariance) ∧
      Summable averaged.weightedSectorEnergy ∧
      (tori.card : ℝ) * averaged.meanParticles = ∑ i ∈ tori, (auxiliary i).meanParticles ∧
      (tori.card : ℝ) * averaged.rescaledFreeEnergy hβ ≤
        ∑ i ∈ tori, (auxiliary i).rescaledFreeEnergy hβ := by
  let T : Temperature := ⟨(β * rescaledKineticCoefficient)⁻¹,
    inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩
  obtain ⟨averaged, hInv, hE, hNum, hF⟩ :=
    exists_exchangeFilling_waveCovariantAverage T tori hTori auxiliary hEnergy
  refine ⟨averaged, hInv, hE, hNum, ?_⟩
  change (tori.card : ℝ) * (rescaledKineticCoefficient * averaged.freeEnergy T) ≤
    ∑ i ∈ tori, rescaledKineticCoefficient * (auxiliary i).freeEnergy T
  rw [← Finset.mul_sum, mul_left_comm (tori.card : ℝ)]
  exact mul_le_mul_of_nonneg_left hF rescaledKineticCoefficient_pos.le

/-- The translation-invariant comparison in the manuscript's kinetic units. -/
theorem exists_exchangeFilling_translationInvariantAverage_rescaled {I : Type*} {L : SideLength}
    {v : Interaction} {β : ℝ} (hβ : 0 < β) (tori : Finset I) (hTori : tori.Nonempty)
    (auxiliary : I → FockSpectralTrial L v)
    (hEnergy : ∀ i ∈ tori, Summable (auxiliary i).weightedSectorEnergy) :
    ∃ averaged : FockSpectralTrial L v, averaged.translationInvariantSpatialMeans ∧
      Summable averaged.weightedSectorEnergy ∧
      (tori.card : ℝ) * averaged.meanParticles = ∑ i ∈ tori, (auxiliary i).meanParticles ∧
      (tori.card : ℝ) * averaged.rescaledFreeEnergy hβ ≤
        ∑ i ∈ tori, (auxiliary i).rescaledFreeEnergy hβ := by
  obtain ⟨s, hCov, hRest⟩ :=
    exists_exchangeFilling_waveCovariantAverage_rescaled hβ tori hTori auxiliary hEnergy
  exact ⟨s, s.translationInvariantSpatialMeans_of_waveCovariance hCov, hRest⟩

end
end BoseEinstein
