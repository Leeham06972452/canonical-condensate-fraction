import BoseEinstein.LocalStateTranslation
import BoseEinstein.SharpScatteringErrorAbsorptionFreeEnergy

/-! Approximation of a finite-energy Fock spectral trial by a finite number mixture. -/

namespace BoseEinstein

open Filter
open scoped BigOperators Topology

noncomputable section

namespace FockSpectralTrial

variable {L : SideLength} {v : Interaction}

private def cutoffMass (s : FockSpectralTrial L v) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, s.numberWeight n

private def cutoffWeight (s : FockSpectralTrial L v) (N n : ℕ) : ℝ :=
  if n < N then s.numberWeight n / s.cutoffMass N else 0

private theorem cutoffWeight_pos {s : FockSpectralTrial L v} {N n : ℕ}
    (hMass : 0 < s.cutoffMass N) :
    0 < s.cutoffWeight N n ↔ n < N ∧ 0 < s.numberWeight n := by
  by_cases hn : n < N
  · simp [cutoffWeight, hn, div_pos_iff_of_pos_right hMass]
  · simp [cutoffWeight, hn]

private def numberCutoff (s : FockSpectralTrial L v) (N : ℕ)
    (hMass : 0 < s.cutoffMass N) : FockSpectralTrial L v where
  numberWeight := s.cutoffWeight N
  numberWeight_nonneg n := by
    unfold cutoffWeight
    split
    · exact div_nonneg (s.numberWeight_nonneg n) hMass.le
    · exact le_rfl
  numberWeight_sum := by
    have hZero (n : ℕ) (hn : n ∉ Finset.range N) : s.cutoffWeight N n = 0 := by
      simp only [cutoffWeight, ite_eq_right (mt Finset.mem_range.mpr hn)]
    have h : Summable (s.cutoffWeight N) := summable_of_ne_finset_zero hZero
    have hSum : (∑' n, s.cutoffWeight N n) = 1 := by
      rw [tsum_eq_sum hZero]
      calc
        _ = ∑ n ∈ Finset.range N, s.numberWeight n / s.cutoffMass N :=
          Finset.sum_congr rfl fun n hn ↦ ite_eq_left (Finset.mem_range.mp hn)
        _ = 1 := by rw [← Finset.sum_div, ← cutoffMass, div_self hMass.ne']
    exact hSum ▸ h.hasSum
  number_summable := by
    apply summable_of_ne_finset_zero (s := Finset.range N)
    intro n hn
    simp [cutoffWeight, mt Finset.mem_range.mpr hn]
  sector n hn := s.sector n ((cutoffWeight_pos hMass).mp hn).2

private theorem cutoff_weightedSectorObservable (s : FockSpectralTrial L v) (N : ℕ)
    (hMass : 0 < s.cutoffMass N) (F : ∀ n, SectorSpectralTrial ⟨n, L⟩ v → ℝ) (n : ℕ) :
    (s.numberCutoff N hMass).weightedSectorObservable F n =
      if n < N then s.weightedSectorObservable F n / s.cutoffMass N else 0 := by
  change (if hn : 0 < s.cutoffWeight N n then _ else _) = _
  by_cases hN : n < N
  · by_cases hn : 0 < s.numberWeight n
    · have hCut := (cutoffWeight_pos hMass).mpr ⟨hN, hn⟩
      rw [dite_eq_left hCut, ite_eq_left hN, weightedSectorObservable, dite_eq_left hn]
      change s.cutoffWeight N n * F n (s.sector n hn) = _
      rw [cutoffWeight, ite_eq_left hN, div_mul_eq_mul_div]
    · have hCut : ¬ 0 < s.cutoffWeight N n := fun h ↦ hn ((cutoffWeight_pos hMass).mp h).2
      simp only [dite_eq_right hCut, ite_eq_left hN, weightedSectorObservable, dite_eq_right hn, zero_div]
  · have hCut : ¬ 0 < s.cutoffWeight N n := fun h ↦ hN ((cutoffWeight_pos hMass).mp h).1
    simp only [dite_eq_right hCut, ite_eq_right hN]

private theorem cutoff_tsum (N : ℕ) {f g : ℕ → ℝ} (h : ∀ n, f n = if n < N then g n else 0) :
    (∑' n, f n) = ∑ n ∈ Finset.range N, g n := by
  rw [tsum_eq_sum (s := Finset.range N) (fun n hn ↦ by rw [h, ite_eq_right (mt Finset.mem_range.mpr hn)])]
  exact Finset.sum_congr rfl fun n hn ↦ (h n).trans (ite_eq_left (Finset.mem_range.mp hn))

private theorem cutoff_meanParticles (s : FockSpectralTrial L v) (N : ℕ)
    (hMass : 0 < s.cutoffMass N) :
    (s.numberCutoff N hMass).meanParticles =
      (∑ n ∈ Finset.range N, s.numberWeight n * (n : ℝ)) / s.cutoffMass N := by
  rw [meanParticles, Finset.sum_div]
  refine cutoff_tsum N fun n ↦ ?_
  change s.cutoffWeight N n * (n : ℝ) = _
  by_cases hn : n < N <;> simp [cutoffWeight, hn, div_mul_eq_mul_div]

private theorem cutoff_numberEntropy (s : FockSpectralTrial L v) (N : ℕ)
    (hMass : 0 < s.cutoffMass N) :
    (∑' n, Real.negMulLog (s.cutoffWeight N n)) =
      (∑ n ∈ Finset.range N, Real.negMulLog (s.numberWeight n)) / s.cutoffMass N +
        Real.log (s.cutoffMass N) := by
  calc
    _ = ∑ n ∈ Finset.range N, (Real.negMulLog (s.numberWeight n) / s.cutoffMass N +
        (s.numberWeight n / s.cutoffMass N) * Real.log (s.cutoffMass N)) := by
      refine cutoff_tsum N fun n ↦ ?_
      by_cases hn : n < N
      · rw [cutoffWeight, ite_eq_left hn, ite_eq_left hn]
        by_cases hz : s.numberWeight n = 0
        · simp [hz]
        · unfold Real.negMulLog
          rw [Real.log_div hz hMass.ne']
          ring
      · simp [cutoffWeight, hn]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_div,
        ← cutoffMass, div_self hMass.ne', one_mul]

private theorem cutoff_freeEnergy (s : FockSpectralTrial L v) (T : Temperature) (N : ℕ)
    (hMass : 0 < s.cutoffMass N) :
    (s.numberCutoff N hMass).freeEnergy T =
      (∑ n ∈ Finset.range N, s.weightedSectorEnergy n) / s.cutoffMass N - T.val *
        (((∑ n ∈ Finset.range N, Real.negMulLog (s.numberWeight n)) / s.cutoffMass N +
            Real.log (s.cutoffMass N)) +
          (∑ n ∈ Finset.range N, s.weightedSectorEntropy n) / s.cutoffMass N) := by
  have hObs (F : ∀ n, SectorSpectralTrial ⟨n, L⟩ v → ℝ) :
      (∑' n, (s.numberCutoff N hMass).weightedSectorObservable F n) =
        (∑ n ∈ Finset.range N, s.weightedSectorObservable F n) / s.cutoffMass N := by
    rw [Finset.sum_div]
    exact cutoff_tsum N (s.cutoff_weightedSectorObservable N hMass F)
  unfold freeEnergy
  rw [show (∑' n, (s.numberCutoff N hMass).weightedSectorEnergy n) = _ from hObs (fun _ t ↦ t.energy),
    show (∑' n, (s.numberCutoff N hMass).weightedSectorEntropy n) = _ from hObs (fun _ t ↦ t.entropy)]
  change _ - T.val * ((∑' n, Real.negMulLog (s.cutoffWeight N n)) + _) = _
  rw [s.cutoff_numberEntropy N hMass]
  rfl

/-- A finite number-sector cutoff retains the occupied sector states and
approximates both mean particle number and free energy. -/
theorem exists_numberCutoff (s : FockSpectralTrial L v) (T : Temperature)
    (hStat : s.translationInvariantSpatialMeans) (hE : Summable s.weightedSectorEnergy)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ t : FockSpectralTrial L v,
      t.translationInvariantSpatialMeans ∧ Summable t.weightedSectorEnergy ∧
      Summable (fun n ↦ t.numberWeight n * (n : ℝ) ^ 2) ∧
      |t.meanParticles - s.meanParticles| < δ ∧ |t.freeEnergy T - s.freeEnergy T| < ε := by
  have hMass : Tendsto s.cutoffMass atTop (𝓝 1) := s.numberWeight_sum.tendsto_sum_nat
  have hWeighted (f : ℕ → ℝ) (hf : Summable f) :
      Tendsto (fun N ↦ (∑ n ∈ Finset.range N, f n) / s.cutoffMass N) atTop (𝓝 (∑' n, f n)) := by
    have h := hf.hasSum.tendsto_sum_nat.div hMass one_ne_zero
    change Tendsto (fun N ↦ (∑ n ∈ Finset.range N, f n) / s.cutoffMass N)
      atTop (𝓝 ((∑' n, f n) / 1)) at h
    rwa [div_one] at h
  have hNumberS := (particleNumber_entropy_le_log_mean s.numberWeight_nonneg s.numberWeight_sum
    s.number_summable.hasSum).1
  have hSectorS := (s.canonicalMixture_freeEnergy_le T hE).2.1
  have hLog : Tendsto (fun N ↦ Real.log (s.cutoffMass N)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hMass
    change Tendsto (fun N ↦ Real.log (s.cutoffMass N)) atTop (𝓝 (Real.log 1)) at h
    rwa [Real.log_one] at h
  have hFree := (hWeighted _ hE).sub ((tendsto_const_nhds (x := T.val)).mul
    (((hWeighted _ hNumberS).add hLog).add (hWeighted _ hSectorS)))
  have hApprox := (Metric.tendsto_nhds.mp (hWeighted _ s.number_summable)) δ hδ
  have hFreeApprox := (Metric.tendsto_nhds.mp hFree) ε hε
  have h := (hMass.eventually_const_lt zero_lt_one).and (hApprox.and hFreeApprox)
  obtain ⟨N, hN, hNm, hNf⟩ := h.exists
  let t := s.numberCutoff N hN
  refine ⟨t, fun n hn ↦ hStat n ((cutoffWeight_pos hN).mp hn).2, ?_, ?_, ?_, ?_⟩
  · apply summable_of_ne_finset_zero (s := Finset.range N)
    intro n hn
    change t.weightedSectorObservable (fun _ t ↦ t.energy) n = 0
    rw [s.cutoff_weightedSectorObservable N hN, ite_eq_right (mt Finset.mem_range.mpr hn)]
  · apply summable_of_ne_finset_zero (s := Finset.range N)
    intro n hn
    change s.cutoffWeight N n * (n : ℝ) ^ 2 = 0
    simp [cutoffWeight, mt Finset.mem_range.mpr hn]
  · rw [s.cutoff_meanParticles N hN]
    simpa only [Real.dist_eq, meanParticles] using hNm
  · rw [s.cutoff_freeEnergy T N hN]
    simpa only [Real.dist_eq, add_zero, freeEnergy] using hNf

/-- A stationary Fock trial can be approximated by a stationary trial with
finite particle-number second moment in the rescaled kinetic units. -/
theorem exists_numberCutoff_rescaled (s : FockSpectralTrial L v) {β : ℝ} (hβ : 0 < β)
    (hStat : s.translationInvariantSpatialMeans) (hE : Summable s.weightedSectorEnergy)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ t : FockSpectralTrial L v,
      t.translationInvariantSpatialMeans ∧ Summable t.weightedSectorEnergy ∧
      Summable (fun n ↦ t.numberWeight n * (n : ℝ) ^ 2) ∧
      |t.meanParticles - s.meanParticles| < δ ∧
      |t.rescaledFreeEnergy hβ - s.rescaledFreeEnergy hβ| < ε := by
  let c := rescaledKineticCoefficient
  let T : Temperature := ⟨(β * c)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩
  obtain ⟨t, ht, htE, htN, hMean, hFree⟩ := s.exists_numberCutoff T hStat hE hδ
    (div_pos hε rescaledKineticCoefficient_pos)
  refine ⟨t, ht, htE, htN, hMean, ?_⟩
  change |c * t.freeEnergy T - c * s.freeEnergy T| < ε
  rw [← mul_sub, abs_mul, abs_of_pos rescaledKineticCoefficient_pos, mul_comm c]
  exact (lt_div_iff₀ rescaledKineticCoefficient_pos).mp hFree

end FockSpectralTrial
end
end BoseEinstein
