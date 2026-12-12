import BoseEinstein.ExchangeFillingAuxiliarySharpLower

/-! # The local annular cutoff of a physical auxiliary Fock trial -/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Classical

noncomputable section

variable {L : SideLength} {v : Interaction} {r : ℝ} (hr : 0 < r)
  (hL : 1 + 6 * r ≤ L.val)
  {J : (n : ℕ) → Finset (Fin n) → Type*}
  (B : ∀ n S, HilbertBasis (J n S) ℂ
    (Lp ℂ 2 (cutOutsideMeasure ⟨n, L⟩ S (annularScatteringCutCube r))))

private def auxiliaryAnnularSectorContribution (s : FockSpectralTrial L v) (n : ℕ) :
    LocalExpectation (CartesianCutFock (annularScatteringCutCube r)) :=
  if hn : 0 < s.numberWeight n then
    (s.numberWeight n : ℂ) • cartesianCutSpectralExpectation ⟨n, L⟩
      (measurableSet_annularScatteringCutCube r) (annularScatteringCutCube_subset_fundamental L hL)
      (B n) (s.sector n hn).weight (fun i ↦ (formEmbedding ⟨n, L⟩ v ((s.sector n hn).state i)).val)
  else 0

/-- The actual weighted local Cartesian cut of the number-diagonal trial. -/
def FockSpectralTrial.auxiliaryAnnularCut (s : FockSpectralTrial L v) :
    LocalExpectation (CartesianCutFock (annularScatteringCutCube r)) :=
  ∑' n, auxiliaryAnnularSectorContribution hL B s n

include hr in
private theorem summable_auxiliaryAnnularSectorContribution (s : FockSpectralTrial L v) :
    Summable (auxiliaryAnnularSectorContribution hL B s) := by
  refine Summable.of_norm_bounded s.numberWeight_sum.summable (fun n ↦ ?_)
  by_cases hn : 0 < s.numberWeight n
  · let t := s.sector n hn
    let b : Box := ⟨n, L⟩
    let hQ := measurableSet_annularScatteringCutCube r
    let hFit := annularScatteringCutCube_subset_fundamental L hL
    let A S := physicalCutNeumannBasis b S 0 (annularScatteringCutSide hr).property
    let q (i : t.Index) := (t.weight i : ℂ) • cartesianCutWaveExpectation b hQ hFit (B n)
      (formEmbedding b v (t.state i)).val
    have hq (i : t.Index) : ‖q i‖ ≤ t.weight i := by
      change ‖(t.weight i : ℂ) • _‖ ≤ _
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (t.weight_nonneg i)]
      refine mul_le_of_le_one_right (t.weight_nonneg i)
        ((norm_cartesianCutWaveExpectation_le b hQ hFit A (B n) _).trans_eq ?_)
      rw [show ‖(formEmbedding b v (t.state i)).val‖ = 1 from t.orthonormal_state.norm_eq_one i, one_pow]
    have hN := t.weight_sum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hq
    have hSum : ‖∑' i, q i‖ ≤ 1 :=
      (norm_tsum_le_tsum_norm hN).trans (t.weight_sum.tsum_eq ▸ hN.tsum_le_tsum hq t.weight_sum.summable)
    rw [auxiliaryAnnularSectorContribution, dite_eq_left hn, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (s.numberWeight_nonneg n)]
    exact mul_le_of_le_one_right (s.numberWeight_nonneg n) hSum
  · rw [auxiliaryAnnularSectorContribution, dite_eq_right hn, norm_zero]
    exact s.numberWeight_nonneg n

set_option maxHeartbeats 2300000 in
private theorem SectorSpectralTrial.auxiliaryAnnularTruncation_le
    {b : Box} {v : Interaction} {r : ℝ} (hr : 0 < r) (hL : 1 + 6 * r ≤ b.side.val)
    {J : Finset (Fin b.particles) → Type*}
    (B : ∀ S, HilbertBasis (J S) ℂ (Lp ℂ 2 (cutOutsideMeasure b S (annularScatteringCutCube r))))
    (s : SectorSpectralTrial b v) (hCov : s.translationInvariantWaveCovariance)
    (hChart : 4 * (1 + 6 * r) ≤ b.side.val) (N : ℕ) :
    (cartesianCutSpectralExpectation b (measurableSet_annularScatteringCutCube r)
      (annularScatteringCutCube_subset_fundamental b.side hL) B s.weight
      (fun i ↦ (formEmbedding b v (s.state i)).val) (annularScatteringCartesianTruncation hr N)).re ≤
      s.sharpScatteringObservableMean (annularScatteringFockOperator b.side hr b.particles) / b.side.val ^ 3 := by
  let A S := physicalCutNeumannBasis b S 0 (annularScatteringCutSide hr).property
  let P := localTorusPositionLift b.side ⁻¹' annularScatteringPartnerCube r
  have hP : MeasurableSet P := (measurePreserving_localTorusPositionLift b.side).measurable
    (measurableSet_localHalfOpenCube _ _)
  have hChart' := annularScatteringCutCube_displacement_bound b.side hr hChart
  have h := s.cartesianCutSpectralExpectation_le_observable_of_wave
    (measurableSet_annularScatteringCutCube r) (annularScatteringCutCube_subset_fundamental b.side hL)
    A B (annularScatteringWindowOperator b hr P hP) (annularScatteringCartesianTruncation hr N)
    (fun g ↦ cartesianCutWaveExpectation_annularTruncation_le hr hL B A g N hChart')
  rw [s.annularScattering_shiftedUnitCube_eq hCov hr hL] at h
  have hL' : 1 ≤ b.side.val := by linarith only [hr, hL]
  rw [s.annularScattering_unitCube_eq_of_waveCovariance hCov hL' hr,
    SectorSpectralTrial.asFockTrial_sharpScatteringObservableMean] at h
  exact h

set_option maxHeartbeats 2300000 in
/-- Every finite particle cutoff of the actual local Fock cut is bounded
by the global annular shell expectation per unit volume. Sector wave
covariance makes the comparison exact for the unit partner window. -/
theorem FockSpectralTrial.auxiliaryAnnularCut_truncation_le
    (s : FockSpectralTrial L v)
    (hCov : ∀ n hn, (s.sector n hn).translationInvariantWaveCovariance)
    (hChart : 4 * (1 + 6 * r) ≤ L.val)
    (hSum : Summable (s.weightedSectorObservable (fun n t ↦
      t.sharpScatteringObservableMean (annularScatteringFockOperator L hr n)))) (N : ℕ) :
    (s.auxiliaryAnnularCut hL B (annularScatteringCartesianTruncation hr N)).re ≤ s.auxiliaryAnnularMean hr := by
  let O := annularScatteringCartesianTruncation hr N
  let Q := annularScatteringCutCube r
  let V := L.val ^ 3
  let eval : LocalExpectation (CartesianCutFock Q) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ O).restrictScalars ℝ)
  let W := s.weightedSectorObservable (fun n t ↦ t.sharpScatteringObservableMean (annularScatteringFockOperator L hr n))
  have hPoint (n : ℕ) : eval (auxiliaryAnnularSectorContribution hL B s n) ≤ W n / V := by
    by_cases hn : 0 < s.numberWeight n
    · let t := s.sector n hn
      have hCut := t.auxiliaryAnnularTruncation_le hr hL (B n) (hCov n hn) hChart N
      simp only [W, FockSpectralTrial.weightedSectorObservable, dite_eq_left hn, auxiliaryAnnularSectorContribution]
      change ((s.numberWeight n : ℂ) * _).re ≤ _
      rw [Complex.re_ofReal_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hCut hn.le
    · simp [W, FockSpectralTrial.weightedSectorObservable, auxiliaryAnnularSectorContribution, hn]
  let U := auxiliaryAnnularSectorContribution hL B s
  have hU : Summable U := summable_auxiliaryAnnularSectorContribution hr hL B s
  change eval (∑' n, U n) ≤ (∑' n, W n) / V
  rw [eval.map_tsum hU, ← tsum_div_const]
  exact (eval.summable hU).tsum_le_tsum hPoint (hSum.div_const V)

end
end BoseEinstein
