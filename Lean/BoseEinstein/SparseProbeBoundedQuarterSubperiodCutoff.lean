import BoseEinstein.SparseProbeQuarterPhysicalDiscardFromReach

/-! Choose the subperiod reach cutoff uniformly in the box and dilution. -/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

/-- For uniformly bounded source volume per coarse chart, the physical
suffix rejection can use any prescribed fraction of the root supply. -/
theorem exists_sparseProbeBoundedQuarterSubperiod_reachCutoff {K : ℝ≥0∞} (hK : K ≠ ∞)
    {A geometry err : ℝ} (hA : 0 ≤ A) (hGeometry : 0 ≤ geometry) (hErr : 0 < err) :
    ∃ cutoff : ℝ, 0 ≤ cutoff ∧
    ∀ (copies sources : ℕ) {R : ℝ} (vol : ℝ≥0∞), vol ≤ ENNReal.ofReal (geometry * R ^ 3) →
      let tail := ENNReal.ofReal ((Real.sqrt 2) ^ 3 * Real.exp (-cutoff ^ 2 / 8))
      (copies : ℝ≥0∞) * (2 * (K * (tail * (2 * ((sources : ℝ≥0∞) * ENNReal.ofReal (1 + 2 * A)) * vol)))) ≤
      ENNReal.ofReal (err * (((sources * copies : ℕ) : ℝ) * R ^ 3)) := by
  let gain := 4 * K.toReal * (Real.sqrt 2) ^ 3 * (1 + 2 * A) * geometry
  have hG : 0 ≤ gain := by dsimp only [gain]; positivity
  have hThreshold : 0 < err / (gain + 1) := by positivity
  obtain ⟨x, hx⟩ := (Real.tendsto_exp_atBot.eventually_lt_const hThreshold).exists
  let cutoff := Real.sqrt (8 * max 0 (-x))
  have hExp : Real.exp (-cutoff ^ 2 / 8) ≤ Real.exp x := by
    apply Real.exp_le_exp.mpr
    dsimp only [cutoff]
    rw [Real.sq_sqrt (by positivity)]
    linarith only [le_max_right 0 (-x)]
  have hGain : gain * Real.exp (-cutoff ^ 2 / 8) ≤ err :=
    ((mul_le_mul (show gain ≤ gain + 1 by linarith) hExp (Real.exp_nonneg _) (by positivity)).trans
      (by rw [mul_comm]; exact ((lt_div_iff₀ (show 0 < gain + 1 by positivity)).mp hx).le))
  refine ⟨cutoff, Real.sqrt_nonneg _, ?_⟩
  intro copies sources R vol hVol tail
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (mul_le_mul' le_rfl hVol))))).trans ?_
  let mass := (sources * copies : ℕ)
  have hA' : 0 ≤ 1 + 2 * A := by positivity
  have hT : 0 ≤ (Real.sqrt 2) ^ 3 * Real.exp (-cutoff ^ 2 / 8) := by positivity
  have hCoeff : (4 : ℝ≥0∞) * K * tail * ENNReal.ofReal (1 + 2 * A) * ENNReal.ofReal geometry ≤
      ENNReal.ofReal err := by
    have hK' : ENNReal.ofReal K.toReal = K := ENNReal.ofReal_toReal hK
    rw [← hK', ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    dsimp only [tail]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * K.toReal),
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity : 0 ≤ 4 * K.toReal) hT),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 4 * K.toReal) hT) hA')]
    apply ENNReal.ofReal_le_ofReal
    convert hGain using 1
    dsimp only [gain]
    ring
  rw [ENNReal.ofReal_mul hGeometry, ENNReal.ofReal_mul hErr.le, ENNReal.ofReal_mul (Nat.cast_nonneg mass),
    ENNReal.ofReal_natCast]
  change _ ≤ ENNReal.ofReal err * ((mass : ℝ≥0∞) * ENNReal.ofReal (R ^ 3))
  calc
    _ = ((4 : ℝ≥0∞) * K * tail * ENNReal.ofReal (1 + 2 * A) * ENNReal.ofReal geometry) *
        ((mass : ℝ≥0∞) * ENNReal.ofReal (R ^ 3)) := by
      simp only [mass, Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul' hCoeff le_rfl

end
end BoseEinstein
