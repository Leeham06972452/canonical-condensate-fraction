import BoseEinstein.WarmQuarterClosedFieldPressure
import BoseEinstein.WarmQuarterThermalSelfContact

/-! Transfer the active-sector Poisson ratio into the bath contact weight. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OAI.HardSphere
open scoped ENNReal
open private warmQuarter_activeCycleCosts from BoseEinstein.WarmQuarterThermalRestoration
open private canonicalStaticFieldLoopMeasure_scale from BoseEinstein.SparseFieldTiltedStationarity

noncomputable section

private theorem warmQuarter_bathWeight_eq_of_active (b : Box) (v : Interaction) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (strength : ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) (hZ : 0 < interactionPartitionFunction b v T)
    (j : Fin (b.particles + 1)) {k : ℕ} (hk : k ≤ j.val)
    (hActive : staticFieldMaxSectorRatio b v T (D.indicator 1) (-strength) μ =
      staticFieldSectorRatio b v T (D.indicator 1) (-strength) μ j) :
    let Y := longProbe_fieldSectorPartition b v T D strength
    staticFieldSectorWeight b v T (D.indicator 1) (-strength) μ
      ⟨j.val - k, (Nat.sub_le _ _).trans_lt j.isLt⟩ =
      Real.exp (-(μ * ((k : ℝ) * T.val⁻¹))) * (Y (j.val - k) / Y j) := by
  intro Y
  let E (i : ℕ) := Real.exp (μ * ((i : ℝ) - b.particles) / T.val)
  have hRatio (i : ℕ) : staticFieldSectorRatio b v T (D.indicator 1) (-strength) μ i =
      E i * Y i / interactionPartitionFunction b v T := by
    unfold staticFieldSectorRatio
    rw [show Y i = _ from congrArg ENNReal.toReal
      (exchangeFilling_longProbe_fieldPartition_eq (b.withParticles i) v T hD strength)]
  have hY : 0 < Y j := (warmQuarter_activeFieldPartition_log_lower b v T hD strength hμ hZ j hActive).1
  have hE : E j ≠ 0 := Real.exp_ne_zero _
  have hExp : E (j.val - k) = Real.exp (-(μ * ((k : ℝ) * T.val⁻¹))) * E j := by
    unfold E
    rw [← Real.exp_add, Nat.cast_sub hk]
    congr 1
    simp only [div_eq_mul_inv]
    ring
  rw [staticFieldSectorWeight, hActive, hRatio, hRatio, hExp]
  field_simp [hZ.ne', hY.ne', hE]

set_option maxHeartbeats 1200000 in
/-- The Poisson budget makes every required one-cycle removal possible and
gives its bath sector at least half the maximal fugacity weight. -/
theorem warmQuarter_closedBathWeight_ge_half (b : Box) (v : Interaction) (T : Temperature)
    {m : ℕ} (S : Finset (Child m)) {ε mass μ δ : ℝ} (hε : 0 ≤ ε)
    (hm : 0 < mass) (hμ : 0 ≤ μ) (hδ : 0 < δ) (hδmax : δ ≤ 1 / 8)
    (hZ : 0 < interactionPartitionFunction b v T) (j : Fin (b.particles + 1)) (n : ℕ)
    (hMass : mass * (n + 1 : ℕ) ≤ δ) (hFugacity : μ * ((n + 1 : ℕ) * T.val⁻¹) ≤ 1 / 5) :
    let r := torusMeshWidth b.side m
    let D := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (r / 4)
    let s := ε / r ^ 2
    let w := sparseProbeQuarterField b.side S ε
    staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j →
    Real.exp (warmQuarterThermalNormalization b v T D s mass n -
      (δ ^ 2 / 4) * warmQuarterThermalPoissonMean b T mass n) ≤ δ →
    n + 1 ≤ j.val ∧ 1 / 2 ≤ staticFieldSectorWeight b v T w (-1) μ
      ⟨j.val - (n + 1), (Nat.sub_le _ _).trans_lt j.isLt⟩ := by
  intro r D s w hActive hPoisson
  let f : Torus b.side → ℝ := D.indicator 1
  let Y := longProbe_fieldSectorPartition b v T D s
  have hs : 0 ≤ s := div_nonneg hε (sq_nonneg r)
  have hD : MeasurableSet D := measurableSet_coldProbeHalfRegion _ _ _ _
  have hw : w = fun x ↦ -(-s) * f x := by
    rw [neg_neg]
    exact sparseProbeQuarterField_eq_mul_indicator b.side S ε
  have hRatio (i : ℕ) : staticFieldSectorRatio b v T w (-1) μ i = staticFieldSectorRatio b v T f (-s) μ i := by
    unfold staticFieldSectorRatio
    rw [hw, canonicalStaticFieldLoopMeasure_scale]
  have hMax : staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldMaxSectorRatio b v T f (-s) μ := by
    simp only [staticFieldMaxSectorRatio, hRatio]
  have hActive' := hMax.symm.trans (hActive.trans (hRatio j))
  obtain ⟨hFit, hDel⟩ := warmQuarter_activeCycleCosts b v T hD hs hm hμ hδ
    (hδmax.trans (by norm_num)) hZ j n hActive' hMass hPoisson
  refine ⟨hFit, ?_⟩
  rw [staticFieldSectorWeight_quarterField_eq b v T S ε μ]
  change 1 / 2 ≤ staticFieldSectorWeight b v T (D.indicator 1) (-s) μ
    ⟨j.val - (n + 1), (Nat.sub_le _ _).trans_lt j.isLt⟩
  rw [warmQuarter_bathWeight_eq_of_active b v T hD s hμ hZ j hFit hActive']
  have hExp : 4 / 5 ≤ Real.exp (-(μ * ((n + 1 : ℕ) * T.val⁻¹))) := by
    have h := Real.add_one_le_exp (-(μ * ((n + 1 : ℕ) * T.val⁻¹)))
    linarith only [hFugacity, h]
  have hDel' : 5 / 8 ≤ Y (j.val - (n + 1)) / Y j := (by linarith only [hδmax] : 5 / 8 ≤ 1 - 3 * δ).trans hDel
  exact (show (1 / 2 : ℝ) = (4 / 5) * (5 / 8) by norm_num).trans_le
    (mul_le_mul hExp hDel' (by norm_num) (Real.exp_nonneg _))

/-- A half-maximal bath weight converts the weighted contact budget into
the local contact estimate for the normalized physical proposal. -/
theorem warmQuarter_normalizedThermalBathLoss_le_of_halfWeight {q error volumeFraction : ℝ}
    (hQ : 1 / 2 ≤ q) {loss : ℝ≥0∞}
    (hWeighted : ENNReal.ofReal q * loss ≤ ENNReal.ofReal (volumeFraction * (error / 4))) :
    loss ≤ ENNReal.ofReal (volumeFraction * (error / 2)) := by
  have hHalf : (2 : ℝ≥0∞)⁻¹ * loss ≤ ENNReal.ofReal (volumeFraction * (error / 4)) := by
    have h := ENNReal.ofReal_le_ofReal hQ
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div] at h
    exact (mul_le_mul' h le_rfl).trans hWeighted
  calc
    _ = (2 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ * loss) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ (2 : ℝ≥0∞) * ENNReal.ofReal (volumeFraction * (error / 4)) := mul_le_mul' le_rfl hHalf
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

end
end BoseEinstein
