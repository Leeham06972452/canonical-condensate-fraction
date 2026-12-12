import BoseEinstein.UniformRootContact
import BoseEinstein.SingletonFreeLaw

/-!
# Averaging the particle loss at a periodic seam

The union of the three coordinate collars has volume at most six times
its width times the face area. Averaging the position of the seam uses
this volume bound for any law of the original particle positions.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Points within the prescribed distance of at least one coordinate seam. -/
def cuttingSeamCollar (L : SideLength) (w : ℝ) : Set (Torus L) :=
  ⋃ j : Fin 3, (fun X : Torus L ↦ X j) ⁻¹' Metric.closedBall (0 : AddCircle L.val) w

theorem measurableSet_cuttingSeamCollar (L : SideLength) (w : ℝ) :
    MeasurableSet (cuttingSeamCollar L w) :=
  MeasurableSet.iUnion (fun j ↦ (measurable_pi_apply j) Metric.isClosed_closedBall.measurableSet)

theorem volume_cuttingSeamCollar_le (L : SideLength) {w : ℝ} (hw : 0 ≤ w) :
    volume (cuttingSeamCollar L w) ≤ ENNReal.ofReal (6 * w * L.val ^ 2) := by
  let V (j : Fin 3) : Measure (AddCircle L.val) := volume
  let S := Metric.closedBall (0 : AddCircle L.val) w
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hStrip (j : Fin 3) : volume ((fun X : Torus L ↦ X j) ⁻¹' S) ≤
      ENNReal.ofReal (2 * w * L.val ^ 2) := by
    have he : (Measure.pi V).map (fun X : Torus L ↦ X j) =
        (∏ k ∈ Finset.univ.erase j, V k univ) • V j := Measure.pi_map_eval V j
    rw [volume_pi, ← Measure.map_apply (measurable_pi_apply j) hS, he, Measure.smul_apply, smul_eq_mul]
    have hV (k : Fin 3) : V k univ = ENNReal.ofReal L.val := AddCircle.measure_univ L.val
    have hC : V j S ≤ ENNReal.ofReal (2 * w) := by
      change volume (Metric.closedBall (0 : AddCircle L.val) w) ≤ _
      rw [AddCircle.volume_closedBall]
      exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    simp_rw [hV, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, show (3 - 1 : ℕ) = 2 from rfl]
    calc
      _ ≤ (ENNReal.ofReal L.val) ^ 2 * ENNReal.ofReal (2 * w) := by gcongr
      _ = _ := by rw [mul_comm, ← ENNReal.ofReal_pow L.property.le, ← ENNReal.ofReal_mul (by positivity)]
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _j : Fin 3, ENNReal.ofReal (2 * w * L.val ^ 2) := Finset.sum_le_sum (fun j _ ↦ hStrip j)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      norm_num
      ring

theorem uniformInsertedRoot_cuttingSeamCollar_le (L : SideLength) {w : ℝ} (hw : 0 ≤ w) :
    uniformInsertedRoot L (cuttingSeamCollar L w) ≤ ENNReal.ofReal (6 * w / L.val) := by
  unfold uniformInsertedRoot
  rw [Measure.smul_apply, smul_eq_mul]
  calc
    _ ≤ (ENNReal.ofReal (L.val ^ 3))⁻¹ * ENNReal.ofReal (6 * w * L.val ^ 2) := by
      have h := volume_cuttingSeamCollar_le L hw
      gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_inv_of_pos (pow_pos L.property 3),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg L.property.le 3))]
      congr 1
      field_simp [L.property.ne']

/-- Expected loss of particles to the collar at a seam translated by z. -/
def cuttingNumberLoss (b : Box) (μ : Measure (Configuration b)) (q : Torus b.side → ℝ≥0∞)
    (z : Torus b.side) : ℝ≥0∞ :=
  ∫⁻ X, ∑ i : Fin b.particles, q (X i + z) ∂μ

set_option maxHeartbeats 500000 in
theorem lintegral_cuttingNumberLoss_eq (b : Box) (μ : Measure (Configuration b)) [IsProbabilityMeasure μ]
    {q : Torus b.side → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ z, cuttingNumberLoss b μ q z ∂uniformInsertedRoot b.side) =
      (b.particles : ℝ≥0∞) * ∫⁻ y, q y ∂uniformInsertedRoot b.side := by
  let ν := uniformInsertedRoot b.side
  let F (z : Torus b.side) (X : Configuration b) := ∑ i : Fin b.particles, q (X i + z)
  have hF : Measurable (Function.uncurry F) := by
    apply Finset.measurable_sum
    intro i _
    exact hq.comp (((measurable_pi_apply i).comp measurable_snd).add measurable_fst)
  have hUniform (x : Torus b.side) :
      (∫⁻ z, q (x + z) ∂ν) = ∫⁻ y, q y ∂ν := by
    dsimp only [ν, uniformInsertedRoot]
    rw [lintegral_smul_measure, lintegral_smul_measure]
    simp_rw [add_comm x]
    rw [(measurePreserving_torus_translate_singleton b.side x).lintegral_comp hq]
  have hInner (X : Configuration b) :
      (∫⁻ z, F z X ∂ν) = (b.particles : ℝ≥0∞) * ∫⁻ y, q y ∂ν := by
    have hQ (i : Fin b.particles) : Measurable (fun z : Torus b.side ↦ q (X i + z)) :=
      hq.comp (measurable_const.add measurable_id)
    calc
      _ = ∑ i : Fin b.particles, ∫⁻ z, q (X i + z) ∂ν :=
        lintegral_finsetSum _ (fun i _ ↦ hQ i)
      _ = _ := by simp only [hUniform, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (∫⁻ z, ∫⁻ X, F z X ∂μ ∂ν) = (b.particles : ℝ≥0∞) * ∫⁻ y, q y ∂ν
  rw [lintegral_lintegral_swap hF.aemeasurable]
  simp_rw [hInner, lintegral_const, measure_univ, mul_one]

/-- A translated seam can be chosen with loss bounded by the collar
volume fraction times the original particle count and any positive tolerance. -/
theorem exists_cutting_seam_numberLoss_le (b : Box) (μ : Measure (Configuration b))
    [IsProbabilityMeasure μ] {q : Torus b.side → ℝ≥0∞} (hq : Measurable q)
    {w ε : ℝ} (hw : 0 ≤ w) (hε : 0 < ε)
    (hBound : ∀ y, q y ≤ (cuttingSeamCollar b.side w).indicator (fun _ ↦ (1 : ℝ≥0∞)) y) :
    ∃ z, cuttingNumberLoss b μ q z ≤ ENNReal.ofReal ((b.particles : ℝ) * (6 * w / b.side.val) + ε) := by
  let K := (b.particles : ℝ) * (6 * w / b.side.val)
  let ν := uniformInsertedRoot b.side
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (by norm_num) hw) b.side.property.le)
  have hQ : (∫⁻ y, q y ∂ν) ≤ ENNReal.ofReal (6 * w / b.side.val) := by
    refine (lintegral_mono hBound).trans ?_
    rw [lintegral_indicator (measurableSet_cuttingSeamCollar b.side w), lintegral_const, one_mul,
      Measure.restrict_apply_univ]
    exact uniformInsertedRoot_cuttingSeamCollar_le b.side hw
  have hMean : (∫⁻ z, cuttingNumberLoss b μ q z ∂ν) ≤ ENNReal.ofReal K := by
    rw [lintegral_cuttingNumberLoss_eq b μ hq, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    gcongr
  by_contra! h
  have hOver := lintegral_mono (μ := ν) (fun z ↦ (h z).le)
  rw [lintegral_const, measure_univ, mul_one] at hOver
  have hR := (ENNReal.ofReal_le_ofReal_iff hK).mp (hOver.trans hMean)
  linarith

end
end BoseEinstein
