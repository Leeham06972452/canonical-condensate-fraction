import BoseEinstein.HardSphereSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# A uniform shell-volume bound on the cubic torus

Centered representatives preserve volume on a fundamental cube.
The Euclidean annulus therefore bounds the torus shell, with a bound
linear in its radial width.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private def centralCoordinate (L : SideLength) (x : AddCircle L.val) : ℝ :=
  ((AddCircle.equivIoc L.val (-L.val / 2)) x).val

theorem centralCoordinate_projects (L : SideLength) (x : AddCircle L.val) :
    (centralCoordinate L x : AddCircle L.val) = x :=
  (AddCircle.equivIoc L.val (-L.val / 2)).symm_apply_apply x

private theorem centralCoordinate_abs_le (L : SideLength) (x : AddCircle L.val) :
    |centralCoordinate L x| ≤ L.val / 2 := by
  have h := ((AddCircle.equivIoc L.val (-L.val / 2)) x).property
  apply abs_le.mpr
  change -L.val / 2 < centralCoordinate L x ∧ centralCoordinate L x ≤ -L.val / 2 + L.val at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem measurePreserving_centralCoordinate (L : SideLength) :
    MeasurePreserving (centralCoordinate L) (volume : Measure (AddCircle L.val))
      ((volume : Measure ℝ).restrict (Ioc (-L.val / 2) (-L.val / 2 + L.val))) :=
  (measurePreserving_subtype_coe measurableSet_Ioc).comp (AddCircle.measurePreserving_equivIoc L.val)

/-- The position represented in the centered fundamental cube. -/
def centeredPosition (L : SideLength) (x : Torus L) : Position :=
  WithLp.toLp 2 (fun j ↦ centralCoordinate L (x j))

theorem torusDistance_zero_eq_norm_centeredPosition (L : SideLength) (x : Torus L) :
    torusDistance L x 0 = ‖centeredPosition L x‖ := by
  rw [torusDistance, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change dist (x j) 0 ^ 2 = ‖centralCoordinate L (x j)‖ ^ 2
  have hNorm : ‖(centralCoordinate L (x j) : AddCircle L.val)‖ = |centralCoordinate L (x j)| :=
    (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr
      (by simpa only [abs_of_pos L.property] using centralCoordinate_abs_le L (x j))
  conv_lhs => rw [dist_zero_right, ← centralCoordinate_projects L (x j), hNorm]
  rw [Real.norm_eq_abs]

theorem map_centeredPosition_le_volume (L : SideLength) :
    Measurable (centeredPosition L) ∧
      Measure.map (centeredPosition L) volume ≤ (volume : Measure Position) := by
  let Q : Set (Fin 3 → ℝ) := univ.pi (fun _ ↦ Ioc (-L.val / 2) (-L.val / 2 + L.val))
  let f (x : Torus L) (j : Fin 3) := centralCoordinate L (x j)
  have hf : MeasurePreserving f (volume : Measure (Torus L)) ((volume : Measure (Fin 3 → ℝ)).restrict Q) := by
    change MeasurePreserving f (Measure.pi fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val)))
      ((Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)).restrict Q)
    dsimp only [Q]
    rw [Measure.restrict_pi_pi]
    exact measurePreserving_pi _ _ (fun _ ↦ measurePreserving_centralCoordinate L)
  let e : (Fin 3 → ℝ) ↪ Position := ⟨WithLp.toLp 2, (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).injective⟩
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin 3)
  refine ⟨he.measurable.comp hf.measurable, ?_⟩
  change Measure.map (e ∘ f) volume ≤ _
  rw [← Measure.map_map he.measurable hf.measurable, hf.map_eq, ← he.map_eq]
  exact Measure.map_mono Measure.restrict_le_self he.measurable

private theorem volume_euclideanShell_le {a R : ℝ} (ha : 0 ≤ a) (haR : a ≤ R) :
    (volume : Measure Position) {p | a ≤ ‖p‖ ∧ ‖p‖ ≤ R} ≤ ENNReal.ofReal (4 * Real.pi * R ^ 2 * (R - a)) := by
  have hR := ha.trans haR
  let k := Real.pi * 4 / 3
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hAnn : {p : Position | a ≤ ‖p‖ ∧ ‖p‖ ≤ R} =
      Metric.closedBall (0 : Position) R \ Metric.ball (0 : Position) a := by
    ext p
    simp only [mem_ofPred_eq, mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt, and_comm]
  have hSub : Metric.ball (0 : Position) a ⊆ Metric.closedBall 0 R :=
    fun p hp ↦ (Metric.mem_ball.mp hp).le.trans haR
  have hFin : (volume : Measure Position) (Metric.ball 0 a) ≠ ∞ := by
    rw [EuclideanSpace.volume_ball_fin_three]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hb (r : ℝ) (hr : 0 ≤ r) :
      (volume : Measure Position) (Metric.ball 0 r) = ENNReal.ofReal (r ^ 3 * k) := by
    rw [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_mul (pow_nonneg hr _), ENNReal.ofReal_pow hr]
  have hc : (volume : Measure Position) (Metric.closedBall 0 R) = ENNReal.ofReal (R ^ 3 * k) := by
    rw [EuclideanSpace.volume_closedBall_fin_three, ENNReal.ofReal_mul (pow_nonneg hR _), ENNReal.ofReal_pow hR]
  rw [hAnn, measure_sdiff hSub Metric.isOpen_ball.measurableSet.nullMeasurableSet hFin,
    hb a ha, hc, ← ENNReal.ofReal_sub _ (mul_nonneg (pow_nonneg ha _) hk)]
  apply ENNReal.ofReal_le_ofReal
  have hsa : a ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ ha haR 2
  have hma : R * a ≤ R ^ 2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_left haR hR
  have hPoly : (R - a) * (R ^ 2 + R * a + a ^ 2) ≤ (R - a) * (3 * R ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr haR)
  calc
    _ = k * ((R - a) * (R ^ 2 + R * a + a ^ 2)) := by ring
    _ ≤ k * ((R - a) * (3 * R ^ 2)) := mul_le_mul_of_nonneg_left hPoly hk
    _ = _ := by dsimp only [k]; ring

set_option maxHeartbeats 450000 in
/-- The shell bound is uniform in the side length and in the center. -/
theorem volume_torusShell_le (L : SideLength) (x : Torus L) {a R : ℝ} (ha : 0 ≤ a) (haR : a ≤ R) :
    (volume : Measure (Torus L)) {y | a ≤ torusDistance L x y ∧ torusDistance L x y ≤ R} ≤
      ENNReal.ofReal (4 * Real.pi * R ^ 2 * (R - a)) := by
  let _ : (volume : Measure (Torus L)).IsAddRightInvariant := IsAddLeftInvariant.isAddRightInvariant
  let f (y : Torus L) := centeredPosition L (y - x)
  let S : Set Position := {p | a ≤ ‖p‖ ∧ ‖p‖ ≤ R}
  have hS : MeasurableSet S := (measurableSet_le measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)
  have hShift := measurePreserving_sub_right (volume : Measure (Torus L)) x
  have hf : Measurable f := (map_centeredPosition_le_volume L).1.comp hShift.measurable
  have hMap : Measure.map f volume ≤ (volume : Measure Position) := by
    change Measure.map (centeredPosition L ∘ fun y ↦ y - x) volume ≤ _
    rw [← Measure.map_map (map_centeredPosition_le_volume L).1 hShift.measurable, hShift.map_eq]
    exact (map_centeredPosition_le_volume L).2
  have hNorm (y : Torus L) : torusDistance L x y = ‖f y‖ := by
    rw [torusDistance_comm, ← torusDistance_zero_eq_norm_centeredPosition]
    simp only [torusDistance, Pi.sub_apply, Pi.zero_apply, dist_eq_norm, sub_zero]
  calc
    _ = Measure.map f volume S := by
      rw [Measure.map_apply hf hS]
      congr 1
      ext y
      simp only [hNorm, mem_ofPred_eq, mem_preimage, S]
    _ ≤ (volume : Measure Position) S := Measure.le_iff.1 hMap S hS
    _ ≤ _ := volume_euclideanShell_le ha haR

/-- A nonnegative radial integral on the torus is bounded by the same
integral over all Euclidean space. -/
theorem lintegral_torusDistance_le_position (L : SideLength) (x : Torus L)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y : Torus L, F (torusDistance L x y)) ≤ ∫⁻ y : Position, F ‖y‖ := by
  let _ : (volume : Measure (Torus L)).IsAddRightInvariant := IsAddLeftInvariant.isAddRightInvariant
  let μ := (volume : Measure (Torus L))
  let G (y : Position) := F ‖y‖
  let f := centeredPosition L
  let τ (y : Torus L) := y - x
  have hf := (map_centeredPosition_le_volume L).1
  have hG : Measurable G := hF.comp continuous_norm.measurable
  have hτ : MeasurePreserving τ μ μ := measurePreserving_sub_right μ x
  have hNorm (y : Torus L) : torusDistance L x y = ‖f (τ y)‖ := by
    rw [torusDistance_comm, ← torusDistance_zero_eq_norm_centeredPosition]
    simp only [τ, torusDistance, Pi.sub_apply, Pi.zero_apply, dist_eq_norm, sub_zero]
  simp_rw [hNorm]
  change (∫⁻ y, G (f (τ y)) ∂μ) ≤ _
  calc
    _ = ∫⁻ y, G (f y) ∂μ := hτ.lintegral_comp (hG.comp hf)
    _ = ∫⁻ p, G p ∂μ.map f := (lintegral_map hG hf).symm
    _ ≤ _ := lintegral_mono' (map_centeredPosition_le_volume L).2 (fun _ ↦ le_rfl)

end
end BoseEinstein
