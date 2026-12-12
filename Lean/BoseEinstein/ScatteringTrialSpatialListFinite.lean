import BoseEinstein.ScatteringTrialSpatialListMass
import BoseEinstein.ScatteringTrialKernelPointwise
import BoseEinstein.RescaledIdealHeatSeries

/-!
# Finite total intensity of the spatial loop and open-chain process
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal BigOperators NNReal ComplexConjugate
open private norm_planeWave from BoseEinstein.OpenCycleMagnitude
open private torus_volume_univ from BoseEinstein.ScatteringTrialConstantModePosition
open private scatteringSpatialThermalKernel_ne_top from BoseEinstein.ScatteringTrialKernelPointwise

noncomputable section

private theorem scatteringThermalStepMass_pow (β m : ℝ) (n : ℕ) :
    scatteringThermalStepMass β m ^ (n + 1) = scatteringThermalStepMass (rescaledCycleTime β n) m := by
  unfold scatteringThermalStepMass
  rw [← ENNReal.ofReal_pow (Real.exp_nonneg _)]
  have h : Real.exp (-(β * m)) ^ (n + 1) = Real.exp (-(rescaledCycleTime β n * m)) :=
    (massiveCycleWeight_eq_pow β m n).symm.trans (by rw [massiveCycleWeight, neg_mul])
  exact congrArg ENNReal.ofReal h

private theorem toReal_scatteringSpatialKernel_diag (L : SideLength) {β : ℝ} (hβ : 0 < β)
    (m : ℝ) (x : Torus L) :
    (scatteringSpatialThermalKernel L β m x x).toReal =
      (∑' k, massiveIdealModeWeight L β m k) * (L.val ^ 3)⁻¹ := by
  have h := congrArg Complex.re (tsum_scatteringThermalKernelMode_eq L hβ m x x)
  rw [Complex.ofReal_re] at h
  have hs (k : Mode) : scatteringThermalKernelMode L β m x x k =
      (massiveIdealModeWeight L β m k * (L.val ^ 3)⁻¹ : ℝ) := by
    unfold scatteringThermalKernelMode
    rw [mul_assoc, mul_comm (conj (planeWave L k x)), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_planeWave, inv_pow, Real.sq_sqrt (pow_nonneg L.property.le 3), Complex.ofReal_mul]
  simp_rw [hs, ← Complex.ofReal_tsum, Complex.ofReal_re, tsum_mul_right] at h
  exact h.symm

private theorem scatteringSpatialLoopDensity_mass_eq_trace (L : SideLength) {β : ℝ}
    (hβ : 0 < β) (m : ℝ) (n : ℕ) :
    (∫⁻ X, scatteringSpatialLoopDensity L β m n X ∂Measure.pi (fun _ ↦ volume)) =
      (n + 1 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (∑' k, massiveIdealModeWeight L β m k ^ (n + 1)) := by
  let t := rescaledCycleTime β n
  have ht : 0 < t := rescaledCycleTime_pos hβ n
  let V := L.val ^ 3
  have hV : 0 < V := pow_pos L.property _
  have hK : scatteringThermalStepMass β m ^ (n + 1) *
        freeTorusHeatKernel L ((n + 1 : ℕ) * (rescaledKineticCoefficient * β)) 0 0 =
      scatteringSpatialThermalKernel L t m 0 0 := by
    unfold scatteringSpatialThermalKernel
    rw [scatteringThermalStepMass_pow]
    congr 2
    dsimp only [t, rescaledCycleTime]
    push_cast
    ring
  have hQ (k : Mode) : massiveIdealModeWeight L t m k = massiveIdealModeWeight L β m k ^ (n + 1) := by
    simp only [massiveIdealModeWeight, ← Real.exp_nat_mul, idealModeGap, t, rescaledCycleTime]
    congr 1
    push_cast
    ring
  let s := ∑' k, massiveIdealModeWeight L t m k
  have hs : 0 ≤ s := tsum_nonneg (fun _ ↦ Real.exp_nonneg _)
  rw [lintegral_scatteringSpatialLoopDensity L hβ m n, torus_volume_univ, mul_assoc, mul_assoc, ← mul_assoc
    (scatteringThermalStepMass β m ^ (n + 1)), hK]
  congr 1
  rw [← ENNReal.ofReal_toReal (scatteringSpatialThermalKernel_ne_top L ht m 0 0),
    toReal_scatteringSpatialKernel_diag L ht m 0, ← ENNReal.ofReal_mul (mul_nonneg hs (inv_nonneg.mpr hV.le))]
  change ENNReal.ofReal (s * V⁻¹ * V) = _
  rw [mul_assoc, inv_mul_cancel₀ hV.ne', mul_one]
  simp_rw [s, hQ]

/-- Total mass of the actual spatial list intensity via its length
partition. -/
theorem scatteringSpatialListIntensity_mass (L : SideLength) {β : ℝ} (hβ : 0 < β) (m D : ℝ) :
    scatteringSpatialListIntensity L β m D univ =
      ∑' n : ℕ, ((n + 1 : ℝ≥0∞)⁻¹ * ENNReal.ofReal
        (∑' k, massiveIdealModeWeight L β m k ^ (n + 1)) +
        ENNReal.ofReal D * (1 - scatteringThermalStepMass β m) ^ 2 *
          scatteringThermalStepMass β m ^ n * (volume : Measure (Torus L)) univ) := by
  rw [scatteringSpatialListIntensity, Measure.sum_apply _ MeasurableSet.univ]
  apply tsum_congr
  intro n
  rw [Measure.map_apply (measurable_coherentPosition_mk _) MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_add_left
      (measurable_scatteringSpatialLoopDensity L β m n),
    scatteringSpatialLoopDensity_mass_eq_trace L hβ m n, lintegral_scatteringSpatialOpenDensity L hβ m D n]


/-- Positive inverse temperature and positive mass give a finite
intensity for the physical collection of ordered spatial lists. -/
theorem isFiniteMeasure_scatteringSpatialListIntensity (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (D : ℝ) :
    IsFiniteMeasure (scatteringSpatialListIntensity L β m D) := by
  constructor
  let q := massiveIdealModeWeight L β m
  let c := Real.exp (-(β * m))
  let r := scatteringThermalStepMass β m
  let Q := ∑' k, q k
  let C := ENNReal.ofReal Q + ENNReal.ofReal D * (1 - r) ^ 2 * (volume : Measure (Torus L)) univ
  have hc : c < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hβ hm))
  have hr : r < 1 := by
    change ENNReal.ofReal c < 1
    exact ENNReal.ofReal_lt_one.mpr hc
  have hQ : Summable q := summable_massiveIdealModeWeight L hβ m
  have hq (k : Mode) : 0 ≤ q k := Real.exp_nonneg _
  have hqC (k : Mode) : q k ≤ c := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _))) hβ.le)
  have hC : C < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, by
    rw [torus_volume_univ]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.pow_lt_top (tsub_le_self.trans_lt ENNReal.one_lt_top))) ENNReal.ofReal_lt_top⟩
  have hWeight (n : ℕ) : ENNReal.ofReal (∑' k, q k ^ (n + 1)) ≤ ENNReal.ofReal Q * r ^ n := by
    have hBound (k : Mode) : q k ^ (n + 1) ≤ q k * c ^ n := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hq k) (hqC k) _) (hq k)
    have hs := hQ.mul_right (c ^ n)
    have hsPow := hs.of_nonneg_of_le (fun k ↦ pow_nonneg (hq k) _) hBound
    have hTrace := hsPow.tsum_le_tsum hBound hs
    rw [tsum_mul_right] at hTrace
    exact (ENNReal.ofReal_le_ofReal hTrace).trans_eq (by
      rw [ENNReal.ofReal_mul (tsum_nonneg hq), ENNReal.ofReal_pow (Real.exp_nonneg _)]
      rfl)
  rw [scatteringSpatialListIntensity_mass L hβ m D]
  calc
    _ ≤ ∑' n : ℕ, C * r ^ n := by
      apply ENNReal.tsum_le_tsum
      intro n
      have hi : (n + 1 : ℝ≥0∞)⁻¹ ≤ 1 := by
        exact ENNReal.inv_le_one.mpr (by simp)
      have hLoop := (mul_le_of_le_one_left (by positivity) hi).trans (hWeight n)
      refine (add_le_add hLoop le_rfl).trans_eq ?_
      unfold C
      rw [add_mul]
      ac_rfl
    _ < ∞ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      exact ENNReal.mul_lt_top hC (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr))

end
end BoseEinstein

