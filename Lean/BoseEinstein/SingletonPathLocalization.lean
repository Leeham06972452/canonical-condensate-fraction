import BoseEinstein.SingletonFreeLaw
import BoseEinstein.TorusShellVolume
import BoseEinstein.TorusCloseChain
import OAI.Analysis.HardSphere.Cutoffs.MeshEvents

/-!
# Uniform localization of a single Brownian path by its starting position
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The Euclidean noise bound used for the volume of starting positions
from which a singleton free path can reach a prescribed ball. -/
def singletonNoiseRadius (t : ℝ) (w : CoordinatePaths 1) : ℝ :=
  (3 * Real.sqrt (2 * t)) * PathCutoff.noiseSize w

theorem singletonNoiseRadius_nonneg (t : ℝ) (w : CoordinatePaths 1) :
    0 ≤ singletonNoiseRadius t w :=
  mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (PathCutoff.noiseSize_nonneg w)

theorem torusDistance_freeSingleton_start_le (L : SideLength) (t : ℝ) (w : CoordinatePaths 1)
    (X : Configuration ⟨1, L⟩) (u : Time) :
    torusDistance L (freeTrajectory 1 L t w X u 0) (X 0) ≤ singletonNoiseRadius t w := by
  let M := Real.sqrt (2 * t) * PathCutoff.noiseSize w
  have hc (j : Fin 3) : dist (freeTrajectory 1 L t w X u 0 j) (X 0 j) ≤ M :=
    (FreeVisits.freeTrajectory_coord_dist_le L t w X 0 u j).trans
      (mul_le_mul_of_nonneg_left (PathCutoff.noiseSize_coord w j) (Real.sqrt_nonneg _))
  have h := FreeVisits.torusDistance_le_three_of_coord L (freeTrajectory 1 L t w X u 0) (X 0)
    (mul_nonneg (Real.sqrt_nonneg _) (PathCutoff.noiseSize_nonneg w)) hc
  change OAI.HardSphere.torusDistance L (freeTrajectory 1 L t w X u 0) (X 0) ≤ singletonNoiseRadius t w
  simpa only [singletonNoiseRadius, mul_assoc, M] using h

set_option maxHeartbeats 850000 in
private theorem volume_singletonStartBall_le (L : SideLength) (z : Torus L) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Configuration ⟨1, L⟩)) {X | torusDistance L z (X 0) ≤ r} ≤
      ENNReal.ofReal (4 * Real.pi * r ^ 3) := by
  let A := {x : Torus L | torusDistance L z x ≤ r}
  have hA : MeasurableSet A := measurableSet_le (measurable_torusDistance_at L z) measurable_const
  have hMap := (measurePreserving_singletonConfiguration_apply ⟨1, L⟩).measure_preimage hA.nullMeasurableSet
  change (volume : Measure (Configuration ⟨1, L⟩)) ((fun X : Configuration ⟨1, L⟩ ↦ X 0) ⁻¹' A) ≤ _
  rw [hMap]
  have h : A = {x : Torus L | 0 ≤ torusDistance L z x ∧ torusDistance L z x ≤ r} := by
    ext x
    exact ⟨fun hx ↦ ⟨Real.sqrt_nonneg _, hx⟩, And.right⟩
  rw [h]
  refine (volume_torusShell_le L z (a := 0) (R := r) le_rfl hr).trans_eq ?_
  rw [sub_zero, show 4 * Real.pi * r ^ 2 * r = 4 * Real.pi * r ^ 3 by ring]

set_option maxHeartbeats 1000000 in
/-- A local path event restricted to a set of noises costs at most the
volume of the possible starting positions, integrated over those noises. -/
theorem freeSingletonPathLaw_localEvent_le (L : SideLength) (t : ℝ) (z : Torus L) {R : ℝ}
    (hR : 0 ≤ R) {E : Set (ConfigurationPath 1 L)} (hE : MeasurableSet E)
    {S : Set (CoordinatePaths 1)} (hS : MeasurableSet S)
    (hTest : ∀ w X, freeTrajectory 1 L t w X ∈ E → w ∈ S ∧
      ∃ u : Time, torusDistance L z (freeTrajectory 1 L t w X u 0) ≤ R) :
    freePathLaw 1 L t E ≤ ∫⁻ w in S,
      ENNReal.ofReal (4 * Real.pi * (R + singletonNoiseRadius t w) ^ 3) ∂coordinateWiener 1 := by
  let ν := (volume : Measure (Configuration ⟨1, L⟩))
  let μ := coordinateWiener 1
  let G (p : CoordinatePaths 1 × Configuration ⟨1, L⟩) := freeTrajectory 1 L t p.1 p.2
  let W (w : CoordinatePaths 1) := ENNReal.ofReal (4 * Real.pi * (R + singletonNoiseRadius t w) ^ 3)
  have hG : Measurable G := (freeTrajectory_continuous 1 L t).measurable
  have hSection (w : CoordinatePaths 1) : ν {X | G (w, X) ∈ E} ≤ S.indicator W w := by
    by_cases hw : w ∈ S
    · rw [Set.indicator_of_mem hw]
      calc
        _ ≤ ν {X | torusDistance L z (X 0) ≤ R + singletonNoiseRadius t w} := by
          apply measure_mono
          intro X hX
          obtain ⟨u, hu⟩ := (hTest w X hX).2
          have hTriangle : torusDistance L z (X 0) ≤ torusDistance L z (freeTrajectory 1 L t w X u 0) +
              torusDistance L (freeTrajectory 1 L t w X u 0) (X 0) :=
            OAI.HardSphere.torusDistance_triangle' L z (freeTrajectory 1 L t w X u 0) (X 0)
          exact hTriangle.trans
            (add_le_add hu (torusDistance_freeSingleton_start_le L t w X u))
        _ ≤ W w := volume_singletonStartBall_le L z (add_nonneg hR (singletonNoiseRadius_nonneg t w))
    · rw [Set.indicator_of_notMem hw]
      have hEmpty : {X | G (w, X) ∈ E} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun X hX ↦ hw (hTest w X hX).1)
      rw [hEmpty, measure_empty]
  change (μ.prod ν).map G E ≤ _
  rw [Measure.map_apply hG hE, Measure.prod_apply (hE.preimage hG), ← lintegral_indicator hS W]
  exact lintegral_mono hSection

private theorem singletonNoiseRadius_memLp (t : ℝ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (singletonNoiseRadius t) p (coordinateWiener 1) :=
  (PathCutoff.noiseSize_memLp p hp).const_mul (3 * Real.sqrt (2 * t))

set_option maxHeartbeats 650000 in
private theorem lintegral_localWeight_rpow_ne_top (t : ℝ) :
    (∫⁻ w, (ENNReal.ofReal ((1 + singletonNoiseRadius t w) ^ 3)) ^ (2 : ℝ) ∂coordinateWiener 1) ≠ ∞ := by
  let F (w : CoordinatePaths 1) := 1 + singletonNoiseRadius t w
  have hOne : MemLp (fun _ : CoordinatePaths 1 ↦ (1 : ℝ)) 6 (coordinateWiener 1) := memLp_const 1
  have hNoise := singletonNoiseRadius_memLp t 6 (by norm_num)
  have hF : MemLp F 6 (coordinateWiener 1) := hOne.add hNoise
  have hF₀ (w : CoordinatePaths 1) : 0 ≤ F w :=
    add_nonneg zero_le_one (singletonNoiseRadius_nonneg t w)
  have hI : Integrable (fun w ↦ F w ^ 6) (coordinateWiener 1) := by
    have hPow : Integrable (fun w : CoordinatePaths 1 ↦ ‖F w‖ ^ (6 : ℕ)) (coordinateWiener 1) :=
      hF.integrable_norm_pow (by norm_num : (6 : ℕ) ≠ 0)
    exact hPow.congr (Eventually.of_forall (fun w ↦ by
      change ‖F w‖ ^ (6 : ℕ) = F w ^ 6
      rw [Real.norm_of_nonneg (hF₀ w)]))
  have hPow (w : CoordinatePaths 1) : (ENNReal.ofReal (F w ^ 3)) ^ (2 : ℝ) = ENNReal.ofReal (F w ^ 6) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (pow_nonneg (hF₀ w) 3), ← pow_mul]
  change (∫⁻ w, (ENNReal.ofReal (F w ^ 3)) ^ (2 : ℝ) ∂coordinateWiener 1) ≠ ∞
  simp_rw [hPow]
  exact (lintegral_ofReal_ne_top_iff_integrable hI.aestronglyMeasurable
    (Eventually.of_forall (fun w ↦ pow_nonneg (hF₀ w) 6))).mpr hI

private theorem setLIntegral_le_L2_mul_measure_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hS : MeasurableSet S) {B : X → ℝ≥0∞} (hB : Measurable B) :
    (∫⁻ w in S, B w ∂μ) ≤ (∫⁻ w, B w ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (μ S) ^ (1 / 2 : ℝ) := by
  let I : X → ℝ≥0∞ := S.indicator 1
  have hI : Measurable I := measurable_const.indicator hS
  have hTwo : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hP (x : X) : S.indicator B x = (B * I) x := by
    change S.indicator B x = B x * I x
    by_cases hx : x ∈ S <;> simp [I, hx]
  have hPow (x : X) : I x ^ (2 : ℝ) = I x := by
    by_cases hx : x ∈ S <;> simp [I, hx]
  rw [← lintegral_indicator hS B, lintegral_congr hP]
  simpa only [hPow, I, lintegral_indicator_one hS] using
    ENNReal.lintegral_mul_le_Lp_mul_Lq μ hTwo hB.aemeasurable hI.aemeasurable

set_option maxHeartbeats 950000 in
/-- The local starting-volume bound combined with Cauchy--Schwarz gives
a cubic radius cost times the square root of the noise-event probability. -/
theorem exists_freeSingletonPathLaw_localEvent_le_rpow (t : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (L : SideLength) (z : Torus L) {R : ℝ},
      0 ≤ R → ∀ {E : Set (ConfigurationPath 1 L)}, MeasurableSet E →
        ∀ {S : Set (CoordinatePaths 1)}, MeasurableSet S →
          (∀ w X, freeTrajectory 1 L t w X ∈ E → w ∈ S ∧
            ∃ u : Time, torusDistance L z (freeTrajectory 1 L t w X u 0) ≤ R) →
          freePathLaw 1 L t E ≤ C * ENNReal.ofReal ((1 + R) ^ 3) *
            (coordinateWiener 1 S) ^ (1 / 2 : ℝ) := by
  let μ := coordinateWiener 1
  let B (w : CoordinatePaths 1) := ENNReal.ofReal ((1 + singletonNoiseRadius t w) ^ 3)
  let A := (∫⁻ w, B w ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
  let P := ENNReal.ofReal (4 * Real.pi)
  have hA : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (lintegral_localWeight_rpow_ne_top t)
  have hB : Measurable B :=
    ((PathCutoff.noiseSize_continuous.measurable.const_mul _).const_add 1 |>.pow_const 3).ennreal_ofReal
  refine ⟨P * A, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA, ?_⟩
  intro L z R hR E hE S hS hTest
  let D := ENNReal.ofReal ((1 + R) ^ 3)
  have hPoint (w : CoordinatePaths 1) :
      ENNReal.ofReal (4 * Real.pi * (R + singletonNoiseRadius t w) ^ 3) ≤ (P * D) * B w := by
    have hw := singletonNoiseRadius_nonneg t w
    have hLe : R + singletonNoiseRadius t w ≤ (1 + R) * (1 + singletonNoiseRadius t w) := by
      nlinarith [mul_nonneg hR hw]
    have hP : 0 ≤ 4 * Real.pi := by positivity
    have hD : 0 ≤ (1 + R) ^ 3 := pow_nonneg (by positivity) _
    change _ ≤ (ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal ((1 + R) ^ 3)) *
      ENNReal.ofReal ((1 + singletonNoiseRadius t w) ^ 3)
    rw [← ENNReal.ofReal_mul hP, ← ENNReal.ofReal_mul (mul_nonneg hP hD)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 4 * Real.pi * ((1 + R) * (1 + singletonNoiseRadius t w)) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hR hw) hLe 3) hP
      _ = _ := by
        rw [mul_pow]
        exact (mul_assoc _ _ _).symm
  calc
    _ ≤ ∫⁻ w in S, ENNReal.ofReal (4 * Real.pi * (R + singletonNoiseRadius t w) ^ 3) ∂μ :=
      freeSingletonPathLaw_localEvent_le L t z hR hE hS hTest
    _ ≤ ∫⁻ w in S, (P * D) * B w ∂μ := lintegral_mono hPoint
    _ = (P * D) * ∫⁻ w in S, B w ∂μ := lintegral_const_mul _ hB
    _ ≤ (P * D) * (A * (μ S) ^ (1 / 2 : ℝ)) := mul_le_mul' le_rfl (setLIntegral_le_L2_mul_measure_rpow hS hB)
    _ = _ := by
      change (P * D) * (A * (μ S) ^ (1 / 2 : ℝ)) = (P * A) * D * (μ S) ^ (1 / 2 : ℝ)
      ac_rfl

end
end BoseEinstein
