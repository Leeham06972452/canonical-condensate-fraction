import BoseEinstein.VacancyLoopKernel
import BoseEinstein.VacancyPhysicalTraceOperator
import BoseEinstein.WeightedKernelRows

/-!
# The physical trace of vacancy observations

The two pinned vacancy branches give the permutation average of their
endpoint kernels. Their labelled half-period operator computes this
trace in the occupation basis and in the physical hard-sphere basis.
-/

namespace BoseEinstein

open MeasureTheory Filter
open OAI.HardSphere
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section

private def occupationContinuousWave (b : Box) (k : Occupation b.particles) : C(Configuration b, ℂ) :=
  occupationNormalization k • ∑ j : AssignmentFiber k, configurationWave b j.val

private theorem occupationBasis_eq_toLp_continuous (b : Box) (k : Occupation b.particles) :
    ((occupationBasis b) k).val = ContinuousMap.toLp 2 volume ℂ (occupationContinuousWave b k) := by
  simp only [occupationBasis_apply, occupationVector, occupationWave, occupationContinuousWave, map_smul, map_sum,
    configurationFourierBasis_apply, configurationFourierVector]

set_option maxHeartbeats 1400000 in
/-- The unnormalized canonical mass of the vacancy observation is
exactly the trace of the masked hard-sphere heat steps. -/
theorem permutationLoopMeasure_vacancyDyadicEvent_eq_trace (b : Box) (a : {a : ℝ // 0 < a}) (r : ℝ)
    (z : Torus b.side) (T : Temperature) (n : ℕ) :
    permutationLoopMeasure b (.hardSphere a) (T.val⁻¹ / 2) (vacancyDyadicEvent b (T.val⁻¹ / 2) r z n) =
      ENNReal.ofReal (∑' i, ‖(hardSphereVacancyStep b a r z T n ^ (2 ^ n : ℕ)) (hardSphereEigenbasis b a i)‖ ^ 2) := by
  let s := T.val⁻¹ / 2
  let t := (vacancyStepTemperature T n).val⁻¹
  let A := labelledVacancyStep b a r z t ^ (2 ^ n : ℕ)
  let K := vacancyMeshBridgeKernel b a.val r s z n
  let w (ω : ConfigurationPath b.particles b.side) := ENNReal.ofReal (vacancyPathMeshWeight b a.val r z n ω)
  have hs : 0 < s := div_pos (inv_pos.mpr T.property) (by norm_num)
  have ht : 0 < t := inv_pos.mpr (vacancyStepTemperature T n).property
  have hw : Measurable w := (measurable_vacancyPathMeshWeight b a.val r z n).ennreal_ofReal
  have hK : Measurable K := measurable_vacancyMeshBridgeKernel b a.val r s z n
  have hw₁ (ω : ConfigurationPath b.particles b.side) : w ω ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (abs_vacancyPathMeshWeight_le b a.val r z n ω))
  have hwR : (fun ω ↦ (w ω).toReal) = vacancyPathMeshWeight b a.val r z n := by
    funext ω
    exact ENNReal.toReal_ofReal (vacancyPathMeshWeight_nonneg b a.val r z n ω)
  obtain ⟨C, hC, hB⟩ := vacancyMeshBridgeKernel_bounded b a.val r hs z n
  have hA (k : Occupation b.particles) :
      A ((occupationBasis b) k).val =ᵐ[volume]
        fun X ↦ ⟪boundedEndpointKernelRow b hK hC hB X, ((occupationBasis b) k).val⟫_ℂ := by
    let g := occupationContinuousWave b k
    have hgLp : MemLp (g : Configuration b → ℂ) 2 (volume : Measure (Configuration b)) :=
      MemLp.of_bound g.continuous.measurable.aestronglyMeasurable ‖g‖ (Eventually.of_forall g.norm_coe_le_norm)
    have hgEq : ((occupationBasis b) k).val = hgLp.toLp g := by
      rw [occupationBasis_eq_toLp_continuous]
      apply Lp.ext
      exact (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume g).trans hgLp.coeFn_toLp.symm
    have h₁ := labelledVacancyStep_dyadic_toLp_ae b a r z ht n g.continuous.measurable hgLp g.norm_coe_le_norm
    have hTime : ((2 ^ n : ℕ) : ℝ) * t = s := vacancyStepTemperature_halfTime T n
    rw [hTime, ← hgEq] at h₁
    have h₂ := weightedFreePathAverage_ae_eq_bridgeEndpointIntegral b hs hw hw₁ hC hB
      g.continuous.measurable g.norm_coe_le_norm
    rw [hwR] at h₂
    refine h₁.trans (h₂.trans ?_)
    exact Eventually.of_forall fun X ↦ by
      change (∫ Y, ((K (X, Y)).toReal : ℂ) * g Y) =
        ⟪boundedEndpointKernelRow b hK hC hB X, ((occupationBasis b) k).val⟫_ℂ
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [boundedEndpointKernelRow_ae b hK hC hB X, hgLp.coeFn_toLp] with Y hY hgY
      have hgY' : ((occupationBasis b) k).val Y = g Y := by rw [hgEq]; exact hgY
      change ((K (X, Y)).toReal : ℂ) * g Y =
        ⟪boundedEndpointKernelRow b hK hC hB X Y, ((occupationBasis b) k).val Y⟫_ℂ
      rw [RCLike.inner_apply, hY, hgY', Complex.conj_ofReal, mul_comm]
  have hKernel := occupationTrace_eq_boundedEndpointKernel b hK hC hB A hA
  rw [permutationLoopMeasure_vacancyDyadicEvent, ← hKernel]
  exact occupationTrace_labelledVacancyHalf_eq_physical b a r z T n

end
end BoseEinstein
