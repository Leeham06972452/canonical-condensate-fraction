import BoseEinstein.CanonicalShortProbePhysicalRoot

/-! A finite-volume canonical short-occupation exponential bound from physical root masses. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- A normalized physical short-cycle moment requiring no weighted bridge
premise. The cost of the coarse weighted-root estimate appears exactly as
a shift of the exponent in the one-cycle thermal weights. -/
theorem mgf_canonicalShortCycleProbeCount_le_physicalThermalSum (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (Q : ℕ) {field : ℝ} (hfield : 0 ≤ field)
    {μ : ℝ}
    (hRatio : ∀ k ≤ b.particles,
      ENNReal.ofReal (interactionPartitionFunction (b.withParticles (b.particles - k)) v T) /
        ENNReal.ofReal (interactionPartitionFunction b v T) ≤ ENNReal.ofReal (Real.exp (T.val⁻¹ * μ * k))) :
    mgf (canonicalShortCycleProbeCount b T D Q) (canonicalLoopMeasure b v T) field ≤
      Real.exp (field * (volume : Measure (Torus b.side)).real D *
        ∑ j : Fin Q, Real.exp ((T.val⁻¹ * μ + field) * (j.val + 1 : ℕ)) *
          (freeTorusHeatKernel b.side ((j.val + 1 : ℕ) * T.val⁻¹) 0 0).toReal) := by
  let V := (volume : Measure (Torus b.side)).real D
  let gain := ENNReal.ofReal (Real.exp (T.val⁻¹ * μ))
  let H (d : ℕ) := freeTorusHeatKernel b.side (d * T.val⁻¹) 0 0
  let M (d : ℕ) := ENNReal.ofReal (Real.exp (field * d)) * (volume : Measure (Torus b.side)) D * H d
  let A (d : ℕ) := ENNReal.ofReal field * M d
  have hH {d : ℕ} (hd : 0 < d) : H d ≠ ∞ := freeTorusHeatKernel_ne_top b.side
    (mul_pos (Nat.cast_pos.mpr hd) (inv_pos.mpr T.property)) _ _
  have hGain (k : ℕ) : gain ^ k = ENNReal.ofReal (Real.exp (T.val⁻¹ * μ * k)) := by
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul, mul_comm (k : ℝ)]
  have hOne (d : ℕ) (hd : 0 < d) (_hdQ : d ≤ Q) (κ : Equiv.Perm (Fin d))
      (hCycle : canonicalShortCycleSets κ d = {Finset.univ}) :=
    lintegral_canonicalCycleProbeExcess_unrooted_le (b.withParticles d) T hd hD hfield κ (M d)
      (fun i s ↦ freePermutationLoopMeasure_singleCycle_weightedPhaseRoot_le b T hd κ hCycle hD hfield i s false)
      (fun i s ↦ freePermutationLoopMeasure_singleCycle_weightedPhaseRoot_le b T hd κ hCycle hD hfield i s true)
  refine (mgf_canonicalShortCycleProbeCount_le_of_singleCycleActivity b v T hZ hD Q hfield gain ENNReal.ofReal_ne_top
    (fun k hk ↦ (hRatio k hk).trans_eq (hGain k).symm) A
    (fun j ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (hH j.val.succ_pos))) hOne).trans
    (Real.exp_le_exp.mpr ?_)
  apply le_of_eq
  have hTerm (j : Fin Q) : (gain ^ (j.val + 1) * A (j.val + 1)).toReal =
      field * V * (Real.exp ((T.val⁻¹ * μ + field) * (j.val + 1 : ℕ)) * (H (j.val + 1)).toReal) := by
    rw [hGain]
    simp only [A, M, V, measureReal_def, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal hfield]
    rw [add_mul, Real.exp_add]
    ring
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ ↦ hTerm j)

/-- A concrete canonical exponential occupation bound under a thermal
fraction condition for the shifted fugacity. -/
theorem mgf_canonicalShortCycleProbeCount_le_of_physicalThermalFraction (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (Q : ℕ) {field : ℝ} (hfield : 0 ≤ field)
    {μ thermal : ℝ}
    (hRatio : ∀ k ≤ b.particles,
      ENNReal.ofReal (interactionPartitionFunction (b.withParticles (b.particles - k)) v T) /
        ENNReal.ofReal (interactionPartitionFunction b v T) ≤ ENNReal.ofReal (Real.exp (T.val⁻¹ * μ * k)))
    (hThermal : (∑ j : Fin Q, Real.exp ((T.val⁻¹ * μ + field) * (j.val + 1 : ℕ)) *
      (freeTorusHeatKernel b.side ((j.val + 1 : ℕ) * T.val⁻¹) 0 0).toReal) ≤ thermal) :
    mgf (canonicalShortCycleProbeCount b T D Q) (canonicalLoopMeasure b v T) field ≤
      Real.exp (field * (volume : Measure (Torus b.side)).real D * thermal) :=
  (mgf_canonicalShortCycleProbeCount_le_physicalThermalSum b v T hZ hD Q hfield hRatio).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hThermal (mul_nonneg hfield measureReal_nonneg)))

end
end BoseEinstein
