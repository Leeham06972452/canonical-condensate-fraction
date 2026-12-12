import BoseEinstein.HalfPeriodEntropy
import BoseEinstein.HalfPeriodExchangeability
import BoseEinstein.PartitionLowerNormal

/-!
# A bath particle's half-period entropy

Projection onto lifted increments and exchangeability distribute the
joint entropy across the particles. The normal-phase partition bounds
give a uniform constant for each bath particle.
-/

namespace BoseEinstein

open Filter MeasureTheory InformationTheory
open scoped ENNReal Topology

noncomputable section

set_option maxHeartbeats 550000 in
theorem klDiv_canonicalHalfIncrementLaw_le_log_partitionRatio (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (i : Fin b.particles) :
    klDiv (canonicalHalfIncrementLaw b v T i) (freeHalfIncrementLaw (T.val⁻¹ / 2)) ≤
      ENNReal.ofReal (Real.log (interactionPartitionFunction b v (doubleTemperature T) /
        interactionPartitionFunction b v T) / (b.particles : ℝ)) := by
  let t := T.val⁻¹ / 2
  let P := canonicalHalfMeasure b v T
  let Q := canonicalHalfReference b v T
  let R := P.map (liftedHalfIncrements b t)
  let μ := canonicalHalfIncrementLaw b v T i
  let ν := freeHalfIncrementLaw t
  let _ := isProbabilityMeasure_canonicalHalfMeasure b v T hZ
  let _ := isProbabilityMeasure_canonicalHalfReference b v T hZ
  let _ := isProbabilityMeasure_canonicalHalfIncrementLaw b v T hZ i
  let _ : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff
    (measurable_liftedHalfIncrements b t).aemeasurable).mpr inferInstance
  let _ : Nonempty (Fin b.particles) := ⟨i⟩
  have hMarg (j : Fin b.particles) : R.map (Function.eval j) = μ := by
    unfold R
    rw [Measure.map_map (measurable_pi_apply j) (measurable_liftedHalfIncrements b t)]
    change canonicalHalfIncrementLaw b v T j = canonicalHalfIncrementLaw b v T i
    exact canonicalHalfIncrementLaw_eq b v T j i
  have hPi := card_mul_klDiv_le_klDiv_pi_of_equal_marginals R μ ν hMarg
  have hMap : Q.map (liftedHalfIncrements b t) = Measure.pi (fun _ : Fin b.particles ↦ ν) :=
    map_canonicalHalfReference_liftedHalfIncrements b v T hZ
  rw [Fintype.card_fin, ← hMap] at hPi
  have hProj := klDiv_map_le P Q (measurable_liftedHalfIncrements b t)
  have hJoint := klDiv_canonicalHalfMeasure_le_log_partitionRatio b v T hZ
  have h := hPi.trans (hProj.trans hJoint)
  have hn : 0 < b.particles := (Nat.zero_le i.val).trans_lt i.isLt
  have hnENN : (b.particles : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hnR : (b.particles : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (ENNReal.mul_le_mul_iff_right hnENN (ENNReal.natCast_ne_top b.particles)).mp
  let L := Real.log (interactionPartitionFunction b v (doubleTemperature T) / interactionPartitionFunction b v T)
  calc
    _ ≤ ENNReal.ofReal L := h
    _ = (b.particles : ℝ≥0∞) * ENNReal.ofReal (L / (b.particles : ℝ)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), mul_div_cancel₀ _ hnR]

/-- At sufficiently small density, each occupied bath sector has a
uniform bound on the relative entropy of one lifted half-period
increment at all normal temperatures and in the thermodynamic limit. -/
theorem eventually_normalPhase_klDiv_canonicalHalfIncrementLaw_le (v : Interaction) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T : Temperature, idealTemperature ρ ≤ T.val →
      ∀ᶠ b in thermodynamic ρ, ∀ j ≤ b.particles, ∀ i : Fin j,
        klDiv (canonicalHalfIncrementLaw ⟨j, b.side⟩ v T i) (freeHalfIncrementLaw (T.val⁻¹ / 2)) ≤
          ENNReal.ofReal (Real.log (192 * Real.exp 1 / confinementLowerConstant)) := by
  filter_upwards [eventually_normalPhase_partitionFunction_ge_thermalVolume v,
    eventually_normalPhase_log_partitionFunction_double_sub_le v] with ρ hL hR
  intro T hT
  filter_upwards [hL T hT, hR T hT] with b hb hc
  intro j hj i
  let B : Box := ⟨j, b.side⟩
  have hZ : 0 < interactionPartitionFunction B v T := by
    refine lt_of_lt_of_le ?_ (hb j hj)
    exact div_pos (pow_pos (mul_pos confinementLowerConstant_pos
      (pow_pos (thermalSide_pos B T) _)) _) (by exact_mod_cast Nat.factorial_pos j)
  have hZ' := interactionPartitionFunction_pos_of_pos B v T (doubleTemperature T) hZ
  refine (klDiv_canonicalHalfIncrementLaw_le_log_partitionRatio B v T hZ i).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hj0 : 0 < (j : ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  rw [Real.log_div hZ'.ne' hZ.ne']
  exact (div_le_iff₀ hj0).mpr (by simpa only [mul_comm] using hc j hj)

end
end BoseEinstein
