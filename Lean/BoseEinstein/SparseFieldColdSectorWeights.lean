import BoseEinstein.SparseFieldColdDyadicSpectrum

/-! Exact fugacity cancellation between the adjacent sectors of the cold smoothing bound. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 2100000 in
/-- The adjacent-sector factor from the shifted anti-normal endpoint becomes the
actual maximum-normalized weight of the bath sector. -/
theorem staticFieldSectorWeight_mul_shifted_attractiveBathRatio (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {m : ℕ} (hm : m + 1 ≤ b.particles)
    (hZA : 0 < interactionPartitionFunction (b.withParticles m) v T)
    (hZB : 0 < interactionPartitionFunction (b.withParticles (m + 1)) v T)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (μ : ℝ) :
    let i : Fin (b.particles + 1) := ⟨m, by omega⟩
    let j : Fin (b.particles + 1) := ⟨m + 1, by omega⟩
    let q := staticFieldSectorWeight b v T f 1 μ
    let ZA := canonicalStaticFieldLoopMeasure (b.withParticles m) v T f 1 univ
    let ZB := canonicalStaticFieldLoopMeasure (b.withParticles (m + 1)) v T f 1 univ
    ENNReal.ofReal (q j) * (ENNReal.ofReal (Real.exp (-μ / T.val)) * (ZB⁻¹ * ZA)) = ENNReal.ofReal (q i) := by
  intro i j q ZA ZB
  have hbnd (x : Torus b.side) : |f x| ≤ C := (abs_of_nonneg (hf₀ x)).trans_le (hfC x)
  have hJ := (staticFieldSectorWeight_pos_le_one b v T hf hbnd 1 μ j hZ hZB).1
  have hA : 0 < ZA ∧ ZA < ∞ := staticProbeAttractiveLoopMass_pos_lt_top (b.withParticles m) v T hZA hf hf₀ hfC
  have hB : 0 < ZB ∧ ZB < ∞ := staticProbeAttractiveLoopMass_pos_lt_top (b.withParticles (m + 1)) v T hZB hf hf₀ hfC
  have hB' : 0 < ZB.toReal := ENNReal.toReal_pos hB.1.ne' hB.2.ne
  have hb : (ZB⁻¹ * ZA) = ENNReal.ofReal (ZB.toReal⁻¹ * ZA.toReal) := by
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hB'.le), ENNReal.ofReal_inv_of_pos hB',
      ENNReal.ofReal_toReal hA.2.ne, ENNReal.ofReal_toReal hB.2.ne]
  have he : Real.exp (μ * (((m + 1 : ℕ) : ℝ) - b.particles) / T.val) * Real.exp (-μ / T.val) =
      Real.exp (μ * ((m : ℝ) - b.particles) / T.val) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    rw [← add_div]
    congr 1
    ring
  rw [hb, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul hJ.le]
  apply congrArg ENNReal.ofReal
  change (Real.exp (μ * (((m + 1 : ℕ) : ℝ) - b.particles) / T.val) * ZB.toReal /
    interactionPartitionFunction b v T / staticFieldMaxSectorRatio b v T f 1 μ) *
      (Real.exp (-μ / T.val) * (ZB.toReal⁻¹ * ZA.toReal)) =
      Real.exp (μ * ((m : ℝ) - b.particles) / T.val) * ZA.toReal /
        interactionPartitionFunction b v T / staticFieldMaxSectorRatio b v T f 1 μ
  rw [← he]
  field_simp [hB'.ne']

theorem exp_fugacity_rpow_timeFraction (T : Temperature) (μ t : ℝ) :
    Real.exp (-μ / T.val) ^ (t / T.val⁻¹) = Real.exp (-μ * t) := by
  rw [← Real.exp_mul]
  congr 1
  rw [div_eq_mul_inv, div_inv_eq_mul]
  field_simp [T.property.ne']

end
end BoseEinstein
