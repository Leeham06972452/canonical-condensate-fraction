import BoseEinstein.ColdCutPositiveAbsorption
import BoseEinstein.ColdCutPreparationNormalization

/-! # Shared absorption for the two physical cut tilts -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal
open private coldCutFieldSum_mem_Icc from BoseEinstein.ColdCutProbeEnergy

noncomputable section

/-- The zero-field chemical-potential weight of a bath sector. -/
def coldCutSectorFugacityRatio (b : Box) (v : Interaction) (T : Temperature) (μ : ℝ) (j : ℕ) : ℝ :=
  Real.exp (μ * ((j : ℝ) - b.particles) / T.val) *
    interactionPartitionFunction (b.withParticles j) v T / interactionPartitionFunction b v T

private theorem coldCutSectorFugacityRatio_log (b : Box) (v : Interaction) (T : Temperature)
    (μ : ℝ) (j : ℕ) (hZ : 0 < interactionPartitionFunction b v T)
    (hZj : 0 < interactionPartitionFunction (b.withParticles j) v T) :
    -T.val * Real.log (coldCutSectorFugacityRatio b v T μ j) =
      canonicalFreeEnergy (b.withParticles j) v T - canonicalFreeEnergy b v T + μ * ((b.particles : ℝ) - j) := by
  rw [coldCutSectorFugacityRatio, Real.log_div (mul_pos (Real.exp_pos _) hZj).ne' hZ.ne',
    Real.log_mul (Real.exp_ne_zero _) hZj.ne', Real.log_exp]
  unfold canonicalFreeEnergy
  field_simp [T.property.ne']
  ring

set_option maxHeartbeats 2600000 in
/-- The physical cut entropy and static occupation estimates imply the
chemical-potential-weighted exponential bound. -/
theorem canonicalCut_shiftedExp_le_of_physicalTilt
    (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T)
    (hZj : ∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) v T)
    (μ : ℝ) (hSupport : ∀ j ≤ b.particles,
      canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j) ≤
        canonicalFreeEnergy (b.withParticles j) v T)
    {η : Torus b.side → ℝ} (hm : Measurable η) (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    {K ε r mass t : ℝ} (hε : 0 < ε) (hr : 0 < r) (ht : 0 ≤ t)
    (hSmall : r ^ 2 / ε * (T.val * t + t ^ 2 * K) ≤ 1 / 2)
    (F : ∀ j : ℕ, j ≤ b.particles → ℝ)
    (hThin : ∀ j (hj : j ≤ b.particles),
      staticFieldTiltedMean (canonicalCutLaw (b.withParticles j) v T)
        (cutFieldSum (b.withParticles j) (fun x ↦ η x ^ 2)) t ≤
          mass + (r ^ 2 / ε) * (F j hj - canonicalFreeEnergy b v T + μ * ((b.particles : ℝ) - j)))
    (hTilt : ∀ j (hj : j ≤ b.particles),
      let S := cutFieldSum (b.withParticles j) (fun x ↦ η x ^ 2)
      let ν := canonicalCutLaw (b.withParticles j) v T
      F j hj - canonicalFreeEnergy (b.withParticles j) v T ≤
        -(T.val * Real.log (staticFieldPartitionRatio ν S t)) +
          (T.val * t + t ^ 2 * K) * staticFieldTiltedMean ν S t)
    {j : ℕ} (hj : j ≤ b.particles) :
    ENNReal.ofReal (coldCutSectorFugacityRatio b v T μ j) *
      (∫⁻ X, ENNReal.ofReal (Real.exp (t * cutFieldSum (b.withParticles j) (fun x ↦ η x ^ 2) X))
        ∂canonicalCutLaw (b.withParticles j) v T) ≤ ENNReal.ofReal (Real.exp (2 * t * mass)) := by
  let N := Fin.last b.particles
  let B (l : Fin (b.particles + 1)) := b.withParticles l.val
  let q (l : Fin (b.particles + 1)) := coldCutSectorFugacityRatio b v T μ l.val
  let S (l : Fin (b.particles + 1)) := cutFieldSum (B l) (fun x ↦ η x ^ 2)
  let E (l : Fin (b.particles + 1)) :=
    F l.val (Nat.le_of_lt_succ l.isLt) - canonicalFreeEnergy b v T + μ * ((b.particles : ℝ) - l.val)
  have hB (l : Fin (b.particles + 1)) : 0 < interactionPartitionFunction (B l) v T :=
    hZj l.val (Nat.le_of_lt_succ l.isLt)
  have hq (l : Fin (b.particles + 1)) : 0 < q l :=
    div_pos (mul_pos (Real.exp_pos _) (hB l)) hZ
  have hqLog (l : Fin (b.particles + 1)) :
      -T.val * Real.log (q l) = canonicalFreeEnergy (B l) v T -
        canonicalFreeEnergy b v T + μ * ((b.particles : ℝ) - l.val) :=
    coldCutSectorFugacityRatio_log b v T μ l.val hZ (hB l)
  have hq₁ (l : Fin (b.particles + 1)) : q l ≤ 1 := by
    have h := hSupport l.val (Nat.le_of_lt_succ l.isLt)
    have hLog : Real.log (q l) ≤ 0 := by
      apply nonpos_of_mul_nonpos_left _ T.property
      linarith only [hqLog l, h]
    exact (Real.log_nonpos_iff (hq l).le).mp hLog
  have hTop : B N = b := by cases b; rfl
  have hqN : q N = 1 := by
    change Real.exp (μ * ((b.particles : ℝ) - b.particles) / T.val) *
      interactionPartitionFunction (B N) v T / interactionPartitionFunction b v T = 1
    rw [hTop, sub_self, mul_zero, zero_div, Real.exp_zero, one_mul, div_self hZ.ne']
  have hCap (x : Torus b.side) : η x ^ 2 ≤ 1 := pow_le_one₀ (hrange x).1 (hrange x).2
  have hThin' (l : Fin (b.particles + 1)) :
      staticFieldTiltedMean (canonicalCutLaw (B l) v T) (S l) t ≤ ε⁻¹ * (ε * mass + r ^ 2 * E l) := by
    refine (hThin l.val (Nat.le_of_lt_succ l.isLt)).trans_eq ?_
    change mass + (r ^ 2 / ε) * E l = _
    field_simp [hε.ne']
  have hKterm : (K * r ^ 2) * t ^ 2 / r ^ 2 = t ^ 2 * K := by field_simp [hr.ne']
  have hTilt' (l : Fin (b.particles + 1)) :
      E l ≤ -T.val * Real.log (q l * staticFieldPartitionRatio (canonicalCutLaw (B l) v T) (S l) t) +
        (T.val * t + (K * r ^ 2) * t ^ 2 / r ^ 2) *
          staticFieldTiltedMean (canonicalCutLaw (B l) v T) (S l) t := by
    let ν := canonicalCutLaw (B l) v T
    let Z' := staticFieldPartitionRatio ν (S l) t
    let _ : IsProbabilityMeasure (canonicalLoopMeasure (B l) v T) :=
      isProbabilityMeasure_canonicalLoopMeasure (B l) v T (hB l)
    let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
      (measurable_canonicalCutConfiguration (B l)).aemeasurable).2 inferInstance
    have hAbs (X : Configuration (B l)) : |S l X| ≤ ((B l).particles : ℝ) := by
      have h := coldCutFieldSum_mem_Icc (B l) hrange X
      rw [abs_of_nonneg h.1]
      exact h.2
    have hZ' : 0 < Z' := staticFieldPartitionRatio_pos ν (measurable_cutFieldSum _ (hm.pow_const 2)) hAbs t
    have h := hTilt l.val (Nat.le_of_lt_succ l.isLt)
    change E l ≤ -T.val * Real.log (q l * Z') + _
    rw [Real.log_mul (hq l).ne' hZ'.ne', hKterm]
    change F l.val (Nat.le_of_lt_succ l.isLt) - canonicalFreeEnergy (B l) v T ≤
      -(T.val * Real.log Z') + (T.val * t + t ^ 2 * K) * staticFieldTiltedMean ν (S l) t at h
    dsimp only [E]
    linarith only [h, hqLog l]
  have hCoeff : ε⁻¹ * r ^ 2 * (T.val * t + (K * r ^ 2) * t ^ 2 / r ^ 2) ≤ 1 / 2 := by
    rw [hKterm, mul_comm ε⁻¹, ← div_eq_mul_inv]
    exact hSmall
  have hAbsorb := canonicalCut_shiftedExp_le_of_positiveTilt N B v T hB (fun _ x ↦ η x ^ 2)
    (fun _ ↦ hm.pow_const 2) (fun _ _ ↦ sq_nonneg _) (fun _ ↦ 1) (fun _ ↦ hCap)
    q hq hq₁ hqN ht (inv_nonneg.mpr hε.le) hCoeff E hThin' hTilt' ⟨j, Nat.lt_succ_of_le hj⟩
  have hExponent : t * (2 * ε⁻¹ * (ε * mass)) = 2 * t * mass := by field_simp [hε.ne']
  rw [hExponent] at hAbsorb
  exact hAbsorb

end
end BoseEinstein
