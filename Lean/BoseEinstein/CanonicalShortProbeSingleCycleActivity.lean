import BoseEinstein.CanonicalShortProbeActivityBound

/-! Physical unrooted one-cycle activity from weighted free root marginals. -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Normalization by one thermal period relates the branch activity
exactly to the physical occupation time of the full cycle. -/
theorem canonicalCycleProbeCount_univ_eq_temperature_mul_time (b : Box) (T : Temperature)
    (D : Set (Torus b.side)) (κ : Equiv.Perm (Fin b.particles)) (p : LoopPathSample b) :
    canonicalCycleProbeCount b T D Finset.univ (κ, p) =
      T.val * shortCycleOccupationTime b (T.val⁻¹ / 2) κ D p := by
  let t := T.val⁻¹ / 2
  have hTemp : T.val * t = 1 / 2 := by dsimp only [t]; field_simp [T.property.ne']
  have hFirst : canonicalLoopHalfPath b T false (κ, p) = firstOccupationBranch b t p := rfl
  have hSecond : canonicalLoopHalfPath b T true (κ, p) = secondOccupationBranch b t κ p := rfl
  rw [canonicalCycleProbeCount, hFirst, hSecond, ← Finset.sum_div, Finset.sum_add_distrib,
    shortCycleOccupationTime, ← mul_assoc, hTemp]
  ring

/-- This is the real unrooted one-cycle excess weight used in the canonical
activity sum. A uniform bound on the weighted free root marginals leaves
one normalized thermal period after division by the cycle length. -/
theorem lintegral_canonicalCycleProbeExcess_unrooted_le (b : Box) (T : Temperature)
    (hb : 0 < b.particles) {D : Set (Torus b.side)} (hD : MeasurableSet D)
    {field : ℝ} (hfield : 0 ≤ field) (κ : Equiv.Perm (Fin b.particles)) (M : ℝ≥0∞) :
    let t := T.val⁻¹ / 2
    let μ := freePermutationLoopMeasure b t κ
    let F (p : LoopPathSample b) := ENNReal.ofReal
      (Real.exp (field * canonicalCycleProbeCount b T D Finset.univ (κ, p)))
    (∀ i (s : Time), (∫⁻ p, D.indicator (fun _ ↦ (1 : ℝ≥0∞))
      (canonicalLoopHalfPath b T false (κ, p) s i) * F p ∂μ) ≤ M) →
    (∀ i (s : Time), (∫⁻ p, D.indicator (fun _ ↦ (1 : ℝ≥0∞))
      (canonicalLoopHalfPath b T true (κ, p) s i) * F p ∂μ) ≤ M) →
    (b.particles : ℝ≥0∞)⁻¹ * (∫⁻ p, ENNReal.ofReal
      (Real.exp (field * canonicalCycleProbeCount b T D Finset.univ (κ, p)) - 1) ∂μ) ≤
      ENNReal.ofReal field * M := by
  intro t μ F h₁ h₂
  have hTemp : field * T.val * (2 * t) = field := by dsimp only [t]; field_simp [T.property.ne']
  have hF (p : LoopPathSample b) : field * canonicalCycleProbeCount b T D Finset.univ (κ, p) =
      (field * T.val) * shortCycleOccupationTime b t κ D p := by
    rw [canonicalCycleProbeCount_univ_eq_temperature_mul_time, mul_assoc]
  unfold F at h₁ h₂
  simp_rw [hF] at h₁ h₂ ⊢
  have h := lintegral_shortCycleOccupationExcess_unrooted_le b
    (show 0 ≤ t from div_nonneg (inv_nonneg.mpr T.property.le) (by norm_num))
    (mul_nonneg hfield T.property.le) κ hb hD M h₁ h₂
  rwa [hTemp] at h

end
end BoseEinstein
