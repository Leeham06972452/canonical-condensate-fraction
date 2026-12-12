import BoseEinstein.VacancyLabelledPathStep

/-!
# The operator of a full dyadic vacancy mesh

Repeated endpoint observations compose by the Brownian splitting law.
For the physical half-period this identifies the power of the labelled
heat step with the corresponding path average.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 1000000 in
/-- The path weight on a dyadic mesh computes the power of the observed heat step. -/
theorem labelledVacancyStep_dyadic_toLp_ae (b : Box) (a : {a : ℝ // 0 < a}) (r : ℝ) (z : Torus b.side)
    {t : ℝ} (ht : 0 < t) (n : ℕ) {g : Configuration b → ℂ} (hg : Measurable g)
    (hgLp : MemLp g 2 (volume : Measure (Configuration b))) {C : ℝ} (hgC : ∀ X, ‖g X‖ ≤ C) :
    (labelledVacancyStep b a r z t ^ (2 ^ n : ℕ)) (hgLp.toLp g) =ᵐ[volume]
      weightedFreePathAverage b (((2 ^ n : ℕ) : ℝ) * t) (vacancyPathMeshWeight b a.val r z n) g := by
  induction n generalizing g C with
  | zero =>
    simpa only [pow_zero, pow_one, Nat.cast_one, one_mul] using labelledVacancyStep_toLp_ae b a r z t hg hgLp hgC
  | succ n ih =>
    let A := labelledVacancyStep b a r z t
    let B := A ^ (2 ^ n : ℕ)
    let τ := ((2 ^ n : ℕ) : ℝ) * t
    let w := vacancyPathMeshWeight b a.val r z n
    let G := weightedFreePathAverage b τ w g
    have hw := measurable_vacancyPathMeshWeight b a.val r z n
    have hG : Measurable G := measurable_weightedFreePathAverage b τ hw hg
    have hB (X : Configuration b) : ‖G X‖ ≤ C :=
      norm_weightedFreePathAverage_le b τ (abs_vacancyPathMeshWeight_le b a.val r z n) hgC X
    have hGLp : MemLp G 2 (volume : Measure (Configuration b)) :=
      MemLp.of_bound hG.aestronglyMeasurable C (Eventually.of_forall hB)
    have hInner : B (hgLp.toLp g) = hGLp.toLp G := by
      apply Lp.ext
      exact (ih hg hgLp hgC).trans hGLp.coeFn_toLp.symm
    have hOuter : B (hGLp.toLp G) =ᵐ[volume] weightedFreePathAverage b τ w G := ih hG hGLp hB
    have hτ : ((2 ^ (n + 1) : ℕ) : ℝ) * t = τ + τ := by
      simp only [τ, pow_succ (2 : ℕ), Nat.cast_mul, Nat.cast_ofNat]
      ring
    have ht' : 0 < τ := mul_pos (by positivity) ht
    have hSplit : weightedFreePathAverage b (τ + τ) (vacancyPathMeshWeight b a.val r z (n + 1)) g =
        weightedFreePathAverage b τ w G := by
      funext X
      exact vacancyPathMeshAverage_split b a.val r z n ht' hg hgC X
    rw [hτ, hSplit, pow_succ (2 : ℕ), pow_mul, pow_two]
    change B (B (hgLp.toLp g)) =ᵐ[volume] _
    rwa [hInner]

set_option maxHeartbeats 900000 in
theorem labelledVacancyStep_pow_comp_hardSphereZeroExtension (b : Box) (a : {a : ℝ // 0 < a})
    (r : ℝ) (z : Torus b.side) (T : Temperature) (n m : ℕ) (f : HardSphereL2 b a.val) :
    let S := vacancyStepTemperature T n
    (labelledVacancyStep b a r z S.val⁻¹ ^ m) (hardSphereZeroExtension b a f) =
      hardSphereZeroExtension b a ((hardSphereVacancyStep b a r z T n ^ m) f) := by
  intro S
  induction m with
  | zero => simp only [pow_zero, one_apply_eq_self]
  | succ m ih =>
    rw [pow_succ', pow_succ']
    change labelledVacancyStep b a r z S.val⁻¹
      ((labelledVacancyStep b a r z S.val⁻¹ ^ m) (hardSphereZeroExtension b a f)) =
      hardSphereZeroExtension b a (hardSphereVacancyStep b a r z T n ((hardSphereVacancyStep b a r z T n ^ m) f))
    rw [ih]
    exact labelledVacancyStep_comp_hardSphereZeroExtension b a r z T n _

theorem vacancyStepTemperature_halfTime (T : Temperature) (n : ℕ) :
    ((2 ^ n : ℕ) : ℝ) * (vacancyStepTemperature T n).val⁻¹ = T.val⁻¹ / 2 := by
  change ((2 ^ n : ℕ) : ℝ) * (((2 ^ (n + 1) : ℕ) : ℝ) * T.val)⁻¹ = _
  have hN : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [pow_succ (2 : ℕ) n, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hN, T.property.ne']

set_option maxHeartbeats 900000 in
/-- At the physical mesh spacing the observed wave in the ambient
labelled space is given by the half-period path average. -/
theorem hardSphereVacancyHalf_of_boundedRepresentative_ae (b : Box) (a : {a : ℝ // 0 < a})
    (r : ℝ) (z : Torus b.side) (T : Temperature) (n : ℕ) (f : HardSphereL2 b a.val)
    {g : Configuration b → ℂ} (hg : Measurable g) (hgLp : MemLp g 2 (volume : Measure (Configuration b)))
    {C : ℝ} (hgC : ∀ X, ‖g X‖ ≤ C) (hf : hardSphereZeroExtension b a f = hgLp.toLp g) :
    hardSphereZeroExtension b a ((hardSphereVacancyStep b a r z T n ^ (2 ^ n : ℕ)) f) =ᵐ[volume]
      weightedFreePathAverage b (T.val⁻¹ / 2) (vacancyPathMeshWeight b a.val r z n) g := by
  let S := vacancyStepTemperature T n
  rw [← labelledVacancyStep_pow_comp_hardSphereZeroExtension b a r z T n (2 ^ n) f, hf]
  have h := labelledVacancyStep_dyadic_toLp_ae b a r z (inv_pos.mpr S.property) n hg hgLp hgC
  rwa [vacancyStepTemperature_halfTime T n] at h

end
end BoseEinstein
