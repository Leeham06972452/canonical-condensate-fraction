import BoseEinstein.VacancyDyadicPathWeight
import BoseEinstein.VacancyDyadicTrace

/-!
# The labelled operator for a vacancy-observed path

The single step applies the exterior indicator at both endpoints of
the killed hard-sphere heat operator. The same step intertwines with
zero extension from the physical sector.
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal
noncomputable section

private theorem vacancyPathMeshEvent_zero (b : Box) (r : ℝ) (z : Torus b.side)
    (ω : ConfigurationPath b.particles b.side) :
    ω ∈ vacancyPathMeshEvent b r z 0 ↔ ω 0 ∈ vacancyHoleExterior b r z ∧ ω 1 ∈ vacancyHoleExterior b r z := by
  have h₀ : vacancyDyadicTime 0 (0 : Fin 2) = 0 := Subtype.ext (by norm_num [vacancyDyadicTime])
  have h₁ : vacancyDyadicTime 0 (1 : Fin 2) = 1 := Subtype.ext (by norm_num [vacancyDyadicTime])
  simp only [vacancyPathMeshEvent, mem_iInter, mem_preimage]
  change (∀ k : Fin 2, ω (vacancyDyadicTime 0 k) ∈ vacancyHoleExterior b r z) ↔ _
  rw [Fin.forall_fin_two, h₀, h₁]

private def vacancyMaskedEndpoint (b : Box) (r : ℝ) (z : Torus b.side) (g : Configuration b → ℂ)
    (X : Configuration b) : ℂ := (vacancyHoleIndicator b r z X : ℂ) * g X

private theorem weightedFreePathAverage_vacancy_zero (b : Box) (a r t : ℝ) (z : Torus b.side)
    (g : Configuration b → ℂ) (X : Configuration b) :
    weightedFreePathAverage b t (vacancyPathMeshWeight b a r z 0) g X =
      (vacancyHoleIndicator b r z X : ℂ) * killedAverage b.particles b.side a t (vacancyMaskedEndpoint b r z g) X := by
  classical
  unfold weightedFreePathAverage killedAverage
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [freeTrajectory_initial_ae b.particles b.side t] with w hw
  let ω := freeTrajectory b.particles b.side t w X
  have h := vacancyPathMeshEvent_zero b r z ω
  rw [show ω 0 = X from hw X] at h
  change (vacancyPathMeshWeight b a r z 0 ω : ℂ) * g (ω 1) =
    (vacancyHoleIndicator b r z X : ℂ) * killedObservable b.particles b.side a (vacancyMaskedEndpoint b r z g) ω
  by_cases ha : ω ∈ staysAllowed b.particles b.side a <;>
    by_cases hX : X ∈ vacancyHoleExterior b r z <;>
    by_cases hY : ω 1 ∈ vacancyHoleExterior b r z <;>
    simp [vacancyPathMeshWeight, vacancyHoleIndicator, killedObservable, vacancyMaskedEndpoint, ha, h, hX, hY]

/-- A single observed heat step on the full labelled space. -/
def labelledVacancyStep (b : Box) (a : {a : ℝ // 0 < a}) (r : ℝ) (z : Torus b.side) (t : ℝ) :
    ConfigurationL2 b →L[ℂ] ConfigurationL2 b :=
  let M := boundedRealMultiplication (vacancyHoleIndicator b r z) (vacancyHoleIndicator_memLp b r z)
  M * killedTransition b.particles b.side a.val t * M

set_option maxHeartbeats 900000 in
/-- The observed step has the corresponding bounded path average as a
representative for every bounded measurable endpoint observable. -/
theorem labelledVacancyStep_toLp_ae (b : Box) (a : {a : ℝ // 0 < a}) (r : ℝ) (z : Torus b.side)
    (t : ℝ) {g : Configuration b → ℂ} (hg : Measurable g)
    (hgLp : MemLp g 2 (volume : Measure (Configuration b))) {C : ℝ} (hgC : ∀ X, ‖g X‖ ≤ C) :
    labelledVacancyStep b a r z t (hgLp.toLp g) =ᵐ[volume]
      weightedFreePathAverage b t (vacancyPathMeshWeight b a.val r z 0) g := by
  let M := boundedRealMultiplication (vacancyHoleIndicator b r z) (vacancyHoleIndicator_memLp b r z)
  let G := vacancyMaskedEndpoint b r z g
  let c := vacancyHoleIndicator b r z
  have hG : Measurable G := (Complex.continuous_ofReal.measurable.comp (measurable_vacancyHoleIndicator b r z)).mul hg
  have hB (X : Configuration b) : ‖G X‖ ≤ C := by
    by_cases hx : X ∈ vacancyHoleExterior b r z
    · simpa only [G, vacancyMaskedEndpoint, vacancyHoleIndicator, indicator_of_mem hx, Pi.one_apply,
        Complex.ofReal_one, one_mul] using hgC X
    · simp only [G, vacancyMaskedEndpoint, vacancyHoleIndicator, indicator_of_notMem hx, Complex.ofReal_zero,
        zero_mul, norm_zero]
      exact (norm_nonneg _).trans (hgC X)
  have hGLp : MemLp G 2 (volume : Measure (Configuration b)) :=
    MemLp.of_bound hG.aestronglyMeasurable C (Eventually.of_forall hB)
  have hMG : M (hgLp.toLp g) = hGLp.toLp G := by
    apply Lp.ext
    filter_upwards [boundedRealMultiplication_ae c (vacancyHoleIndicator_memLp b r z) (hgLp.toLp g),
      hgLp.coeFn_toLp, hGLp.coeFn_toLp] with X hX hgX hGX
    change M (hgLp.toLp g) X = hGLp.toLp G X
    rw [hX, hgX, hGX]
    rfl
  let F := killedAverage b.particles b.side a.val t G
  have hFLp := killedAverage_memLp b.particles b.side a.val t hG ((norm_nonneg _).trans (hB 0)) hB
  have hH : killedTransition b.particles b.side a.val t (hGLp.toLp G) = hFLp.toLp F :=
    killedTransition_bounded b.particles b.side a.val t hG hGLp ((norm_nonneg _).trans (hB 0)) hB
  change M (killedTransition b.particles b.side a.val t (M (hgLp.toLp g))) =ᵐ[volume] _
  rw [hMG, hH]
  filter_upwards [boundedRealMultiplication_ae c (vacancyHoleIndicator_memLp b r z) (hFLp.toLp F), hFLp.coeFn_toLp]
    with X hX hFX
  change M (hFLp.toLp F) X = _
  rw [hX, hFX, weightedFreePathAverage_vacancy_zero]

set_option maxHeartbeats 800000 in
/-- Removing the bosonic and hard-sphere subtypes intertwines one
physical vacancy step with its labelled counterpart. -/
theorem labelledVacancyStep_comp_hardSphereZeroExtension (b : Box) (a : {a : ℝ // 0 < a}) (r : ℝ) (z : Torus b.side)
    (T : Temperature) (n : ℕ) (f : HardSphereL2 b a.val) :
    let S := vacancyStepTemperature T n
    labelledVacancyStep b a r z S.val⁻¹ (hardSphereZeroExtension b a f) =
      hardSphereZeroExtension b a (hardSphereVacancyStep b a r z T n f) := by
  intro S
  let J := hardSphereZeroExtension b a
  let P := hardSphereHoleMask b a r z
  let M := boundedRealMultiplication (vacancyHoleIndicator b r z) (vacancyHoleIndicator_memLp b r z)
  let H := hardSphereHeat b a S.val⁻¹ (inv_nonneg.mpr S.property.le)
  let K := killedTransition b.particles b.side a.val S.val⁻¹
  have hP (x : HardSphereL2 b a.val) : M (J x) = J (P x) := rfl
  have hK (x : HardSphereL2 b a.val) : K (J x) = J (H x) :=
    DFunLike.congr_fun (killedTransition_comp_hardSphereZeroExtension b a (inv_pos.mpr S.property)) x
  change M (K (M (J f))) = J (P (H (P f)))
  rw [hP, hK, hP]

end
end BoseEinstein
