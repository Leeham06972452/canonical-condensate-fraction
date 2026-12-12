import BoseEinstein.HardSphereRealMultiplication
import BoseEinstein.VacancyPhysicalTrials
import BoseEinstein.LabelledHeat

/-!
# Multiplication by the exterior of a vacancy ball

The exterior mask acts on the hard-sphere sector. Every radial cutoff
trial is fixed by the mask for radii up to the cutoff's inner radius.
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere
open scoped ENNReal InnerProductSpace
noncomputable section

/-- Configurations whose particles all lie outside the open hole. -/
def vacancyHoleExterior (b : Box) (r : ℝ) (z : Torus b.side) : Set (Configuration b) :=
  {X | ∀ i, r ≤ torusDistance b.side (X i) z}

theorem measurableSet_vacancyHoleExterior (b : Box) (r : ℝ) (z : Torus b.side) :
    MeasurableSet (vacancyHoleExterior b r z) := by
  rw [show vacancyHoleExterior b r z = ⋂ i : Fin b.particles, {X | r ≤ torusDistance b.side (X i) z}
    from by ext X; simp only [vacancyHoleExterior, mem_ofPred_eq, mem_iInter]]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const
    ((continuous_torusDistance_right b.side z).measurable.comp (measurable_pi_apply i))

/-- The indicator used for the exterior observation. -/
def vacancyHoleIndicator (b : Box) (r : ℝ) (z : Torus b.side) : Configuration b → ℝ :=
  (vacancyHoleExterior b r z).indicator 1

theorem measurable_vacancyHoleIndicator (b : Box) (r : ℝ) (z : Torus b.side) :
    Measurable (vacancyHoleIndicator b r z) :=
  measurable_const.indicator (measurableSet_vacancyHoleExterior b r z)

theorem vacancyHoleIndicator_memLp (b : Box) (r : ℝ) (z : Torus b.side) :
    MemLp (fun X ↦ (vacancyHoleIndicator b r z X : ℂ)) ∞ volume := by
  refine memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp
    (measurable_vacancyHoleIndicator b r z)).aestronglyMeasurable 1 ?_
  exact Eventually.of_forall fun X ↦ by
    change ‖(vacancyHoleIndicator b r z X : ℂ)‖ ≤ 1
    by_cases h : X ∈ vacancyHoleExterior b r z
    · rw [vacancyHoleIndicator, indicator_of_mem h, Pi.one_apply, Complex.ofReal_one, norm_one]
    · rw [vacancyHoleIndicator, indicator_of_notMem h, Complex.ofReal_zero, norm_zero]
      exact zero_le_one

theorem vacancyHoleIndicator_relabel (b : Box) (r : ℝ) (z : Torus b.side)
    (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
    vacancyHoleIndicator b r z (relabelConfiguration b σ X) = vacancyHoleIndicator b r z X := by
  have h : relabelConfiguration b σ X ∈ vacancyHoleExterior b r z ↔ X ∈ vacancyHoleExterior b r z := by
    change (∀ i, r ≤ torusDistance b.side (relabelConfiguration b σ X i) z) ↔
      (∀ i, r ≤ torusDistance b.side (X i) z)
    simp only [relabelConfiguration_apply]
    exact (σ.surjective.forall (p := fun i ↦ r ≤ torusDistance b.side (X i) z)).symm
  by_cases hx : X ∈ vacancyHoleExterior b r z
  · simp only [vacancyHoleIndicator, indicator_of_mem (h.mpr hx), indicator_of_mem hx, Pi.one_apply]
  · simp only [vacancyHoleIndicator, indicator_of_notMem (fun h' ↦ hx (h.mp h')), indicator_of_notMem hx]

/-- Multiplication by the hole exterior on the physical sector. -/
def hardSphereHoleMask (b : Box) (a : {a : ℝ // 0 < a}) (r : ℝ) (z : Torus b.side) :
    HardSphereL2 b a.val →L[ℂ] HardSphereL2 b a.val :=
  hardSphereRealMultiplication b a (vacancyHoleIndicator b r z) (vacancyHoleIndicator_memLp b r z)
    (vacancyHoleIndicator_relabel b r z)

theorem isSelfAdjoint_hardSphereHoleMask (b : Box) (a : {a : ℝ // 0 < a}) (r : ℝ) (z : Torus b.side) :
    IsSelfAdjoint (hardSphereHoleMask b a r z) :=
  isSelfAdjoint_hardSphereRealMultiplication b a _ _ _

theorem norm_hardSphereHoleMask_le (b : Box) (a : {a : ℝ // 0 < a}) (r : ℝ) (z : Torus b.side) :
    ContinuousLinearMap.opNorm (hardSphereHoleMask b a r z) ≤ 1 := by
  apply norm_hardSphereRealMultiplication_le b a _ _ _ zero_le_one
  exact Eventually.of_forall fun X ↦ by
    by_cases h : X ∈ vacancyHoleExterior b r z
    · rw [vacancyHoleIndicator, indicator_of_mem h, Pi.one_apply, abs_one]
    · rw [vacancyHoleIndicator, indicator_of_notMem h, abs_zero]
      exact zero_le_one

/-- Multiplication by the vacancy product in the hard-sphere sector. -/
def hardSphereRadialCutoff (b : Box) (a : {a : ℝ // 0 < a}) (z : Torus b.side) :
    HardSphereL2 b a.val →L[ℂ] HardSphereL2 b a.val :=
  hardSphereRealMultiplication b a (radialVacancyProduct b a.val z) (radialVacancyProduct_memLp b a.val z)
    (radialVacancyProduct_relabel b a.val z)

theorem norm_hardSphereRadialCutoff_le (b : Box) (a : {a : ℝ // 0 < a}) (z : Torus b.side) :
    ContinuousLinearMap.opNorm (hardSphereRadialCutoff b a z) ≤ 1 := by
  apply norm_hardSphereRealMultiplication_le b a _ _ _ zero_le_one
  exact Eventually.of_forall fun X ↦ by
    have h (i : Fin b.particles) := torusVacancyCutoff_mem_Icc b.side a.val z (X i)
    unfold radialVacancyProduct vacancyProductCutoff
    rw [abs_of_nonneg (Finset.prod_nonneg (fun i _ ↦ (h i).1))]
    exact Finset.prod_le_one₀ (fun i _ ↦ (h i).1) (fun i _ ↦ (h i).2)

theorem hardSphereHoleMask_cutoff_apply (b : Box) (a : {a : ℝ // 0 < a}) {r : ℝ}
    (hr : r ≤ 9 * a.val / 4) (z : Torus b.side) (f : HardSphereL2 b a.val) :
    hardSphereHoleMask b a r z (hardSphereRadialCutoff b a z f) = hardSphereRadialCutoff b a z f := by
  apply Subtype.ext
  apply Subtype.ext
  apply Lp.ext
  have hM := boundedRealMultiplication_comp_apply_ae (vacancyHoleIndicator b r z) (radialVacancyProduct b a.val z)
    (vacancyHoleIndicator_memLp b r z) (radialVacancyProduct_memLp b a.val z) f.val.val
  have hF := boundedRealMultiplication_ae (radialVacancyProduct b a.val z) (radialVacancyProduct_memLp b a.val z) f.val.val
  filter_upwards [hM, hF] with X hX hFX
  change boundedRealMultiplication (vacancyHoleIndicator b r z) _ (boundedRealMultiplication (radialVacancyProduct b a.val z) _ f.val.val) X =
    boundedRealMultiplication (radialVacancyProduct b a.val z) _ f.val.val X
  rw [hX, hFX]
  by_cases h : X ∈ vacancyHoleExterior b r z
  · simp only [vacancyHoleIndicator, indicator_of_mem h, Pi.one_apply, one_mul]
  · change ¬ ∀ i, r ≤ torusDistance b.side (X i) z at h
    obtain ⟨i, hi⟩ := not_forall.mp h
    have hz : radialVacancyProduct b a.val z X = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
      (torusVacancyCutoff_eq_zero b.side a.property ((lt_of_not_ge hi).le.trans hr))
    rw [hz, mul_zero]

theorem hardSphereFormEmbedding_radialVacancyEigenTrial (b : Box) (a : {a : ℝ // 0 < a})
    (hL : 6 * a.val < b.side.val) (z : Torus b.side) (i : HardSphereEigenIndex b a) :
    hardSphereFormEmbedding b a (radialVacancyEigenTrial b a hL z i) =
      hardSphereRadialCutoff b a z (hardSphereEigenbasis b a i) := by
  apply Subtype.ext
  apply Subtype.ext
  change (hilbertJetEquiv b (radialVacancyEigenTrial b a hL z i).val).1 =
    (hardSphereRadialCutoff b a z (hardSphereEigenbasis b a i)).val.val
  rw [radialVacancyEigenTrial, hilbertJetEquiv_multiplyHilbertForm]
  have hU := congrArg (fun ψ : HardSphereL2 b a.val ↦ ψ.val.val) (hardSphereFormEmbedding_hardSphereEigenform b a i)
  change (hilbertJetEquiv b (hardSphereEigenform b a i).val).1 = (hardSphereEigenbasis b a i).val.val at hU
  change boundedRealMultiplication (radialVacancyProduct b a.val z) _ (hilbertJetEquiv b (hardSphereEigenform b a i).val).1 =
    boundedRealMultiplication (radialVacancyProduct b a.val z) _ (hardSphereEigenbasis b a i).val.val
  rw [hU]

theorem isSelfAdjoint_hardSphereHeat (b : Box) (a : {a : ℝ // 0 < a}) {t : ℝ} (ht : 0 < t) :
    IsSelfAdjoint (hardSphereHeat b a t ht.le) := by
  let J := hardSphereZeroExtension b a
  let K := killedTransition b.particles b.side a.val t
  have hs : IsSelfAdjoint K := isSelfAdjoint_labelledHeat b (.hardSphere a) ht
  have hE (x : HardSphereL2 b a.val) : K (J x) = J (hardSphereHeat b a t ht.le x) :=
    DFunLike.congr_fun (killedTransition_comp_hardSphereZeroExtension b a ht) x
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪J (hardSphereHeat b a t ht.le x), J y⟫_ℂ = ⟪J x, J (hardSphereHeat b a t ht.le y)⟫_ℂ
  rw [← hE, ← hE]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs) _ _

end
end BoseEinstein
