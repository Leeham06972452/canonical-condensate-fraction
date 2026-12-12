import BoseEinstein.LocalEquilibriumCountableProjectiveLimit
import BoseEinstein.LocalEquilibriumThermalGaussianFamily

/-!
# The physical thermal Gaussian process on countable observation sets

Finite Gaussian laws commute with coordinate readout, including lists that
use the same coordinate several times. Projective extension therefore gives
one process on any countable family of positions and identifies all its
finite marginals and two-point increment bounds.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace MeasureTheory NNReal
open private measurable_gaussian_realPair from BoseEinstein.LocalEquilibriumThermalGaussianFamily

noncomputable section

private def euclideanCoordinateMap {I J : Type*} [Fintype I] [Fintype J]
    (f : J → I) : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ J :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j ↦ EuclideanSpace.proj (f j))

private theorem euclideanCoordinateMap_apply {I J : Type*} [Fintype I] [Fintype J]
    (f : J → I) (z : EuclideanSpace ℝ I) (j : J) : euclideanCoordinateMap f z j = z (f j) := rfl

private theorem thermalRealGaussian_map_coordinates {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {β : ℝ} (hβ : 0 < β) (x : I → Position) (f : J → I) :
    (thermalRealGaussian hβ x).map (euclideanCoordinateMap f) = thermalRealGaussian hβ (x ∘ f) := by
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_thermalRealGaussian]
    rw [ContinuousLinearMap.integral_id_map, integral_id_thermalRealGaussian, map_zero]
    exact IsGaussian.integrable_id
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun J ℝ).toBasis fun i j ↦ ?_
  have hEval (k : J) : (fun z : EuclideanSpace ℝ J ↦ ⟪(EuclideanSpace.basisFun J ℝ).toBasis k, z⟫_ℝ) =
      fun z ↦ z k := by ext; simp [PiLp.inner_apply]
  rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
    covarianceBilin_apply_eq_cov, covarianceBilin_apply_eq_cov, hEval, hEval, covariance_map]
  · simpa only [Function.comp_def, euclideanCoordinateMap_apply] using
      (covariance_eval_thermalRealGaussian hβ x (f i) (f j)).trans
        (covariance_eval_thermalRealGaussian hβ (x ∘ f) i j).symm
  all_goals
    first
    | exact IsGaussian.memLp_two_id
    | exact (euclideanCoordinateMap f).continuous.measurable.aemeasurable
    | exact (EuclideanSpace.proj i : EuclideanSpace ℝ J →L[ℝ] ℝ).continuous.measurable.aestronglyMeasurable
    | exact (EuclideanSpace.proj j : EuclideanSpace ℝ J →L[ℝ] ℝ).continuous.measurable.aestronglyMeasurable

/-- Evaluating a finite Gaussian law along any finite list of coordinates
gives the thermal law at the corresponding list of positions. -/
theorem thermalComplexGaussian_map_coordinates {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {β : ℝ} (hβ : 0 < β) (x : I → Position) (f : J → I) :
    (thermalComplexGaussian hβ x).map (fun z j ↦ z (f j)) = thermalComplexGaussian hβ (x ∘ f) := by
  let R := euclideanCoordinateMap f
  let F (p : EuclideanSpace ℝ I × EuclideanSpace ℝ I) (i : I) := Complex.mk (p.1 i) (p.2 i)
  let G (p : EuclideanSpace ℝ J × EuclideanSpace ℝ J) (j : J) := Complex.mk (p.1 j) (p.2 j)
  let μ := thermalRealGaussian hβ x
  let ν := thermalRealGaussian hβ (x ∘ f)
  have hMap : μ.map R = ν := thermalRealGaussian_map_coordinates hβ x f
  have hComm : (fun (z : I → ℂ) j ↦ z (f j)) ∘ F = G ∘ Prod.map R R := rfl
  have hRead : Measurable (fun (z : I → ℂ) j ↦ z (f j)) :=
    .of_eval fun j ↦ measurable_pi_apply (f j)
  have hR : Measurable R := R.continuous.measurable
  change ((μ.prod μ).map F).map (fun z j ↦ z (f j)) = (ν.prod ν).map G
  rw [Measure.map_map hRead measurable_gaussian_realPair, hComm,
    ← Measure.map_map measurable_gaussian_realPair (hR.prodMap hR),
    ← Measure.map_prod_map μ μ hR hR, hMap]

private theorem existsUnique_countableThermalGaussianLaw {ι : Type*} [Countable ι] [DecidableEq ι]
    {β : ℝ} (hβ : 0 < β) (x : ι → Position) :
    ∃! μ : ProbabilityMeasure (ι → ℂ), IsProjectiveLimit (α := fun _ ↦ ℂ) (μ : Measure (ι → ℂ))
      (fun I ↦ thermalComplexGaussian hβ (fun i : I ↦ x i.val)) := by
  apply existsUnique_countable_isProjectiveLimit 0
  intro I J hJI
  exact (thermalComplexGaussian_map_coordinates hβ (fun i : I ↦ x i.val)
    (fun j : J ↦ (⟨j.val, hJI j.property⟩ : I))).symm

/-- The law of the thermal Gaussian field sampled at a countable family of
physical positions. -/
def countableThermalGaussianLaw {ι : Type*} [Countable ι] [DecidableEq ι]
    {β : ℝ} (hβ : 0 < β) (x : ι → Position) : ProbabilityMeasure (ι → ℂ) :=
  (existsUnique_countableThermalGaussianLaw hβ x).exists.choose

theorem countableThermalGaussianLaw_map_finset {ι : Type*} [Countable ι] [DecidableEq ι]
    {β : ℝ} (hβ : 0 < β) (x : ι → Position) (I : Finset ι) :
    (countableThermalGaussianLaw hβ x : Measure (ι → ℂ)).map I.restrict =
      thermalComplexGaussian hβ (fun i : I ↦ x i.val) :=
  (existsUnique_countableThermalGaussianLaw hβ x).exists.choose_spec I

/-- Every finite list of sampled positions has its specified physical joint law. -/
theorem countableThermalGaussianLaw_map_coordinates {ι J : Type*} [Countable ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] {β : ℝ} (hβ : 0 < β) (x : ι → Position) (f : J → ι) :
    (countableThermalGaussianLaw hβ x : Measure (ι → ℂ)).map (fun z j ↦ z (f j)) =
      thermalComplexGaussian hβ (x ∘ f) := by
  let I := Finset.univ.image f
  let select (j : J) : I := ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩
  have hRead : Measurable (fun (z : I → ℂ) j ↦ z (select j)) :=
    .of_eval fun j ↦ measurable_pi_apply (select j)
  have hComp : (fun (z : I → ℂ) j ↦ z (select j)) ∘ I.restrict =
      (fun (z : ι → ℂ) j ↦ z (f j)) := rfl
  rw [← hComp, ← Measure.map_map hRead (Finset.measurable_restrict _),
    countableThermalGaussianLaw_map_finset, thermalComplexGaussian_map_coordinates]
  rfl

/-- Fourth moments of actual sampled increments obey the physical spectral bound. -/
theorem lintegral_edist_countableThermalGaussianLaw_le {ι : Type*} [Countable ι] [DecidableEq ι]
    {β : ℝ} (hβ : 0 < β) (x : ι → Position) (i j : ι) :
    (∫⁻ z, edist (z i) (z j) ^ (4 : ℝ) ∂(countableThermalGaussianLaw hβ x : Measure (ι → ℂ))) ≤
      (thermalGaussianContinuityConstant β : ℝ≥0∞) * edist (x i) (x j) ^ (4 : ℝ) := by
  let f (k : Bool) := if k then i else j
  let g (z : Bool → ℂ) := edist (z true) (z false) ^ (4 : ℝ)
  have hF : Measurable (fun (z : ι → ℂ) k ↦ z (f k)) := .of_eval fun k ↦ measurable_pi_apply (f k)
  have hG : Measurable g := by unfold g; fun_prop
  have hBound := lintegral_edist_thermalComplexGaussian_le hβ (x ∘ f) true false
  rw [← countableThermalGaussianLaw_map_coordinates hβ x f, lintegral_map hG hF] at hBound
  exact hBound

/-- On any countable subtype of physical positions, the sampled Gaussian
field satisfies the Kolmogorov process criterion with exponents four. -/
theorem isKolmogorovProcess_countableThermalGaussianLaw (S : Set Position) [Countable S]
    {β : ℝ} (hβ : 0 < β) :
    IsKolmogorovProcess (fun (i : S) (z : S → ℂ) ↦ z i)
      (countableThermalGaussianLaw hβ (Subtype.val : S → Position) : Measure (S → ℂ))
      4 4 (thermalGaussianContinuityConstant β) :=
  IsKolmogorovProcess.mk_of_secondCountableTopology (fun i ↦ measurable_pi_apply i)
    (lintegral_edist_countableThermalGaussianLaw_le hβ Subtype.val) (by norm_num) (by norm_num)

end
end BoseEinstein
