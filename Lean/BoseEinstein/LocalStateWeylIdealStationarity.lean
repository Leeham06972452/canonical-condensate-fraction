import BoseEinstein.LocalStateWeylIdealGaussian
import BoseEinstein.LocalStateWeylStationaryTest

/-!
# Stationarity and factorization of the ideal upper-mode replacement
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section

variable {J : Type*} [Fintype J]

local instance : InnerProductSpace ℝ (EuclideanSpace ℂ J) := InnerProductSpace.rclikeToReal ℂ _

private def modePhaseIsometry (a : J → ℂ) (ha : ∀ j, ‖a j‖ = 1) :
    EuclideanSpace ℂ J ≃ₗᵢ[ℝ] EuclideanSpace ℂ J where
  toLinearEquiv := {
    toFun x := WithLp.toLp 2 (fun j ↦ a j * x j)
    invFun x := WithLp.toLp 2 (fun j ↦ conj (a j) * x j)
    left_inv x := by
      ext j
      change conj (a j) * (a j * x j) = x j
      rw [← mul_assoc, mul_comm (conj (a j)) (a j), Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ha j, one_pow, Complex.ofReal_one, one_mul]
    right_inv x := by
      ext j
      change a j * (conj (a j) * x j) = x j
      rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha j, one_pow,
        Complex.ofReal_one, one_mul]
    map_add' x y := by ext j; exact mul_add (a j) (x j) (y j)
    map_smul' r x := by
      ext j
      change a j * (r • x j) = r • (a j * x j)
      rw [Complex.real_smul, Complex.real_smul, mul_left_comm] }
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl (fun j _ ↦ by
      change ‖a j * x j‖ ^ 2 = ‖x j‖ ^ 2
      rw [norm_mul, ha j, one_mul])

private theorem norm_mFourier_point (k : Mode) (x : UnitAddTorus (Fin 3)) :
    ‖UnitAddTorus.mFourier k x‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
    Circle.norm_coe, Finset.prod_const_one]

/-- Independent ideal upper outcomes are stationary under the exact torus
momentum characters used by the spatially averaged probe. -/
theorem upperIdealHusimi_outcome_stationary (L : SideLength) {β m r R : ℝ}
    (hβ : 0 < β) (hm : 0 ≤ m) (hr : 0 ≤ r) (x : UnitAddTorus (Fin 3)) :
    (((upperIdealHusimi L β m r R hβ.le hm).map
      (MeasurableEquiv.toLp 2 (thermalAnnulusModes L r R → ℂ))).map
      (weylOutcomeTranslate (fun k : thermalAnnulusModes L r R ↦ k.val) x)) =
      (upperIdealHusimi L β m r R hβ.le hm).map
        (MeasurableEquiv.toLp 2 (thermalAnnulusModes L r R → ℂ)) := by
  let K := (thermalAnnulusModes L r R : Type)
  let D := upperIdealHusimiDilation L β m r R hβ.le hm
  let U := modePhaseIsometry (fun k : K ↦ UnitAddTorus.mFourier k.val x)
    (fun k ↦ norm_mFourier_point k.val x)
  rw [upperIdealHusimi_eq_map_stdGaussian L hβ hm hr]
  change ((stdGaussian (EuclideanSpace ℂ K)).map D).map U =
    (stdGaussian (EuclideanSpace ℂ K)).map D
  have hComm : (U : EuclideanSpace ℂ K → EuclideanSpace ℂ K) ∘ D = D ∘ U := by
    funext z
    ext k
    change UnitAddTorus.mFourier k.val x * (D z) k = (D (U z)) k
    dsimp only [D, upperIdealHusimiDilation]
    rw [modeGaussianDilation_apply, modeGaussianDilation_apply, Complex.real_smul, Complex.real_smul]
    change UnitAddTorus.mFourier k.val x * (_ * z k) = _ * (UnitAddTorus.mFourier k.val x * z k)
    rw [mul_left_comm]
  rw [Measure.map_map U.continuous.measurable D.continuous.measurable, hComm,
    ← Measure.map_map D.continuous.measurable U.continuous.measurable, stdGaussian_map U]

private theorem weylSpatialTest_origin_factor {I : Type*} [Fintype I]
    (lo : I → Mode) (hi : J → Mode) (a : I → ℂ) (b : J → ℂ)
    (z : EuclideanSpace ℂ I × EuclideanSpace ℂ J) :
    weylSpatialTest lo hi a b z 0 =
      Complex.exp (∑ i, 2 * ((conj (z.1 i) * a i).im : ℂ) * Complex.I) *
      Complex.exp (∑ j, 2 * ((conj (z.2 j) * b j).im : ℂ) * Complex.I) := by
  have hφ (k : Mode) : UnitAddTorus.mFourier k 0 = 1 := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.zero_apply, fourier_eval_zero,
      Finset.prod_const_one]
  unfold weylSpatialTest
  rw [← Complex.exp_add]
  congr 1
  simp only [hφ, mul_one, Complex.add_im, Complex.im_sum, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_sum]
  simp only [mul_add, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

/-- Averaging over the independent ideal upper outcomes reproduces the
physical Gaussian factor while keeping the actual low-outcome marginal. -/
theorem integral_physicalWeylSpatialAverage_ideal_factor {I : Type*} [Fintype I]
    (L : SideLength) {β m r R : ℝ} (hβ : 0 < β) (hm : 0 ≤ m) (hr : 0 ≤ r)
    (lo : I → Mode) (f : Position → ℂ) (μ : Measure (EuclideanSpace ℂ I)) [IsProbabilityMeasure μ]
    (hStationary : ∀ x : UnitAddTorus (Fin 3), μ.map (weylOutcomeTranslate lo x) = μ) :
    (∫ z, physicalWeylSpatialAverage L r R lo f z ∂(μ.prod
      ((upperIdealHusimi L β m r R hβ.le hm).map
        (MeasurableEquiv.toLp 2 (thermalAnnulusModes L r R → ℂ))))) =
      (∫ z, Complex.exp (∑ i, 2 * ((conj (z i) * weylProbeCoefficient L f (lo i)).im : ℂ) * Complex.I) ∂μ) *
        (Real.exp (-weylAnnulusProbeNormSq L r R f -
          thermalWeylCovariance L β m r R (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)) : ℂ) := by
  let K := (thermalAnnulusModes L r R : Type)
  let hi (k : K) := k.val
  let e := MeasurableEquiv.toLp 2 (K → ℂ)
  let τ := (upperIdealHusimi L β m r R hβ.le hm).map e
  let a (i : I) := weylProbeCoefficient L f (lo i)
  let b (k : K) := weylProbeCoefficient L f k
  have hτ : IsProbabilityMeasure τ := by
    change IsProbabilityMeasure ((upperIdealHusimi L β m r R hβ.le hm).map e)
    rw [upperIdealHusimi_eq_map_stdGaussian L hβ hm hr]
    exact ⟨by rw [Measure.map_apply (upperIdealHusimiDilation L β m r R hβ.le hm).continuous.measurable
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hInv (x : UnitAddTorus (Fin 3)) :
      (μ.prod τ).map (fun z ↦ (weylOutcomeTranslate lo x z.1, weylOutcomeTranslate hi x z.2)) = μ.prod τ := by
    change (μ.prod τ).map (Prod.map (weylOutcomeTranslate lo x) (weylOutcomeTranslate hi x)) = μ.prod τ
    rw [← Measure.map_prod_map μ τ (measurable_weylOutcomeTranslate lo x) (measurable_weylOutcomeTranslate hi x),
      hStationary x]
    exact congrArg (μ.prod) (upperIdealHusimi_outcome_stationary L hβ hm hr x)
  change (∫ z, weylSpatialAverage lo hi a b z ∂(μ.prod τ)) = _
  rw [integral_weylSpatialAverage_eq_origin lo hi a b (μ.prod τ) hInv]
  simp_rw [weylSpatialTest_origin_factor]
  rw [integral_prod_mul (μ := μ) (ν := τ)
    (fun z : EuclideanSpace ℂ I ↦ Complex.exp (∑ i, 2 * ((conj (z i) * a i).im : ℂ) * Complex.I))
    (fun z : EuclideanSpace ℂ K ↦ Complex.exp (∑ k, 2 * ((conj (z k) * b k).im : ℂ) * Complex.I))]
  congr 1
  change (∫ z, Complex.exp (∑ k : K, 2 * ((conj (z k) * b k).im : ℂ) * Complex.I)
    ∂(upperIdealHusimi L β m r R hβ.le hm).map e) = _
  rw [integral_map_equiv e]
  exact integral_upperIdealHusimi_physical L hβ hm hr f

private theorem weylOutcome_stationary_fst_compProd {I : Type*} [Fintype I]
    (lo : I → Mode) (hi : J → Mode) (μ : Measure (EuclideanSpace ℂ I)) [IsProbabilityMeasure μ]
    (κ : Kernel (EuclideanSpace ℂ I) (EuclideanSpace ℂ J)) [IsMarkovKernel κ]
    (hJoint : ∀ x : UnitAddTorus (Fin 3), (μ ⊗ₘ κ).map
      (fun z ↦ (weylOutcomeTranslate lo x z.1, weylOutcomeTranslate hi x z.2)) = μ ⊗ₘ κ)
    (x : UnitAddTorus (Fin 3)) : μ.map (weylOutcomeTranslate lo x) = μ := by
  let T := Prod.map (weylOutcomeTranslate lo x) (weylOutcomeTranslate hi x)
  have hT : Measurable T := (measurable_weylOutcomeTranslate lo x).prodMap
    (measurable_weylOutcomeTranslate hi x)
  have hf : (μ ⊗ₘ κ).map Prod.fst = μ := Measure.fst_compProd μ κ
  calc
    _ = ((μ ⊗ₘ κ).map Prod.fst).map (weylOutcomeTranslate lo x) := by rw [hf]
    _ = ((μ ⊗ₘ κ).map T).map Prod.fst := by
      rw [Measure.map_map (measurable_weylOutcomeTranslate lo x) measurable_fst,
        Measure.map_map measurable_fst hT]
      rfl
    _ = _ := by rw [show (μ ⊗ₘ κ).map T = μ ⊗ₘ κ from hJoint x, hf]

/-- For a stationary joint outcome law, the physical Husimi characteristic
at the origin is approximated by its low-mode marginal times the exact
ideal upper-mode factor. The entropy and box-size dependence are explicit. -/
theorem norm_integral_physicalWeyl_origin_sub_ideal_factor {I : Type*} [Fintype I]
    (L : SideLength) {β₀ β m r R : ℝ} (h₀ : 0 < β₀) (hβ : β₀ ≤ β) (hm : 0 ≤ m) (hr : 0 < r)
    (lo : I → Mode) (f : Position → ℂ)
    (μ ν : Measure (EuclideanSpace ℂ I)) [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    (κ : Kernel (EuclideanSpace ℂ I) (EuclideanSpace ℂ (thermalAnnulusModes L r R))) [IsMarkovKernel κ]
    (hJoint : ∀ x : UnitAddTorus (Fin 3), (μ ⊗ₘ κ).map (fun z ↦
      (weylOutcomeTranslate lo x z.1,
        weylOutcomeTranslate (fun k : thermalAnnulusModes L r R ↦ k.val) x z.2)) = μ ⊗ₘ κ)
    (hKL : klDiv (μ ⊗ₘ κ) (ν.prod ((upperIdealHusimi L β m r R (h₀.le.trans hβ) hm).map
      (MeasurableEquiv.toLp 2 (thermalAnnulusModes L r R → ℂ)))) ≠ ⊤) :
    ‖(∫ z, weylSpatialTest lo (fun k : thermalAnnulusModes L r R ↦ k.val)
        (fun i ↦ weylProbeCoefficient L f (lo i)) (fun k ↦ weylProbeCoefficient L f k) z 0 ∂(μ ⊗ₘ κ)) -
      (∫ z, Complex.exp (∑ i, 2 * ((conj (z i) * weylProbeCoefficient L f (lo i)).im : ℂ) * Complex.I) ∂μ) *
        (Real.exp (-weylAnnulusProbeNormSq L r R f -
          thermalWeylCovariance L β m r R (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)) : ℂ)‖ ≤
      4 * Real.sqrt (Real.pi ^ 2 * (2 * ((1 + ∫ x, ‖f x‖) / Real.sqrt (L.val ^ 3)) *
        Real.sqrt ((1 + (β₀ * (rescaledKineticCoefficient * r ^ 2))⁻¹) / 2)) ^ 2 / 8 *
        (klDiv (μ ⊗ₘ κ) (ν.prod ((upperIdealHusimi L β m r R (h₀.le.trans hβ) hm).map
          (MeasurableEquiv.toLp 2 (thermalAnnulusModes L r R → ℂ))))).toReal) := by
  let hi (k : thermalAnnulusModes L r R) := k.val
  have hμ := weylOutcome_stationary_fst_compProd lo hi μ κ hJoint
  have hOrigin := integral_weylSpatialAverage_eq_origin lo hi (fun i ↦ weylProbeCoefficient L f (lo i))
    (fun k ↦ weylProbeCoefficient L f k) (μ ⊗ₘ κ) hJoint
  have h := norm_integral_sub_le_physicalWeyl_idealHusimi L h₀ hβ hm hr lo f μ ν κ hKL
  rw [integral_physicalWeylSpatialAverage_ideal_factor L (h₀.trans_le hβ) hm hr.le lo f μ hμ,
    show physicalWeylSpatialAverage L r R lo f = weylSpatialAverage lo hi
      (fun i ↦ weylProbeCoefficient L f (lo i)) (fun k ↦ weylProbeCoefficient L f k) from rfl,
    hOrigin] at h
  exact h

end
end BoseEinstein
