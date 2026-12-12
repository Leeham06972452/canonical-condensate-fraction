import BoseEinstein.LocalStateWeylSpatialAverage

/-!
# Stationarity of the spatially averaged Weyl test
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Spatial translations rotate a Fourier outcome by its momentum character. -/
def weylOutcomeTranslate {K : Type*} [Fintype K] (k : K → Mode) (x : UnitAddTorus (Fin 3))
    (z : EuclideanSpace ℂ K) : EuclideanSpace ℂ K :=
  WithLp.toLp 2 (fun j ↦ UnitAddTorus.mFourier (k j) x * z j)

theorem measurable_weylOutcomeTranslate {K : Type*} [Fintype K]
    (k : K → Mode) (x : UnitAddTorus (Fin 3)) : Measurable (weylOutcomeTranslate k x) := by
  apply Continuous.measurable
  have he (j : K) : Continuous (fun z : EuclideanSpace ℂ K ↦
      UnitAddTorus.mFourier (k j) x * z j) :=
    continuous_const.mul (PiLp.continuous_apply 2 (fun _ : K ↦ ℂ) j)
  exact (PiLp.continuous_toLp 2 (fun _ : K ↦ ℂ)).comp (continuous_pi he)

private theorem mFourier_eval_zero (k : Mode) : UnitAddTorus.mFourier k 0 = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.zero_apply, fourier_eval_zero,
    Finset.prod_const_one]

private theorem weylOutcomeTranslate_coefficient {K : Type*} [Fintype K]
    (x : UnitAddTorus (Fin 3)) (k : K → Mode) (c : K → ℂ) (w : EuclideanSpace ℂ K) (j : K) :
    conj (w j) * c j * UnitAddTorus.mFourier (-k j) x =
      conj ((weylOutcomeTranslate k x w) j) * c j * UnitAddTorus.mFourier (-k j) 0 := by
  rw [mFourier_eval_zero, mul_one, UnitAddTorus.mFourier_neg]
  change _ = conj (UnitAddTorus.mFourier (k j) x * w j) * c j
  rw [map_mul]
  ring

/-- The physical phase at position `x` is its phase at the origin after
the Fourier translation of both sets of outcomes. -/
theorem weylSpatialTest_eq_origin_translated (lo : I → Mode) (hi : J → Mode)
    (a : I → ℂ) (b : J → ℂ) (z : EuclideanSpace ℂ I × EuclideanSpace ℂ J)
    (x : UnitAddTorus (Fin 3)) :
    weylSpatialTest lo hi a b z x = weylSpatialTest lo hi a b
      (weylOutcomeTranslate lo x z.1, weylOutcomeTranslate hi x z.2) 0 := by
  unfold weylSpatialTest
  simp_rw [weylOutcomeTranslate_coefficient x lo a z.1, weylOutcomeTranslate_coefficient x hi b z.2]

/-- Stationarity converts the expectation of the averaged phase into the
expectation at the origin, retaining the same physical probe. -/
theorem integral_weylSpatialAverage_eq_origin (lo : I → Mode) (hi : J → Mode)
    (a : I → ℂ) (b : J → ℂ) (μ : Measure (EuclideanSpace ℂ I × EuclideanSpace ℂ J))
    [IsProbabilityMeasure μ]
    (hStationary : ∀ x : UnitAddTorus (Fin 3),
      μ.map (fun z ↦ (weylOutcomeTranslate lo x z.1, weylOutcomeTranslate hi x z.2)) = μ) :
    (∫ z, weylSpatialAverage lo hi a b z ∂μ) = ∫ z, weylSpatialTest lo hi a b z 0 ∂μ := by
  have hMeas := (continuous_weylSpatialTest lo hi a b).measurable
  have hInt : Integrable (Function.uncurry (weylSpatialTest lo hi a b)) (μ.prod weylSpatialHaar) := by
    apply Integrable.of_bound hMeas.aestronglyMeasurable 1
    exact Eventually.of_forall fun zx ↦ (norm_weylSpatialTest lo hi a b zx.1 zx.2).le
  have hOrigin : Measurable (fun z ↦ weylSpatialTest lo hi a b z 0) := by
    have hLow (i : I) : Continuous (fun z : EuclideanSpace ℂ I × EuclideanSpace ℂ J ↦ z.1 i) :=
      (PiLp.continuous_apply 2 (fun _ : I ↦ ℂ) i).comp continuous_fst
    have hUpper (j : J) : Continuous (fun z : EuclideanSpace ℂ I × EuclideanSpace ℂ J ↦ z.2 j) :=
      (PiLp.continuous_apply 2 (fun _ : J ↦ ℂ) j).comp continuous_snd
    unfold weylSpatialTest
    fun_prop
  have hAt (x : UnitAddTorus (Fin 3)) : (∫ z, weylSpatialTest lo hi a b z x ∂μ) =
      ∫ z, weylSpatialTest lo hi a b z 0 ∂μ := by
    let T (z : EuclideanSpace ℂ I × EuclideanSpace ℂ J) :=
      (weylOutcomeTranslate lo x z.1, weylOutcomeTranslate hi x z.2)
    have hT : Measurable T :=
      ((measurable_weylOutcomeTranslate lo x).comp measurable_fst).prodMk
        ((measurable_weylOutcomeTranslate hi x).comp measurable_snd)
    simp_rw [weylSpatialTest_eq_origin_translated lo hi a b _ x]
    rw [← integral_map hT.aemeasurable (hOrigin.aestronglyMeasurable (μ := μ.map T)), hStationary x]
  unfold weylSpatialAverage
  rw [integral_integral_swap hInt]
  simp_rw [hAt]
  simp

end
end BoseEinstein
