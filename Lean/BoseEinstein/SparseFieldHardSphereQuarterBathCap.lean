import BoseEinstein.SparseFieldHardSphereQuarterTranslateCap
import BoseEinstein.SparseProbeBathDensityCap
import BoseEinstein.SparseProbeQuarterRetained

/-! The physical cap in the adjacent-sector bath density used by insertion. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OAI.HardSphere
open scoped ENNReal

open private measurable_wholePeriodCutDensity from BoseEinstein.SparseFieldWholePeriodDensitySmoothing
open private canonicalStaticFieldLoopMeasure_scale from BoseEinstein.SparseFieldTiltedStationarity
open private canonicalStaticFieldCutOneBodyDensity_scale' from BoseEinstein.SparseProbeQuarterRetained

noncomputable section

/-- Writing the quarter field as an indicator amplitude or as a coupling times an
indicator gives the same physical field pointwise. -/
theorem sparseProbeQuarterField_eq_mul_indicator (L : SideLength) {n : ℕ}
    (S : Finset (Child n)) (ε : ℝ) :
    let r := torusMeshWidth L n
    let f := (coldProbeHalfRegion L S (torusMeshCenter L) (r / 4)).indicator (fun _ ↦ (1 : ℝ))
    sparseProbeQuarterField L S ε = fun x ↦ (ε / r ^ 2) * f x := by
  intro r f
  funext x
  by_cases hx : x ∈ coldProbeHalfRegion L S (torusMeshCenter L) (r / 4) <;>
    simp [sparseProbeQuarterField, f, r, hx]

/-- The max-sector weights agree exactly with the indicator-and-coupling convention. -/
theorem staticFieldSectorWeight_quarterField_eq (b : Box) (v : Interaction) (T : Temperature)
    {n : ℕ} (S : Finset (Child n)) (ε μ : ℝ) :
    let r := torusMeshWidth b.side n
    let f := (coldProbeHalfRegion b.side S (torusMeshCenter b.side) (r / 4)).indicator (fun _ ↦ (1 : ℝ))
    staticFieldSectorWeight b v T (sparseProbeQuarterField b.side S ε) (-1) μ =
      staticFieldSectorWeight b v T f (-(ε / r ^ 2)) μ := by
  intro r f
  have h (k : ℕ) :
      canonicalStaticFieldLoopMeasure (b.withParticles k) v T (sparseProbeQuarterField b.side S ε) (-1) =
        canonicalStaticFieldLoopMeasure (b.withParticles k) v T f (-(ε / r ^ 2)) := by
    rw [sparseProbeQuarterField_eq_mul_indicator]
    simpa only [neg_neg] using canonicalStaticFieldLoopMeasure_scale (b.withParticles k) v T f (-(ε / r ^ 2))
  funext j
  simp only [staticFieldSectorWeight, staticFieldMaxSectorRatio, staticFieldSectorRatio, h]

/-- The physical cut densities in the two coupling conventions agree exactly. -/
theorem canonicalStaticFieldCutOneBodyDensity_quarterField_eq (b : Box) (v : Interaction)
    (T : Temperature) {n : ℕ} (S : Finset (Child n)) (ε : ℝ) :
    let r := torusMeshWidth b.side n
    let f := (coldProbeHalfRegion b.side S (torusMeshCenter b.side) (r / 4)).indicator (fun _ ↦ (1 : ℝ))
    canonicalStaticFieldCutOneBodyDensity b v T (sparseProbeQuarterField b.side S ε) (-1) =
      canonicalStaticFieldCutOneBodyDensity b v T f (-(ε / r ^ 2)) := by
  intro r f
  rw [sparseProbeQuarterField_eq_mul_indicator]
  exact canonicalStaticFieldCutOneBodyDensity_scale' b v T f (ε / r ^ 2)

set_option maxHeartbeats 1600000 in
/-- The common-translate cap of each density gives the pointwise physical
bath contact cap for the sector and its predecessor at every positive buffer. -/
theorem sparseProbeQuarter_sum_smoothedBathDensity_le (b : Box) (a : SideLength) (T : Temperature)
    {n : ℕ} (S : Finset (Child n)) (ε μ : ℝ) {I : Type*} [Fintype I] (center : I → Torus b.side)
    (A : ℝ) (hA : 0 ≤ A) {buffer : ℝ} (hBuffer : 0 < buffer) :
    let v := Interaction.hardSphere a
    let w := sparseProbeQuarterField b.side S ε
    let q (j : Fin (b.particles + 1)) := ENNReal.ofReal (staticFieldSectorWeight b v T w (-1) μ j)
    (∀ j : Fin (b.particles + 1), ∀ᵐ z ∂(volume : Measure (Torus b.side)),
      (∑ i, q j * canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T w (-1)
        (z + center i)) ≤ (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal A) →
    ∀ (j : Fin (b.particles + 1)) (z : Torus b.side),
      let prev : Fin (b.particles + 1) := ⟨j.val - 1, (Nat.sub_le _ _).trans_lt j.isLt⟩
      (∑ i, sparseProbeSmoothedBathDensity (b.withParticles j) v T w buffer (q j) (q prev)
        (z + center i)) ≤ (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal (1 + 2 * A) := by
  intro v w q hCap j z prev
  have hw : Measurable w := sparseProbeQuarterField_measurable b.side S ε
  let B := b.withParticles j
  have hNow : Measurable (canonicalStaticFieldCutOneBodyDensity B v T w (-1)) :=
    measurable_wholePeriodCutDensity B v T hw
  have hPrev : Measurable (canonicalStaticFieldCutOneBodyDensity (B.withParticles (B.particles - 1)) v T w (-1)) :=
    measurable_wholePeriodCutDensity (B.withParticles (B.particles - 1)) v T hw
  have hh : ∀ᵐ z ∂(volume : Measure (Torus b.side)),
      (∑ i, q prev * canonicalStaticFieldCutOneBodyDensity (B.withParticles (B.particles - 1)) v T w (-1)
        (z + center i)) ≤ (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal A := hCap prev
  have h := sparseProbe_sum_smoothedBathDensity_le B v T w hBuffer (q j) (q prev) center hNow hPrev
    _ _ (hCap j) hh z
  refine h.trans_eq ?_
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat, two_mul, mul_add, mul_add, mul_one]

end
end BoseEinstein
