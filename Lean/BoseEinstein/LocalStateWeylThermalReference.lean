import BoseEinstein.LocalStateIdentificationGaussian
import BoseEinstein.ThermalCovarianceFourier

/-!
# Finite-volume ideal Husimi replacement for the physical Weyl test
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ComplexConjugate Topology

noncomputable section

/-- The probe coefficient in a normalized plane wave. -/
def weylProbeCoefficient (L : SideLength) (f : Position → ℂ) (k : Mode) : ℂ :=
  ((Real.sqrt (L.val ^ 3))⁻¹ : ℝ) * thermalFourierAmplitude f (momentumGridPoint (thermalMomentumMesh L) k)

theorem norm_weylProbeCoefficient_le (L : SideLength) (f : Position → ℂ) (k : Mode) :
    ‖weylProbeCoefficient L f k‖ ≤ (Real.sqrt (L.val ^ 3))⁻¹ * ∫ x, ‖f x‖ := by
  have h : 0 ≤ (Real.sqrt (L.val ^ 3))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  unfold weylProbeCoefficient
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (norm_thermalFourierAmplitude_le f _) h

theorem norm_weylProbeCoefficient_sq (L : SideLength) (f : Position → ℂ) (k : Mode) :
    ‖weylProbeCoefficient L f k‖ ^ 2 =
      ‖thermalFourierAmplitude f (momentumGridPoint (thermalMomentumMesh L) k)‖ ^ 2 / L.val ^ 3 := by
  have h : 0 ≤ (Real.sqrt (L.val ^ 3))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  unfold weylProbeCoefficient
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h, mul_pow, inv_pow,
    Real.sq_sqrt (pow_nonneg L.property.le _), div_eq_mul_inv, mul_comm]

theorem inverse_idealGeometricSuccess {d : ℝ} (hd : 0 < d) :
    (idealGeometricSuccess d hd.le : ℝ)⁻¹ = 1 + boseOccupation d := by
  have hp : (idealGeometricSuccess d hd.le : ℝ) ≠ 0 := fun h ↦
    idealGeometricSuccess_ne_zero hd (Subtype.ext h)
  rw [← idealGeometricSuccess_mean hd.le]
  field_simp [hp]
  ring

/-- The ideal upper-mode outcome law is the finite product of the Husimi
measurements in the geometric reference. -/
def upperIdealHusimi (L : SideLength) (β m r R : ℝ) (hβ : 0 ≤ β) (hm : 0 ≤ m) :
    Measure (thermalAnnulusModes L r R → ℂ) :=
  Measure.pi fun k ↦ diagonalHusimiMeasure (fun n ↦ geometricMeasure
    (idealGeometricSuccess (idealModeGap L β m k) (idealModeGap_nonneg L hβ hm k)) {n})

/-- The additional variance of the Husimi measurement is the annular
sum of the squared probe coefficients. -/
def weylAnnulusProbeNormSq (L : SideLength) (r R : ℝ) (f : Position → ℂ) : ℝ :=
  ∑ k ∈ thermalAnnulusModes L r R, ‖weylProbeCoefficient L f k‖ ^ 2

/-- The actual characteristic of the independent ideal upper modes splits
into the variance of the Husimi measurement and the Bose covariance. -/
theorem integral_upperIdealHusimi_physical (L : SideLength) {β m r R : ℝ}
    (hβ : 0 < β) (hm : 0 ≤ m) (hr : 0 ≤ r) (f : Position → ℂ) :
    (∫ z : thermalAnnulusModes L r R → ℂ,
      Complex.exp (∑ k : thermalAnnulusModes L r R,
        2 * ((conj (z k) * weylProbeCoefficient L f k).im : ℂ) * Complex.I)
        ∂upperIdealHusimi L β m r R hβ.le hm) =
      (Real.exp (-weylAnnulusProbeNormSq L r R f -
        thermalWeylCovariance L β m r R (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)) : ℂ) := by
  let A := thermalAnnulusModes L r R
  have hgap (k : A) : 0 < idealModeGap L β m k := by
    have hk := ((mem_thermalAnnulusModes _ _ _ _).1 k.property).1
    exact mul_pos hβ (add_pos_of_pos_of_nonneg
      (mul_pos rescaledKineticCoefficient_pos (sq_pos_of_pos (hr.trans_lt hk))) hm)
  let p (k : A) := idealGeometricSuccess (idealModeGap L β m k) (idealModeGap_nonneg L hβ.le hm k)
  have hp (k : A) : p k ≠ 0 := idealGeometricSuccess_ne_zero (hgap k)
  have h := integral_geometricHusimi_characteristic_pi p hp (fun k ↦ weylProbeCoefficient L f k)
  change (∫ z : A → ℂ, Complex.exp (∑ k : A,
      2 * ((conj (z k) * weylProbeCoefficient L f k).im : ℂ) * Complex.I)
      ∂upperIdealHusimi L β m r R hβ.le hm) = _
  rw [show upperIdealHusimi L β m r R hβ.le hm =
    Measure.pi (fun k : A ↦ diagonalHusimiMeasure (fun n ↦ geometricMeasure (p k) {n})) from rfl, h]
  have hs (k : A) : ‖weylProbeCoefficient L f k‖ ^ 2 / (p k : ℝ) =
      ‖weylProbeCoefficient L f k‖ ^ 2 +
        (boseOccupation (idealModeGap L β m k) *
          ‖thermalFourierAmplitude f (momentumGridPoint (thermalMomentumMesh L) k)‖ ^ 2) / L.val ^ 3 := by
    rw [div_eq_mul_inv, show (p k : ℝ)⁻¹ = 1 + boseOccupation (idealModeGap L β m k) from
      inverse_idealGeometricSuccess (hgap k), mul_add, mul_one]
    nth_rw 2 [norm_weylProbeCoefficient_sq]
    ring
  simp only [hs, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [weylAnnulusProbeNormSq, thermalWeylCovariance, neg_add_rev, sub_eq_add_neg, add_comm]
  rw [Finset.sum_coe_sort A (fun k ↦ ‖weylProbeCoefficient L f k‖ ^ 2),
    Finset.sum_coe_sort A (fun k ↦ boseOccupation (idealModeGap L β m k) *
      ‖thermalFourierAmplitude f (momentumGridPoint (thermalMomentumMesh L) k)‖ ^ 2)]

/-- Once the measured vacuum factor has been divided out, the actual ideal
upper-mode factor converges to the thermal Gaussian factor of the paper. -/
theorem tendsto_upperIdealHusimi_without_vacuum {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {L : ι → SideLength} {β m r R : ι → ℝ} {βlim : ℝ}
    (hL : Tendsto (fun i ↦ (L i).val) l atTop) (hβlim : 0 < βlim)
    (hβ₀ : ∀ i, 0 < β i) (hβ : Tendsto β l (𝓝 βlim))
    (hm : ∀ i, 0 ≤ m i) (hm₀ : Tendsto m l (𝓝 0)) (hr : ∀ i, 0 < r i)
    (hr₀ : Tendsto r l (𝓝 0)) (hR : Tendsto R l atTop)
    {f : Position → ℂ} (hf : Integrable f) :
    Tendsto (fun i ↦ (Real.exp (weylAnnulusProbeNormSq (L i) (r i) (R i) f) : ℂ) *
      (∫ z : thermalAnnulusModes (L i) (r i) (R i) → ℂ,
        Complex.exp (∑ k : thermalAnnulusModes (L i) (r i) (R i),
          2 * ((conj (z k) * weylProbeCoefficient (L i) f k).im : ℂ) * Complex.I)
          ∂upperIdealHusimi (L i) (β i) (m i) (r i) (R i) (hβ₀ i).le (hm i))) l
      (𝓝 (Real.exp (-continuumThermalWeylCovariance βlim
        (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)) : ℂ)) := by
  have hc := tendsto_thermalWeylCovariance_fourier hL hβlim hβ hm hm₀ hr hr₀ hR hf
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (Real.continuous_exp.continuousAt.tendsto.comp hc.neg)).congr' (Eventually.of_forall fun i ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [integral_upperIdealHusimi_physical (L i) (hβ₀ i) (hm i) (hr i).le f,
    ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  abel

end
end BoseEinstein
