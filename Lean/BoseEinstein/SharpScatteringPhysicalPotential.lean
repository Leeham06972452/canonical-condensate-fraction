import BoseEinstein.CanonicalInteractionDilationWeight
import BoseEinstein.LocalTorusPhysicalBound
import BoseEinstein.SharpScatteringErrorAbsorptionPhysical

/-!
# The bounded potential in the rescaled scattering energy

At a fixed torus side the rescaled kinetic convention multiplies both
the quadratic interaction energy and the radial potential by the same
coefficient.
-/

namespace BoseEinstein

open MeasureTheory Metric Set

noncomputable section

/-- Multiplying the potential amplitude leaves its interaction range fixed. -/
def BoundedRepulsion.withAmplitude (v : BoundedRepulsion) (κ : SideLength) : BoundedRepulsion :=
  v.canonicalDilation ⟨1, zero_lt_one⟩ κ

@[simp] theorem BoundedRepulsion.withAmplitude_value (v : BoundedRepulsion) (κ : SideLength)
    (x : Position) : (v.withAmplitude κ).value x = κ.val * v.value x := by
  simp [BoundedRepulsion.withAmplitude, BoundedRepulsion.canonicalDilation]

@[simp] theorem BoundedRepulsion.withAmplitude_range (v : BoundedRepulsion) (κ : SideLength) :
    (v.withAmplitude κ).range = v.range := by
  simp [BoundedRepulsion.withAmplitude, BoundedRepulsion.canonicalDilation]

@[simp] theorem BoundedRepulsion.withAmplitude_periodize (v : BoundedRepulsion)
    (κ L : SideLength) (x : Torus L) : (v.withAmplitude κ).periodize L x = κ.val * v.periodize L x := by
  simp_rw [BoundedRepulsion.periodize, BoundedRepulsion.withAmplitude_value, tsum_mul_left]

@[simp] theorem Interaction.pairEnergy_bounded_withAmplitude (b : Box) (v : BoundedRepulsion)
    (κ : SideLength) (X : Configuration b) :
    (Interaction.bounded (v.withAmplitude κ)).pairEnergy b X = κ.val * (Interaction.bounded v).pairEnergy b X := by
  simp only [Interaction.pairEnergy, BoundedRepulsion.withAmplitude_periodize, Finset.mul_sum]

theorem integral_pairEnergy_bounded_withAmplitude (b : Box) (v : BoundedRepulsion)
    (κ : SideLength) (ψ : Configuration b → ℂ) :
    (∫ X, (Interaction.bounded (v.withAmplitude κ)).pairEnergy b X * ‖ψ X‖ ^ 2) =
      κ.val * ∫ X, (Interaction.bounded v).pairEnergy b X * ‖ψ X‖ ^ 2 := by
  simp_rw [Interaction.pairEnergy_bounded_withAmplitude, mul_assoc, integral_const_mul]

/-- The inverse-square dilation together with the physical energy conversion. -/
def BoundedRepulsion.sharpScatteringPotential (v : BoundedRepulsion) {s : ℝ} (hs : 0 < s) : BoundedRepulsion :=
  (v.localTorusScaled hs).withAmplitude ⟨rescaledKineticCoefficient, rescaledKineticCoefficient_pos⟩

@[simp] theorem BoundedRepulsion.sharpScatteringPotential_range (v : BoundedRepulsion) {s : ℝ} (hs : 0 < s) :
    (v.sharpScatteringPotential hs).range = s * v.range := by
  rw [BoundedRepulsion.sharpScatteringPotential, BoundedRepulsion.withAmplitude_range]
  rfl

theorem BoundedRepulsion.sharpScatteringPotential_value (v : BoundedRepulsion) {s : ℝ}
    (hs : 0 < s) (x : Position) : (v.sharpScatteringPotential hs).value x = v.rescaledRadialValue s ‖x‖ := by
  rw [BoundedRepulsion.sharpScatteringPotential, BoundedRepulsion.withAmplitude_value]
  change rescaledKineticCoefficient * ((s ^ 2)⁻¹ * v.radialValue (‖x‖ / s)) =
    (rescaledKineticCoefficient * v.radialValue (‖x‖ / s)) / s ^ 2
  ring

theorem BoundedRepulsion.sharpScatteringPotential_radial (v : BoundedRepulsion) {s : ℝ}
    (hs : 0 < s) (r : ℝ) :
    (v.sharpScatteringPotential hs).radialValue r = v.rescaledRadialValue s r := by
  unfold BoundedRepulsion.radialValue
  rw [BoundedRepulsion.sharpScatteringPotential_value, norm_smul,
    (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one, mul_one, Real.norm_eq_abs]
  have hV : v.radialValue (|r| / s) = v.radialValue (r / s) := by
    unfold BoundedRepulsion.radialValue
    apply v.radial
    simp only [norm_smul, Real.norm_eq_abs, abs_div, abs_abs]
  change rescaledKineticCoefficient * v.radialValue (|r| / s) / s ^ 2 =
    rescaledKineticCoefficient * v.radialValue (r / s) / s ^ 2
  rw [hV]

/-- Every radius in the shell is exterior once the scaled interaction
range fits strictly inside its inner radius. -/
theorem BoundedRepulsion.sharpScatteringPotential_annulus (v : BoundedRepulsion) {s l : ℝ}
    (hs : 0 < s) (hRange : s * v.range < l / 2) (r : ℝ) (hr : r ∈ Ioo (l / 2) l) :
    s * v.scatteringLength < r ∧ r ≤ l ∧
      HasNormalizedScatteringProfile (v.sharpScatteringPotential hs).radialValue (s * v.scatteringLength) r := by
  refine ⟨(mul_lt_mul_of_pos_left v.scatteringLength_nonneg_lt_range.2 hs).trans (hRange.trans hr.1),
    hr.2.le, ?_⟩
  rw [funext (v.sharpScatteringPotential_radial hs)]
  exact v.hasNormalizedScatteringProfile_rescaled hs (hRange.trans hr.1).le

theorem BoundedRepulsion.integral_pairEnergy_sharpScatteringPotential (b : Box) (v : BoundedRepulsion)
    {s : ℝ} (hs : 0 < s) (ψ : Configuration b → ℂ) :
    (∫ X, (Interaction.bounded (v.sharpScatteringPotential hs)).pairEnergy b X * ‖ψ X‖ ^ 2) =
      rescaledKineticCoefficient * ∫ X, (Interaction.bounded (v.localTorusScaled hs)).pairEnergy b X * ‖ψ X‖ ^ 2 :=
  integral_pairEnergy_bounded_withAmplitude b (v.localTorusScaled hs) _ ψ

end
end BoseEinstein
