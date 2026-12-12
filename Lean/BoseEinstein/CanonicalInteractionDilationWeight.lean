import BoseEinstein.CanonicalInteractionDilationGeometry
import BoseEinstein.LabelledHeat
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Dilation of periodic pair energies and Feynman–Kac weights
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Dilate space by `s` and multiply the pullback of the original potential by `A`. -/
def BoundedRepulsion.canonicalDilation (v : BoundedRepulsion) (s A : SideLength) : BoundedRepulsion where
  value x := A.val * v.value (s.val⁻¹ • x)
  measurable := measurable_const.mul (v.measurable.comp (measurable_const_smul _))
  nonnegative _ := mul_nonneg A.property.le (v.nonnegative _)
  bounded := by
    obtain ⟨C, hC⟩ := v.bounded
    exact ⟨A.val * C, fun x ↦ mul_le_mul_of_nonneg_left (hC _) A.property.le⟩
  radial _ _ h := by
    congr 1
    apply v.radial
    simp only [norm_smul, h]
  range := s.val * v.range
  range_pos := mul_pos s.property v.range_pos
  zero_outside _ h := by
    rw [v.zero_outside _ ?_, mul_zero]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 s.property.le), inv_mul_eq_div]
    exact (lt_div_iff₀ s.property).2 (by simpa only [mul_comm] using h)
  nonzero_measure := by
    have hSupport : {x : Position | 0 < A.val * v.value (s.val⁻¹ • x)} =
        (s.val⁻¹ • ·) ⁻¹' {x : Position | 0 < v.value x} := by
      ext x
      exact mul_pos_iff_of_pos_left A.property
    rw [hSupport, Measure.addHaar_preimage_smul _ (inv_ne_zero s.property.ne')]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (abs_pos.2
      (inv_ne_zero (pow_ne_zero _ (inv_ne_zero s.property.ne'))))).ne' v.nonzero_measure.ne'

/-- Hard cores dilate by their radius and bounded repulsions by their range and amplitude. -/
def Interaction.canonicalDilation (v : Interaction) (s A : SideLength) : Interaction :=
  match v with
  | .bounded w => .bounded (w.canonicalDilation s A)
  | .hardSphere a => .hardSphere ⟨s.val * a.val, mul_pos s.property a.property⟩

theorem BoundedRepulsion.periodize_canonicalDilation (v : BoundedRepulsion) (L s A : SideLength) (x : Torus L) :
    (v.canonicalDilation s A).periodize (canonicalDilationSide L s) (canonicalDilationTorus L s x) =
      A.val * v.periodize L x := by
  rw [BoundedRepulsion.periodize, BoundedRepulsion.periodize, ← tsum_mul_left]
  apply tsum_congr
  intro m
  change A.val * v.value (s.val⁻¹ • (WithLp.toLp 2 _ : Position)) = A.val * v.value (WithLp.toLp 2 _)
  congr 2
  ext j
  change s.val⁻¹ * (liftedCoordinate (canonicalDilationSide L s) (canonicalDilationCircle L s (x j)) +
      (s.val * L.val) * (m j : ℝ)) = liftedCoordinate L (x j) + L.val * (m j : ℝ)
  rw [liftedCoordinate_canonicalDilationCircle]
  field_simp [s.property.ne']

theorem Interaction.pairEnergy_canonicalDilation (b : Box) (v : Interaction) (s A : SideLength)
    (X : Configuration b) :
    (v.canonicalDilation s A).pairEnergy (canonicalDilationBox b s) (canonicalDilationConfiguration b s X) =
      A.val * v.pairEnergy b X := by
  cases v with
  | hardSphere _ => exact (mul_zero A.val).symm
  | bounded w =>
    unfold Interaction.canonicalDilation Interaction.pairEnergy
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hSub : canonicalDilationConfiguration b s X i - canonicalDilationConfiguration b s X j =
        canonicalDilationTorus b.side s (X i - X j) := by
      funext k
      exact (canonicalDilationCircle_sub b.side s (X i k) (X j k)).symm
    rw [hSub, w.periodize_canonicalDilation]

/-- On normalized-time paths the reciprocal duration compensates the amplitude factor. -/
theorem interactionPathWeight_canonicalDilation (b : Box) (v : Interaction) (s A : SideLength) (t : ℝ)
    (ω : ConfigurationPath b.particles b.side) :
    interactionPathWeight (canonicalDilationBox b s) (v.canonicalDilation s A) (t / A.val)
      (canonicalDilationPath b s ω) = interactionPathWeight b v t ω := by
  cases v with
  | bounded v =>
    change ENNReal.ofReal (Real.exp (-(t / A.val) *
        ∫ u : Time, (Interaction.bounded v |>.canonicalDilation s A).pairEnergy _
          (canonicalDilationConfiguration b s (ω u)))) = ENNReal.ofReal (softPathWeight b v t ω)
    simp_rw [Interaction.pairEnergy_canonicalDilation, integral_const_mul, softPathWeight]
    congr 2
    field_simp [A.property.ne']
  | hardSphere a =>
    classical
    have h := mem_staysAllowed_canonicalDilation b s a.val ω
    change (staysAllowed b.particles (canonicalDilationSide b.side s) (s.val * a.val)).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (canonicalDilationPath b s ω) =
      (staysAllowed b.particles b.side a.val).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
    by_cases hω : ω ∈ staysAllowed b.particles b.side a.val
    · rw [indicator_of_mem (h.2 hω), indicator_of_mem hω]
    · rw [indicator_of_notMem (hω ∘ h.1), indicator_of_notMem hω]

end
end BoseEinstein
