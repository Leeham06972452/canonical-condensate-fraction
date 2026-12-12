import BoseEinstein.WarmTransportEndpointFlatness
import BoseEinstein.WarmTransportProfileMeasure
import BoseEinstein.CanonicalWholePeriodMarkDiameterTail

/-! Normalized warm endpoint profiles and their common terminal-cube scale. -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment
open scoped ENNReal BigOperators

noncomputable section

/-- The heat time on any realized canonical record is half the physical
segment duration, independently of its permutations and mark positions. -/
theorem WholePeriodCanonicalRawBranch.armDuration_eq_halfSegment
    {b : Box} {T : Temperature} {k : ℕ} (p : WholePeriodCanonicalRawBranch b T k) :
    p.stitch.armDuration.val = wholePeriodSegmentDuration T k / 2 := by
  rw [p.stitch.armDuration_val]
  change (MarkedSegment.halfPieces k : ℝ) * (T.val⁻¹ / 2) = wholePeriodSegmentDuration T k / 2
  rw [wholePeriodSegmentDuration, mul_div_assoc]

/-- The measure of every terminal cube can be read from its common width. -/
theorem volumeReal_torusTerminalCube (L : SideLength) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n)
    {w : ℝ} (hw₀ : 0 ≤ w) (hw : w < 1 / 2) :
    (volume : Measure (Torus L)).real (torusTerminalCube L site w sub) =
      torusTerminalCubeWidth L m n w ^ 3 := by
  rw [measureReal_def, volume_torusTerminalCube L hm hn site sub hw₀ hw.le,
    ENNReal.toReal_ofReal (pow_nonneg (torusTerminalCubeWidth_pos L hm hn hw).le _)]

/-- The common cube factor is positive for a positive retained fraction
and an exclusion loss strictly below one. -/
theorem warmTerminalPairFactor_pos (L : SideLength) {t : ℝ} (ht : 0 < t)
    (t₀ : ℝ) (fraction : Fin 2 → ℝ) (hFraction : ∀ i, 0 < fraction i) {δ : ℝ} (hδ : δ < 1) :
    0 < deletionTerminalPairFactor t₀ (fun _ ↦ deletionTerminalWindingRemainder L t) fraction δ := by
  unfold deletionTerminalPairFactor
  exact div_pos (div_pos (mul_pos (Finset.prod_pos fun _ _ ↦
    pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (deletionTerminalWindingRemainder_nonneg L ht)) _)
      (Real.exp_pos _)) (Finset.prod_pos fun i _ ↦ hFraction i)) (sub_pos.mpr hδ)

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
  (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "F" => warmTerminalRealProfile b T k v r reg clearance cap visitors
local notation "density" => warmTransportTerminalDensity b T k v r reg clearance cap visitors
local notation "mean" => warmTransportTerminalMean b T k v r reg clearance cap visitors

/-- The exact gain carried by the real retained profile survives division
by the physical density scale used in the warm terminal rectangle. -/
theorem warmTransportTerminalDensity_le_mean_of_realProfile
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (home U : Set (Torus b.side))
    (z : WholePeriodCanonicalRemainder b T k) {ρ D : ℝ} (hρ : 0 < ρ)
    (hProfile : ∀ x ∈ U, F q home z x ≤ D * ∫ y, F q home z y ∂terminalEndpointMeasure volume U) :
    ∀ x ∈ U, density q home ρ (z, x) ≤ D * mean q home U ρ z := by
  let μ := terminalEndpointMeasure (volume : Measure (Torus b.side)) U
  have hDensity (y : Torus b.side) : density q home ρ (z, y) = F q home z y / ρ := by
    rw [warmTransportTerminalDensity, warmTerminalRealProfile_eq_toReal b T k v r reg clearance cap visitors q home z y
      (wholePeriodCanonicalTerminalProfile_ne_top b T k v r reg clearance cap visitors hq hq₁ home y z)]
  have hMean : mean q home U ρ z = (∫ y, F q home z y ∂μ) / ρ := by
    unfold warmTransportTerminalMean
    simp_rw [hDensity, div_eq_mul_inv, integral_mul_const]
    rfl
  intro x hx
  rw [hDensity, hMean, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hProfile x hx) hρ.le

end
end BoseEinstein
