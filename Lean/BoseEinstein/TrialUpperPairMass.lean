import BoseEinstein.ScatteringTrialBoundedSmoothCosts
import BoseEinstein.ScatteringTrialConstantModePosition
import BoseEinstein.ScatteringTrialHardSphereSmoothCosts
import BoseEinstein.ScatteringTrialWeylMarkedEnergy

/-!
# Pair masses in the normalization of the Fock form

The physical scattering coefficient controls the marked cost with
native kinetic coefficient one after division by the kinetic prefactor.
For bounded repulsion the potential is multiplied by that same prefactor.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology ENNReal
open private eventually_hardSphereTrialApprox_periodicGradient_bound
  from BoseEinstein.ScatteringTrialHardSphereSmoothCosts
open private torus_volume_univ from BoseEinstein.ScatteringTrialConstantModePosition

noncomputable section

private theorem lintegral_ofReal_le_of_bounded_integral_le (L : SideLength)
    {g : Torus L → ℝ} {B E : ℝ} (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x)
    (hgB : ∀ x, g x ≤ B) (hE : ∫ x, g x ≤ E) :
    (∫⁻ x, ENNReal.ofReal (g x)) ≤ ENNReal.ofReal E := by
  let : IsFiniteMeasure (volume : Measure (Torus L)) := ⟨by
    rw [torus_volume_univ]
    exact ENNReal.ofReal_lt_top⟩
  have hInt : Integrable g := (integrable_const B).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (hg₀ x)).symm ▸ hgB x)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hg₀)]
  exact ENNReal.ofReal_le_ofReal hE

set_option maxHeartbeats 900000 in
/-- Every strict allowance above the hard-sphere scattering coefficient
eventually bounds the native marked pair mass of the smooth profiles. -/
theorem eventually_hardSphereScatteringTrialApprox_nativePairMass_le (L : SideLength)
    {a R E : ℝ} (ha : 0 < a) (haR : a < R) (hR : R < L.val / 2)
    (hE : a / (1 - a / R) < E) (aPhys : {a : ℝ // 0 < a}) :
    let f := hardSphereScatteringTrialApproxProfile L ha haR hR
    ∀ᶠ k in atTop, (∫⁻ x : Torus L, ENNReal.ofReal
      ((1 : ℝ) * (f k).pairGradient x ^ 2 +
        (Interaction.hardSphere aPhys).scatteringTrialPairPotential L x / 2 * (f k).value x ^ 2)) ≤
      ENNReal.ofReal (E / rescaledKineticCoefficient) := by
  intro f
  have hT := (tendsto_hardSphereScatteringTrialApprox_costs L ha haR hR).1
  filter_upwards [hT.eventually (Iio_mem_nhds hE),
    eventually_hardSphereTrialApprox_periodicGradient_bound L ha haR hR] with k hk hBound
  simp only [Interaction.scatteringTrialPairPotential, one_mul, zero_div, zero_mul, add_zero]
  apply lintegral_ofReal_le_of_bounded_integral_le L ((f k).measurable_pairGradient.pow_const 2) (fun _ ↦ sq_nonneg _)
    (fun x ↦ pow_le_pow_left₀ (norm_nonneg _) ((le_abs_self _).trans (hBound x)) 2)
  apply (le_div_iff₀ rescaledKineticCoefficient_pos).2
  rw [mul_comm, ← integral_const_mul]
  exact hk.le

/-- With no spatial change, dilation by the kinetic prefactor scales
the periodized native bounded potential pointwise. -/
theorem BoundedRepulsion.periodize_canonicalDilation_unit (w : BoundedRepulsion)
    (L A : SideLength) (x : Torus L) :
    (w.canonicalDilation ⟨1, one_pos⟩ A).periodize L x = A.val * w.periodize L x := by
  simp only [BoundedRepulsion.periodize, BoundedRepulsion.canonicalDilation, inv_one, one_smul, tsum_mul_left]

set_option maxHeartbeats 1250000 in
/-- The native marked pair mass for bounded repulsion uses smooth
profiles of the physical potential with the kinetic prefactor included. -/
theorem eventually_boundedScatteringTrialApprox_nativePairMass_le (L : SideLength)
    (w : BoundedRepulsion) {C R E : ℝ} (hwR : w.range ≤ R) (hR : R < L.val / 2)
    (hV : ∀ t, (w.canonicalDilation ⟨1, one_pos⟩ ⟨rescaledKineticCoefficient,
      rescaledKineticCoefficient_pos⟩).radialValue t ∈ Icc (0 : ℝ) C) :
    let c := rescaledKineticCoefficient
    let wp := w.canonicalDilation ⟨1, one_pos⟩ ⟨c, rescaledKineticCoefficient_pos⟩
    let hwRp : wp.range ≤ R := by simpa only [wp, BoundedRepulsion.canonicalDilation, one_mul] using hwR
    let a := boundedRadialScatteringLength wp.radialValue wp.range
    let f := boundedScatteringTrialApproxProfile L wp.measurable_radialValue hV (wp.range_pos.trans_le hwRp) hR
    a / (1 - a / R) < E →
    ∀ᶠ k in atTop, (∫⁻ x : Torus L, ENNReal.ofReal
      ((1 : ℝ) * (f k).pairGradient x ^ 2 +
        (Interaction.bounded w).scatteringTrialPairPotential L x / 2 * (f k).value x ^ 2)) ≤
      ENNReal.ofReal (E / c) := by
  intro c wp hwRp a f hE
  let P := boundedScatteringTrialRadialApprox wp.measurable_radialValue hV (wp.range_pos.trans_le hwRp)
  let G (k : ℕ) (x : Torus L) := (f k).pairGradient x ^ 2 + w.periodize L x / 2 * (f k).value x ^ 2
  have hT := (tendsto_boundedScatteringTrialApprox_costs L wp hV hwRp hR).1
  obtain ⟨B, _, hB⟩ := exists_boundedScatteringTrialRadialApprox_deriv_bound wp.measurable_radialValue hV
    (wp.range_pos.trans_le hwRp)
  have hPot (x : Torus L) : wp.periodize L x = c * w.periodize L x :=
    w.periodize_canonicalDilation_unit L ⟨c, rescaledKineticCoefficient_pos⟩ x
  have hPotB (x : Torus L) : w.periodize L x ≤ C / c := (le_div_iff₀ rescaledKineticCoefficient_pos).2 (by
    rw [mul_comm, ← hPot, wp.periodize_eq_radial_torusDistance L (hwRp.trans_lt hR)]
    exact (hV _).2)
  filter_upwards [hT.eventually (Iio_mem_nhds hE)] with k hk
  simp only [Interaction.scatteringTrialPairPotential, one_mul]
  change (∫⁻ x, ENNReal.ofReal (G k x)) ≤ _
  have hMeas : Measurable (G k) := ((f k).measurable_pairGradient.pow_const 2).add
    (((Interaction.bounded w).measurable_scatteringTrialPairPotential L).div_const 2 |>.mul
      ((f k).measurable_value.pow_const 2))
  have hg₀ (x : Torus L) : 0 ≤ G k x := add_nonneg (sq_nonneg _)
    (mul_nonneg (div_nonneg (w.periodize_nonneg L x) (by norm_num)) (sq_nonneg _))
  have hgB (x : Torus L) : G k x ≤ B ^ 2 + (C / c) / 2 := by
    have hq : (f k).pairGradient x ≤ B := by
      change scatteringTrialPeriodicGradient L (P k) x ≤ B
      rw [boundedScatteringTrialApprox_periodicGradient L wp.measurable_radialValue hV
        (wp.range_pos.trans_le hwRp) hR]
      exact (le_abs_self _).trans (hB k _)
    refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) hq 2) ?_
    have hx := (f k).range x
    exact (mul_le_of_le_one_right (div_nonneg (w.periodize_nonneg L x) (by norm_num))
      (by simpa only [one_pow] using pow_le_pow_left₀ hx.1 hx.2 2)).trans
      (div_le_div_of_nonneg_right (hPotB x) (by norm_num))
  apply lintegral_ofReal_le_of_bounded_integral_le L hMeas hg₀ hgB
  apply (le_div_iff₀ rescaledKineticCoefficient_pos).2
  rw [mul_comm, ← integral_const_mul]
  exact (le_of_eq (by
    apply integral_congr_ae
    refine Eventually.of_forall fun x ↦ ?_
    change c * (scatteringTrialPeriodicGradient L (P k) x ^ 2 + w.periodize L x / 2 *
      scatteringTrialPeriodicPair L (P k) x ^ 2) = c * scatteringTrialPeriodicGradient L (P k) x ^ 2 +
        wp.periodize L x / 2 * scatteringTrialPeriodicPair L (P k) x ^ 2
    rw [hPot]
    ring)).trans hk.le

end
end BoseEinstein
