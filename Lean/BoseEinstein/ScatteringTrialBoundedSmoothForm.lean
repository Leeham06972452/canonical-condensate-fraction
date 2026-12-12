import BoseEinstein.ScatteringTrialBoundedSmoothing
import BoseEinstein.ScatteringTrialHardSphereSmoothForm

/-!
# The bounded-potential occupation form limit

The smooth periodic Bernstein factors converge after multiplication by
an occupation wave in the actual form domain for the bounded repulsion.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- Smooth filtered occupation waves converge in the bounded physical
form norm to the occupation wave times the exact scattering cutoff. -/
theorem exists_boundedScatteringTrialApprox_occupationForm_limit (L : SideLength) (w : BoundedRepulsion)
    {C R : ℝ} (hV : ∀ t, w.radialValue t ∈ Icc (0 : ℝ) C) (hwR : w.range ≤ R) (hFits : R < L.val / 2)
    (n : ℕ) (α : Occupation n) :
    let P := boundedScatteringTrialApproxProfile L w.measurable_radialValue hV (w.range_pos.trans_le hwR) hFits
    ∃ u : hilbertFormDomain ⟨n, L⟩ (.bounded w),
      Tendsto (fun k ↦ (P k).occupationForm (.bounded w) (show (P k).admissible (.bounded w) from trivial) n α)
        atTop (𝓝 u) ∧
      ((formEmbedding ⟨n, L⟩ (.bounded w) u).val : Configuration ⟨n, L⟩ → ℂ) =ᵐ[volume]
        fun X ↦ scatteringTrialFactor
          (scatteringTrialPeriodicPair L (boundedScatteringRadialCutoff w.radialValue R)) X •
            occupationWave ⟨n, L⟩ α X := by
  let hR := w.range_pos.trans_le hwR
  let hSupp (t : ℝ) (ht : w.range < t) := w.radialValue_eq_zero_of_range_lt ht
  let P := boundedScatteringTrialApproxProfile L w.measurable_radialValue hV hR hFits
  let f := boundedScatteringTrialRadialApprox w.measurable_radialValue hV hR
  let fLimit := boundedScatteringRadialCutoff w.radialValue R
  let gLimit := scatteringTrialRadialGradient 0 R (boundedScatteringRadialInterior w.radialValue R)
  obtain ⟨B, _, hB⟩ := exists_boundedScatteringTrialRadialApprox_deriv_bound w.measurable_radialValue hV hR
  obtain ⟨hValue, hDeriv, hBound⟩ := scatteringTrialLiftProduct_limits ⟨n, L⟩ hFits f fLimit gLimit
    (fun k ↦ (contDiff_boundedScatteringTrialRadialApprox w.measurable_radialValue hV hR k).differentiable (by simp))
    (eventuallyEq_boundedScatteringTrialRadialApprox_near_zero w.measurable_radialValue hV hR)
    (fun k _ hr ↦ boundedScatteringTrialRadialApprox_one_of_ge w.measurable_radialValue hV hR k hr.le)
    (fun k ↦ (P k).smooth.differentiable (by simp))
    (fun k _ hr ↦ boundedScatteringTrialRadialApprox_mem_Icc w.measurable_radialValue hV hR k hr)
    (fun _ hr ↦ tendsto_boundedScatteringTrialRadialApprox w.measurable_radialValue hV hR
      w.range_pos hSupp hwR hr)
    (fun r _ ↦ tendsto_deriv_boundedScatteringTrialRadialApprox w.measurable_radialValue hV hR
      w.range_pos hSupp hwR r)
    ⟨B, Eventually.of_forall fun k r _ ↦ hB k r⟩
  exact exists_scatteringTrial_occupationForm_limit L (.bounded w) P (fun _ ↦ trivial) n α
    fLimit gLimit hValue hDeriv hBound

end
end BoseEinstein
