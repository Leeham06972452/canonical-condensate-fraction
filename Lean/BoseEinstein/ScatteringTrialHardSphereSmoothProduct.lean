import BoseEinstein.ScatteringTrialSmoothProduct
import BoseEinstein.ScatteringTrialHardSphereSmoothCosts

/-!
# Lifted hard-sphere scattering products

The physical hard-sphere approximants satisfy the radial hypotheses of
the lifted product convergence estimate in each fixed particle sector.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- The limiting lifted hard-sphere Jastrow product differential. -/
abbrev hardSphereTrialLiftProductDerivative (b : Box) (a R : ℝ) :=
  scatteringTrialLiftProductDifferential b (hardSphereScatteringProfile a R)
    (scatteringTrialRadialGradient a R (hardSphereRadialExterior a R))

theorem tendsto_hardSphereTrialLiftProduct (b : Box) {a R : ℝ} (ha : 0 < a) (haR : a < R)
    (Y : LiftedConfiguration b) :
    Tendsto (fun k ↦ scatteringTrialFactor (scatteringTrialPeriodicPair b.side (hardSphereTrialRadialApprox a R k))
      (projectConfiguration b Y)) atTop
      (𝓝 (scatteringTrialFactor (scatteringTrialPeriodicPair b.side (hardSphereScatteringProfile a R))
        (projectConfiguration b Y))) := by
  unfold scatteringTrialFactor scatteringTrialDeletedFactor
  exact tendsto_finsetProd _ (fun _ _ ↦ tendsto_hardSphereTrialRadialApprox ha haR _)

theorem hardSphereTrialLiftProduct_limits (b : Box) {a R : ℝ} (ha : 0 < a) (haR : a < R)
    (hR : R < b.side.val / 2) :
    (∀ Y : LiftedConfiguration b, Tendsto (fun k ↦ fderiv ℝ (fun Z ↦ scatteringTrialFactor
      (scatteringTrialPeriodicPair b.side (hardSphereTrialRadialApprox a R k)) (projectConfiguration b Z)) Y)
      atTop (𝓝 (hardSphereTrialLiftProductDerivative b a R Y))) ∧
    (∃ C : ℝ, ∀ᶠ k in atTop, ∀ Y : LiftedConfiguration b,
      ‖fderiv ℝ (fun Z ↦ scatteringTrialFactor
        (scatteringTrialPeriodicPair b.side (hardSphereTrialRadialApprox a R k)) (projectConfiguration b Z)) Y‖ ≤ C) := by
  let f := hardSphereTrialRadialApprox a R
  have hCore (k : ℕ) : f k =ᶠ[𝓝 0] fun _ ↦ f k 0 := by
    filter_upwards [Iio_mem_nhds ha] with t ht
    rw [show f k t = 0 from hardSphereTrialRadialApprox_zero_of_le k ht.le,
      show f k 0 = 0 from hardSphereTrialRadialApprox_zero_of_le k ha.le]
  have hBound : ∃ C : ℝ, ∀ᶠ k in atTop, ∀ r, 0 ≤ r → ‖deriv (f k) r‖ ≤ C := by
    refine ⟨2 * ((a / a ^ 2) / (1 - a / R)), ?_⟩
    filter_upwards [eventually_deriv_hardSphereTrialRadialApprox_le ha haR] with k hk
    exact fun r _ ↦ (hk r).trans (mul_le_mul_of_nonneg_left (hardSphereTrial_radialGradient_le ha haR r) (by norm_num))
  exact (scatteringTrialLiftProduct_limits b hR f (hardSphereScatteringProfile a R)
    (scatteringTrialRadialGradient a R (hardSphereRadialExterior a R))
    (fun k ↦ (contDiff_hardSphereTrialRadialApprox ha k).differentiable (by simp)) hCore
    (fun k _ hr ↦ hardSphereTrialRadialApprox_one_of_ge ha haR k hr.le)
    (fun k ↦ (hardSphereScatteringTrialApproxProfile b.side ha haR hR k).smooth.differentiable (by simp))
    (fun k r _ ↦ hardSphereTrialRadialApprox_mem_Icc ha haR k r)
    (fun r _ ↦ tendsto_hardSphereTrialRadialApprox ha haR r)
    (fun r _ ↦ tendsto_deriv_hardSphereTrialRadialApprox ha haR r) hBound).2

theorem tendsto_fderiv_hardSphereTrialLiftProduct (b : Box) {a R : ℝ} (ha : 0 < a) (haR : a < R)
    (hR : R < b.side.val / 2) (Y : LiftedConfiguration b) :
    Tendsto (fun k ↦ fderiv ℝ (fun Z ↦ scatteringTrialFactor
      (scatteringTrialPeriodicPair b.side (hardSphereTrialRadialApprox a R k)) (projectConfiguration b Z)) Y)
      atTop (𝓝 (hardSphereTrialLiftProductDerivative b a R Y)) :=
  (hardSphereTrialLiftProduct_limits b ha haR hR).1 Y

theorem eventually_norm_fderiv_hardSphereTrialLiftProduct_bounded (b : Box) {a R : ℝ}
    (ha : 0 < a) (haR : a < R) (hR : R < b.side.val / 2) :
    ∃ C : ℝ, ∀ᶠ k in atTop, ∀ Y : LiftedConfiguration b,
      ‖fderiv ℝ (fun Z ↦ scatteringTrialFactor
        (scatteringTrialPeriodicPair b.side (hardSphereTrialRadialApprox a R k)) (projectConfiguration b Z)) Y‖ ≤ C :=
  (hardSphereTrialLiftProduct_limits b ha haR hR).2

end
end BoseEinstein
