import BoseEinstein.ScatteringTrialHardSphereSmoothForm

/-!
# Smooth approximation at the actual hard-sphere radius

Each approximating factor vanishes on a strict enlargement of the
physical core, and its limit has the original scattering radius.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped Topology

noncomputable section

theorem hardSphereScatteringTrialApproxProfile_admissible_exact (L : SideLength)
    (a : {t : ℝ // 0 < t}) {R : ℝ} (haR : a.val < R) (hR : R < L.val / 2) (k : ℕ) :
    (hardSphereScatteringTrialApproxProfile L a.property haR hR k).admissible (.hardSphere a) :=
  ⟨hardSphereTrialApproxCoreRadius a.val R k, lt_hardSphereTrialApproxCoreRadius haR k,
    fun _ hx ↦ hardSphereTrialRadialApprox_zero_of_le_approxCore haR k hx⟩

/-- The exact cutoff at the physical hard-sphere radius is a strong form
limit in the original interacting model. -/
theorem exists_hardSphereScatteringTrialApprox_exact_occupationForm_limit (L : SideLength)
    (a : {t : ℝ // 0 < t}) {R : ℝ} (haR : a.val < R) (hR : R < L.val / 2)
    (n : ℕ) (α : Occupation n) :
    ∃ u : hilbertFormDomain ⟨n, L⟩ (.hardSphere a),
      Tendsto (fun k ↦ (hardSphereScatteringTrialApproxProfile L a.property haR hR k).occupationForm
        (.hardSphere a) (hardSphereScatteringTrialApproxProfile_admissible_exact L a haR hR k) n α)
        atTop (𝓝 u) ∧
      ((formEmbedding ⟨n, L⟩ (.hardSphere a) u).val : Configuration ⟨n, L⟩ → ℂ) =ᵐ[volume]
        fun X ↦ scatteringTrialFactor (scatteringTrialPeriodicPair L (hardSphereScatteringProfile a.val R)) X •
          occupationWave ⟨n, L⟩ α X := by
  obtain ⟨hDeriv, hBound⟩ := hardSphereTrialLiftProduct_limits ⟨n, L⟩ a.property haR hR
  exact exists_scatteringTrial_occupationForm_limit L (.hardSphere a)
    (hardSphereScatteringTrialApproxProfile L a.property haR hR)
    (hardSphereScatteringTrialApproxProfile_admissible_exact L a haR hR)
    n α (hardSphereScatteringProfile a.val R)
    (scatteringTrialRadialGradient a.val R (hardSphereRadialExterior a.val R))
    (tendsto_hardSphereTrialLiftProduct ⟨n, L⟩ a.property haR) hDeriv hBound

end
end BoseEinstein
