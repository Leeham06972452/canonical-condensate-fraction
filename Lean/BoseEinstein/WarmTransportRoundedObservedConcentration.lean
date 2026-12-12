import BoseEinstein.WarmTransportRoundedObservedSiteError
import BoseEinstein.WarmTransportRoundedSiteFailure

/-! # The observed terminal count concentrates on every rounded warm cube -/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

set_option maxHeartbeats 1600000 in
/-- The observed terminal density converges in (L^1) to the ideal
fraction uniformly over the physical rounded mesh and its terminal cubes.
All four exact local failure terms are discharged. -/
theorem exists_eventually_roundedWarmObservedDensityConcentration
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hbase : 1 < base) {tolerance : ℝ} (hTol : 0 < tolerance) :
    ∃ η > (0 : ℝ), ∃ limit > (0 : ℝ), ∃ tMax > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) tMax,
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
        RoundedWarmObservedDensityBoundAt (scaledBox (hρ i) b) (v.densityDilation (hρ i))
          (densityDilationTemperature (hρ i) (T i)) (scaledInverseTemperature (ρ i) (T i))
          base nominal t₀ η limit (fun _ _ _ _ ↦ tolerance) := by
  have hHalf : 0 < tolerance / 2 := half_pos hTol
  obtain ⟨η, hη, limit, hLimit, tMax, htMax, hObs⟩ :=
    exists_eventually_roundedWarmObservedSiteBudget v ρ T hρ hρ₀ hθ hθ₁ hWarm hbase hHalf
  have hSite := eventually_roundedWarmCanonicalSiteFailure v ρ T hρ hρ₀ hθ hθ₁ hWarm hbase hHalf
  refine ⟨η, hη, limit, hLimit, tMax, htMax, ?_⟩
  intro t₀ ht₀
  filter_upwards [hObs t₀ ht₀, hSite] with nominal hO hS
  filter_upwards [hO, hS] with i hO hS
  filter_upwards [hO, hS] with box hO hS
  intro L mesh r w k u clearance cap α q target law
  obtain ⟨hProb, hCells⟩ := hO L mesh
  refine ⟨hProb, ?_⟩
  intro n hn a ha₀ ha₁ site cell U obs siteFail diameter
  have hBound : siteFail ≤ tolerance / 2 := hS L mesh site k
  exact (hCells hn ha₀ ha₁ site cell).trans (by linarith only [hBound])

end
end BoseEinstein
