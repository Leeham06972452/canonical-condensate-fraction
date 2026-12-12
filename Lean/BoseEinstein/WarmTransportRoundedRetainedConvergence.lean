import BoseEinstein.WarmTransportRoundedRetainedSiteError
import BoseEinstein.WarmTransportRoundedSiteFailure

/-! The warm retained mean with the physical one-site loss included. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical Topology

noncomputable section

/-- The retained endpoint mean has the ideal condensate fraction to any
prescribed accuracy in every admissible terminal cube. -/
theorem exists_eventually_roundedWarmRetainedMean
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hbase : 1 < base) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∃ limit > (0 : ℝ), ∃ tMax > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) tMax,
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
        let b := scaledBox (hρ i) box
        let v := v.densityDilation (hρ i)
        let τ := densityDilationTemperature (hρ i) (T i)
        let β := scaledInverseTemperature (ρ i) (T i)
        ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal b.side.val),
          let r := torusMeshWidth b.side mesh.siteCount
          let w := t₀ ^ (1 / 4 : ℝ)
          let k := ⌊t₀ * r ^ 2 / β⌋₊
          let u := v.scatteringLength
          let clearance := u ^ (1 / 16 : ℝ)
          let cap := ⌊r ^ 10⌋₊
          let α := roundedWarmCandidateMarkRate η k
          let q := roundedWarmSelectionProbability base nominal limit
          ∀ {n : ℕ}, 0 < n →
            let a := torusTerminalCubeWidth b.side mesh.siteCount n w
            (t₀ ^ 2 * r / 4) ^ 3 ≤ a ^ 3 → 2 * a ≤ t₀ ^ 2 * r →
            ∀ (site : Fin 3 → Fin mesh.siteCount) (cell : Fin 3 → Fin n),
              let U := torusTerminalCube b.side site w cell
              |(wholePeriodCanonicalTerminalDeletion b τ k v r u clearance cap cap α q
                  (torusMeshCell b.side site) U univ).toReal / (volume : Measure (Torus b.side)).real U -
                idealFraction 1 τ| ≤ ε := by
  have hHalf : 0 < ε / 2 := half_pos hε
  obtain ⟨η, hη, limit, hLimit, tMax, hMax, hBudget⟩ :=
    exists_eventually_roundedWarmRetainedSiteBudget v ρ T hρ hρ₀ hθ hθ₁ hWarm hbase hHalf
  refine ⟨η, hη, limit, hLimit, tMax, hMax, ?_⟩
  intro t₀ ht₀
  have hSite := eventually_roundedWarmCanonicalSiteFailure v ρ T hρ hρ₀ hθ hθ₁ hWarm hbase hHalf
  filter_upwards [hBudget t₀ ht₀, hSite] with nominal hBudget hSite
  filter_upwards [hBudget, hSite] with i hBudget hSite
  filter_upwards [hBudget, hSite] with box hBudget hSite
  intro b v τ β L mesh r w k u clearance cap α q n hn a ha₀ ha₁ site cell U
  have hMean := hBudget L mesh hn ha₀ ha₁ site cell
  have hFail := hSite L mesh site k
  exact hMean.trans ((add_le_add_right hFail _).trans_eq (add_halves ε))

end
end BoseEinstein
