import BoseEinstein.WarmTransportRoundedIrregular
import BoseEinstein.WarmTransportRoundedVisitorCap
import BoseEinstein.WarmTransportRoundedSeparation

/-! The combined physical one-site failure for the rounded warm mesh. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical Topology

noncomputable section

set_option maxHeartbeats 1400000 in
/-- All four physical tests pass with arbitrarily small combined failure
probability, uniformly over rounded sites and whole-period mark windows. -/
theorem eventually_roundedWarmCanonicalSiteFailure
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hbase : 1 < base) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      let w := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal b.side.val)
        (site : Fin 3 → Fin mesh.siteCount) (k : ℕ),
        let r := torusMeshWidth b.side mesh.siteCount
        let u := w.scatteringLength
        let cap := ⌊r ^ 10⌋₊
        warmTransportCanonicalSiteFailure b w τ k r u (u ^ (1 / 16 : ℝ)) cap cap
          (torusMeshCenter b.side site) ≤ ε := by
  have hQuarter : 0 < ε / 4 := div_pos hε (by norm_num)
  have hA := eventually_roundedWarmPhaseAnchorCap v ρ T hρ hρ₀ hbase hQuarter
  have hV := eventually_roundedWarmVisitorCap v ρ T hρ hρ₀ hθ hθ₁ hWarm hbase hQuarter
  have hI := eventually_roundedWarmIrregularVisitor v ρ T hρ hρ₀ hθ hθ₁ hWarm hbase hQuarter
  have hS := eventually_roundedWarmPhaseSeparation v ρ T hρ hρ₀ hθ hθ₁ hWarm hbase hQuarter
  have hZ := (eventually_volumeThenDilute ρ).1
    (eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρ₀)
  filter_upwards [hA, hV, hI, hS] with nominal hA hV hI hS
  filter_upwards [hA, hV, hI, hS, hZ] with i hA hV hI hS hZ
  filter_upwards [hA, hV, hI, hS, hZ] with box hA hV hI hS hZ
  intro b w τ L mesh site k r u cap
  let x := torusMeshCenter b.side site
  have hBound := warmTransportCanonicalSiteFailure_le_halfPathEvents b w τ hZ k r u (u ^ (1 / 16 : ℝ)) cap cap x
  have hAnchor := hA L mesh site
  have hVisitors := hV L mesh site
  have hIrregular := hI L mesh site
  have hSeparation := hS L mesh site
  linarith only [hBound, hAnchor, hVisitors, hIrregular, hSeparation]

end
end BoseEinstein
