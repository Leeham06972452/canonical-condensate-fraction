import BoseEinstein.WarmSparsePressureFromNativeAuxiliary
import BoseEinstein.WarmTransportVisitorSparsePressure

/-! Ordered visitor tails on the same warm witnesses as the native auxiliary exchange. -/

namespace BoseEinstein

open Filter Set GoodSiteWitness
open scoped ENNReal Topology

noncomputable section

/-- The native auxiliary exchange input supplies the warm visitor color on
the balanced witnesses, with the physical cap and the correct order of limits. -/
theorem exists_eventually_roundedWarmWitnessVisitorTail_of_nativeAuxiliary
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ D : ℝ} (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hD : 0 ≤ D)
    {p : ℝ≥0∞} (hp : 0 < p) (hp₁ : p ≤ 1) :
    ∃ l₀ gain : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < gain ∧
      (EventuallyColdRoundedWitnesses v ρ T hρ base ζ (ColdRoundedWitnessNativeAuxiliary D l₀ gain) →
        ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
          let b := scaledBox (hρ i) box
          let w := v.densityDilation (hρ i)
          let τ := densityDilationTemperature (hρ i) (T i)
          let K := densityDilationHealingLength v (hρ i)
          ∀ mesh : RoundedCondensateMesh (base : ℝ) (4 * K) nominal b.side.val,
            let m := mesh.siteCount
            let R := torusMeshWidth b.side m
            let n := base ^ mesh.coarseLevel
            let L := base ^ mesh.fineLevel
            ∀ (V : Finset GoodSiteWitness.Position), BalancedPeriodicSites n L (4 * K / R) ζ V →
            ∀ (hValid : ∀ a ∈ V, ∀ j, a j < m) (α : Icc (0 : ℝ) 1)
              (center : GoodSiteWitness.Position → Torus b.side),
              (∀ a (ha : a ∈ V), center a = torusMeshCenter b.side (fun j ↦ ⟨a j, hValid a ha j⟩)) →
              canonicalMarkedLoopMeasure b w τ α
                {ω | ∀ a ∈ V, WarmTransportHalfVisitorFail b τ R ⌊R ^ 10⌋₊ (center a) ω.1} ≤
                  p ^ V.card) := by
  obtain ⟨l₀, gain, mass, hl₀, hl₁, hGain, hMass, hPressure⟩ :=
    exists_ordered_warmNativeUpperSparsePressureBound_of_auxiliary v ρ T hρ hρ₀ hθ hθ₁ hWarm hBase hζ hζ₁ hD
  refine ⟨l₀, gain, hl₀, hl₁, hGain, ?_⟩
  intro hAux
  have hTail := eventually_roundedWarmJointVisitorCap_of_sparsePressure v ρ T hρ hρ₀ hθ hθ₁ hWarm
    hBase ζ hGain hMass hp hp₁ (hPressure hAux)
  filter_upwards [hTail] with nominal hn
  filter_upwards [hn] with i hi
  filter_upwards [hi] with box hb
  intro b w τ K mesh m R n L V hV hValid α center hCenter
  exact measure_warmTransportWitnessVisitorFail_le_of_mesh b w τ α V hValid R ⌊R ^ 10⌋₊ center
    hCenter (hb mesh V hV hValid α)

end
end BoseEinstein
