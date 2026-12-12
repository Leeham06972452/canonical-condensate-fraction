import BoseEinstein.ExchangeCoarseHardSphereActualOrdered
import BoseEinstein.WarmSparsePhysicalCutPressure

/-! Actual warm hard-sphere pressure tests at rounded physical cuts. -/
namespace BoseEinstein

open Filter Set MeasureTheory OAI.HardSphere GoodSiteRouting GoodSiteWitness
open scoped Topology ENNReal

/-- The actual hard-sphere exchange supplies the warm pressure, shifted
physical cut moment, joint phase separation and joint visitor upper tests. -/
theorem exists_ordered_hardSphereWarmSparseCutBound_and_jointTests
    (a : SideLength) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hTemp : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ : ℝ} (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1)
    {p : ℝ≥0∞} (hp : 0 < p) (hp₁ : p ≤ 1) :
    ∃ gain mass cut : ℝ, 0 < gain ∧ 0 ≤ mass ∧ 0 < cut ∧
      EventuallyColdRoundedWitnesses (.hardSphere a) ρ T hρ base ζ (fun b w τ _ μ m S ↦
        let r := torusMeshWidth b.side m
        WarmRoundedWitnessSparseCutBound gain mass cut b w τ μ S ∧
        warmTransportMeshPhaseTail b w τ S (w.scatteringLength ^ (1 / 16 : ℝ)) p ∧
        ∀ α : Icc (0 : ℝ) 1, canonicalMarkedLoopMeasure b w τ α
          {ω | ∀ i ∈ S, WarmTransportHalfVisitorFail b τ r ⌊r ^ 10⌋₊ (torusMeshCenter b.side i) ω.1} ≤
            p ^ S.card) := by
  obtain ⟨D, hD, hActual⟩ :=
    exists_eventually_hardSphere_nativeRoundedFields a ρ T hρ hρ₀ ⟨hθ.1.le, hθ.2⟩ hTemp base ζ
  obtain ⟨l₀, gain, mass, cut, hl₀, hl₁, hGain, hMass, hCut, hTests⟩ :=
    exists_ordered_warmSparseCutBound_and_jointTests_of_nativeAuxiliary (.hardSphere a) ρ T hρ hρ₀
      hθ.1 hθ.2 hTemp hBase hζ hζ₁ hD hp hp₁
  refine ⟨gain, mass, cut, hGain, hMass, hCut, hTests ?_⟩
  exact (hActual l₀ ⟨hl₀, hl₁.le⟩ gain).mono (fun _ _ _ _ _ {_} _ h ↦ h.1)

end BoseEinstein
