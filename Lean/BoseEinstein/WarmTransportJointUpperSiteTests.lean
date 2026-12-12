import BoseEinstein.WarmTransportIrregularSparseCut

/-! Joint warm upper site tests on one common physical auxiliary input. -/

namespace BoseEinstein

open Filter Set MeasureTheory OAI.HardSphere GoodSiteRouting GoodSiteWitness
open scoped Topology ENNReal

noncomputable section

/-- The same native auxiliary exchange supplies the joint upper warm site
tests for visitor overload, irregular visitors, and phase close pairs. -/
theorem exists_ordered_warmSparseCutBound_and_allUpperTests_of_nativeAuxiliary
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ D : ℝ}
    (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hD : 0 ≤ D) {p : ℝ≥0∞} (hp : 0 < p) (hp₁ : p ≤ 1) (coarseMultiplier : ℝ := 4) :
    ∃ l₀ gain mass cut : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < gain ∧ 0 ≤ mass ∧ 0 < cut ∧
      (EventuallyColdRoundedWitnesses v ρ T hρ base ζ (ColdRoundedWitnessNativeAuxiliary D l₀ gain) coarseMultiplier →
        EventuallyColdRoundedWitnesses v ρ T hρ base ζ (fun b w τ _ μ m S ↦
          let R := torusMeshWidth b.side m
          WarmRoundedWitnessSparseCutBound gain mass cut b w τ μ S ∧
          warmTransportMeshPhaseTail b w τ S (w.scatteringLength ^ (1 / 16 : ℝ)) p ∧
          ∀ α : Icc (0 : ℝ) 1,
            canonicalMarkedLoopMeasure b w τ α
              {ω | ∀ i ∈ S, WarmTransportHalfVisitorFail b τ R ⌊R ^ 10⌋₊ (torusMeshCenter b.side i) ω.1} ≤ p ^ S.card ∧
            canonicalMarkedLoopMeasure b w τ α
              {ω | ∀ i ∈ S, WarmTransportHalfRegularFail b τ R w.scatteringLength
                (torusMeshCenter b.side i) ω.1} ≤ p ^ S.card) coarseMultiplier) := by
  obtain ⟨l₀, gain, mass, cut, hl₀, hl₁, hGain, hMass, hCut, hBound⟩ :=
    exists_ordered_warmSparseCutBound_and_jointTests_of_nativeAuxiliary v ρ T hρ hρ₀ hθ hθ₁ hWarm
      hBase hζ hζ₁ hD hp hp₁ coarseMultiplier
  refine ⟨l₀, gain, mass, cut, hl₀, hl₁, hGain, hMass, hCut, ?_⟩
  intro hAux
  have hTests := hBound hAux
  have hSparse : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ μ _ S ↦ WarmRoundedWitnessSparseCutBound gain mass cut b w τ μ S) coarseMultiplier := by
    unfold EventuallyColdRoundedWitnesses at hTests ⊢
    filter_upwards [hTests] with nominal hn
    filter_upwards [hn] with i hi
    filter_upwards [hi] with box hb
    intro b w τ K μ mesh m R n L V hV hValid
    exact (hb mesh V hV hValid).1
  have hIrreg := eventually_roundedWarmJointIrregular_of_sparseCut v ρ T hρ hρ₀ hθ hθ₁ hWarm
    hBase ζ hMass hCut hp hp₁ hSparse
  unfold EventuallyColdRoundedWitnesses at hTests hIrreg ⊢
  filter_upwards [hTests, hIrreg] with nominal hnTests hnIrreg
  filter_upwards [hnTests, hnIrreg] with i hiTests hiIrreg
  filter_upwards [hiTests, hiIrreg] with box hbTests hbIrreg
  intro b w τ K μ mesh m R n L V hV hValid
  have h := hbTests mesh V hV hValid
  exact ⟨h.1, h.2.1, fun α ↦ ⟨h.2.2 α, hbIrreg mesh V hV hValid α⟩⟩

/-- Read the same irregular-visitor test using the witness positions
consumed by the canonical certified count. -/
theorem measure_warmTransportWitnessRegularFail_le_of_mesh
    (b : Box) (v : Interaction) (T : Temperature) (α : Icc (0 : ℝ) 1)
    {m : ℕ} (V : Finset GoodSiteWitness.Position) (hValid : ∀ w ∈ V, ∀ j, w j < m)
    (R u : ℝ) (center : GoodSiteWitness.Position → Torus b.side)
    (hCenter : ∀ w (hw : w ∈ V), center w = torusMeshCenter b.side (fun j ↦ ⟨w j, hValid w hw j⟩))
    {p : ℝ≥0∞}
    (hMesh : canonicalMarkedLoopMeasure b v T α {ω | ∀ i ∈ subperiodWitnessSites V hValid,
      WarmTransportHalfRegularFail b T R u (torusMeshCenter b.side i) ω.1} ≤ p ^ (subperiodWitnessSites V hValid).card) :
    canonicalMarkedLoopMeasure b v T α {ω | ∀ w ∈ V,
      WarmTransportHalfRegularFail b T R u (center w) ω.1} ≤ p ^ V.card := by
  rw [← card_subperiodWitnessSites V hValid]
  refine (measure_mono ?_).trans hMesh
  intro z hz i hi
  obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hi
  exact hCenter w.val w.property ▸ hz w.val w.property

end
end BoseEinstein

