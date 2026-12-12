import BoseEinstein.WarmQuarterOccupancyFromNativeAuxiliary

/-! # A physical coarse exchange supplies both field signs -/

namespace BoseEinstein

open Filter Set GoodSiteRouting GoodSiteWitness OAI.HardSphere
open scoped Topology

noncomputable section

/-- The canonical excess of the actual fixed-sector exchange input,
in the original free-energy units. -/
def SectorSpectralTrial.canonicalExchangeExcess {b : Box} {v : Interaction}
    {j : ℕ} (U : SectorSpectralTrial (b.withParticles j) v) (T : Temperature) (μ : ℝ) : ℝ :=
  U.energy - T.val * U.entropy - canonicalFreeEnergy b v T + μ * ((b.particles : ℝ) - j)

/-- The physical auxiliary trials of every occupied input sector on
one common mesh, evaluated at its exact canonical excess. -/
def CanonicalCoarseExchangeAuxiliary (D l₀ : ℝ) (b : Box) (v : Interaction)
    (T : Temperature) (K μ : ℝ) : Prop :=
  let H := coldExchangeAuxiliarySide (max 1 K) (zero_lt_one.trans_le (le_max_left 1 K))
  let β := T.val⁻¹ / rescaledKineticCoefficient
  ∃ m : ℕ, 0 < m ∧ K ≤ torusMeshWidth b.side m ∧ torusMeshWidth b.side m ≤ 2 * K ∧
    match v with
    | .hardSphere a =>
      ∀ (j : Fin (b.particles + 1)), 0 < j.val →
        ∀ (U : SectorSpectralTrial (b.withParticles j) (.hardSphere a)),
          HardSphereCoarseComparisonAuxiliary U H β K l₀ D (U.canonicalExchangeExcess T μ) m a.property
    | .bounded a =>
      ∀ (j : Fin (b.particles + 1)), 0 < j.val →
        ∀ (U : SectorSpectralTrial (b.withParticles j) (.bounded a)),
          BoundedQuarterCoarseAuxiliary U H β K l₀ D (U.canonicalExchangeExcess T μ) m
            (Interaction.bounded a).scatteringLength

/-- The physical supporting line makes the exact exchange excess
nonnegative on the input sector. -/
theorem SectorSpectralTrial.canonicalExchangeExcess_nonneg {b : Box} {v : Interaction}
    {j : ℕ} (U : SectorSpectralTrial (b.withParticles j) v) (T : Temperature) {μ : ℝ}
    (hSupport : canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j) ≤ canonicalFreeEnergy (b.withParticles j) v T) :
    0 ≤ U.canonicalExchangeExcess T μ := by
  unfold SectorSpectralTrial.canonicalExchangeExcess
  linarith only [hSupport, (U.canonicalFreeEnergy_le T).2.2]

set_option maxHeartbeats 1500000 in
/-- One physical mesh supplies both native auxiliary requirements
at each actual tilted excess. -/
theorem CanonicalCoarseExchangeAuxiliary.nativeFields {D l₀ : ℝ} {b : Box} {v : Interaction}
    {T : Temperature} {K μ : ℝ} (h : CanonicalCoarseExchangeAuxiliary D l₀ b v T K μ)
    (gain : ℝ) {m : ℕ} (S : Finset (Child m)) :
    ColdRoundedWitnessNativeAuxiliary D l₀ gain b v T K μ S ∧
      WarmRoundedQuarterNativeAuxiliary D l₀ gain b v T K μ S := by
  obtain ⟨grid, hGrid, hLo, hHi, hExchange⟩ := h
  constructor
  · intro _
    refine ⟨grid, hGrid, hLo, hHi, ?_⟩
    cases v <;> intro j U hj hE <;> rw [hE] <;> exact hExchange j hj U
  · refine ⟨grid, hGrid, hLo, hHi, ?_⟩
    cases v <;> intro j U hj hE <;> rw [hE] <;> exact hExchange j hj U

/-- Uniform coarse exchange in the dilute and thermodynamic limits
applies to all rounded witnesses for both signs. -/
theorem eventually_nativeRoundedFields_of_coarseExchange
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (base : ℕ) (ζ : ℝ) {D l₀ : ℝ}
    (h : ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      let w := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let K := densityDilationHealingLength v (hρ i)
      let μ := 108 / rescaledKineticCoefficient * w.scatteringLength
      CanonicalCoarseExchangeAuxiliary D l₀ b w τ K μ)
    (gain : ℝ) (coarseMultiplier : ℝ := 4) :
    EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ K μ _ S ↦ ColdRoundedWitnessNativeAuxiliary D l₀ gain b w τ K μ S ∧
        WarmRoundedQuarterNativeAuxiliary D l₀ gain b w τ K μ S) coarseMultiplier := by
  unfold EventuallyColdRoundedWitnesses
  apply Eventually.of_forall
  intro nominal
  filter_upwards [h] with i hi
  filter_upwards [hi] with box hBox
  intro b w τ K μ mesh m r n L V hV hValid
  exact hBox.nativeFields gain (subperiodWitnessSites V hValid)

/-- Weaken the result on each original rounded witness without changing
any of the three ordered limits. -/
theorem EventuallyColdRoundedWitnesses.mono
    {v : Interaction} {ρ : ℕ → ℝ} {T : ℕ → Temperature} {hρ : ∀ i, 0 < ρ i}
    {base : ℕ} {ζ coarseMultiplier : ℝ}
    {P Q : (b : Box) → Interaction → Temperature → ℝ → ℝ → {m : ℕ} → Finset (Child m) → Prop}
    (h : EventuallyColdRoundedWitnesses v ρ T hρ base ζ P coarseMultiplier)
    (hPQ : ∀ b w τ K μ {m} (S : Finset (Child m)), P b w τ K μ S → Q b w τ K μ S) :
    EventuallyColdRoundedWitnesses v ρ T hρ base ζ Q coarseMultiplier := by
  unfold EventuallyColdRoundedWitnesses at h ⊢
  filter_upwards [h] with nominal hNominal
  filter_upwards [hNominal] with i hi
  filter_upwards [hi] with box hBox
  intro b w τ K μ mesh m R n L V hV hValid
  exact hPQ b w τ K μ (subperiodWitnessSites V hValid) (hBox mesh V hV hValid)

end
end BoseEinstein
