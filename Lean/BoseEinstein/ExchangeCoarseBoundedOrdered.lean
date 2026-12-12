import BoseEinstein.ExchangeCoarseOrderedAuxiliary
import BoseEinstein.ExchangeFillingManyChartIdealAuxiliaryCap

/-! Bounded upper exchange in the original order of limits. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OAI.HardSphere
open scoped Classical BigOperators Topology
noncomputable section

/-- The separated bounded exchange uses an upper screen longer than the
physical potential range and keeps the actual bounded potential in the grid test. -/
def BoundedUpperCoarseOneColor (R βstar D : ℝ) : Prop :=
  ∀ {b : Box} {v : BoundedRepulsion} (s : SectorSpectralTrial b (.bounded v)),
    0 < b.particles → ∀ (M : SideLength) {p n : ℕ} [NeZero p] (hn : 0 < n)
    {K r : ℝ}, 1 ≤ K → 5 * K ≤ b.side.val → M.val = 24 * K → torusMeshWidth b.side p ≤ 2 * K →
    ∀ (cells : Finset (Child p)), cells.Nonempty →
    (∀ i ∈ cells, ∀ j ∈ cells, i ≠ j → Disjoint (exchangeCoarseAuxiliaryBox b.side i K) (exchangeCoarseAuxiliaryBox b.side j K)) →
    let u := v.scatteringLength
    0 < r → 6 * r < b.side.val → 6 * r < M.val → 3 * r ≤ K / 16 → v.range ≤ 2 * r → r ≤ R * u →
    u ≤ 1 → u * K ^ 3 = K → ∀ {β : ℝ} (hβ : 0 < β), βstar ≤ β → u ≤ β →
    ∀ {ref nref slope μ E : ℝ}, (b.particles : ℝ) ≤ nref → slope + u ^ 2 ≤ μ → 0 ≤ E → |slope| ≤ 5 * u →
    (∀ k : ℕ, 0 < interactionPartitionFunction ⟨k, b.side⟩ (.bounded v)
        ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩ →
      ref + slope * ((k : ℝ) - nref) - u ^ 2 * |(k : ℝ) - nref| ≤
        rescaledKineticCoefficient * canonicalFreeEnergy ⟨k, b.side⟩ (.bounded v)
          ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩) →
    rescaledKineticCoefficient * s.energy - s.entropy / β - ref + μ * (nref - b.particles) ≤ rescaledKineticCoefficient * E →
    let base : Fin 3 → ℝ := fun _ ↦ (M.val - torusMeshWidth b.side p) / 2
    let l := torusMeshWidth b.side (p * n)
    ∃ aux : Child p → FockSpectralTrial M (.bounded v),
      (∀ i ∈ cells, Summable (aux i).weightedSectorEnergy) ∧
      (∑ i ∈ exchangeCoarseMeshRefinement hn cells, ∫ X, (localMultipleCount (torusMeshCell b.side i) X : ℝ) ∂s.exchangePositionMeasure) =
        ∑ i ∈ cells, (aux i).localGridMultipleCountMean base l (localSubdivisionFinset n) ∧
      (∑ i ∈ cells, ((aux i).localGridPairEnergyMean base l (localSubdivisionFinset n) + (aux i).massiveReferenceDefect β u)) ≤
        D * (E + (cells.card : ℝ) * K + u * ∫ X, (localNumber (exchangeCoarseMeshEnlarged b.side cells K) X : ℝ) ∂s.exchangePositionMeasure)

set_option maxHeartbeats 3900000 in
/-- A uniform separated bounded exchange gives the original coarse
auxiliary in both subcritical regimes, with the same physical sector. -/
theorem exists_eventually_boundedCoarseExchangeAuxiliary_of_oneColor
    (a : BoundedRepulsion) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hTemp : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {R : ℝ} (hR : 1 ≤ R) (hRange : a.range ≤ R * a.scatteringLength)
    (hExchange : ∀ βstar > (0 : ℝ), ∃ D ≥ (0 : ℝ), BoundedUpperCoarseOneColor R βstar D) :
    ∃ D ≥ (0 : ℝ), ∀ l₀ ∈ Ioc (0 : ℝ) 1, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      let w := (Interaction.bounded a).densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let K := densityDilationHealingLength (.bounded a) (hρ i)
      let μ := 108 / rescaledKineticCoefficient * w.scatteringLength
      CanonicalCoarseExchangeAuxiliary D l₀ b w τ K μ := by
  refine exists_eventually_canonicalCoarseExchangeAuxiliary_of_separated
    (.bounded a) ρ T hρ hρ₀ hθ hTemp (sideFactor := 5) (by norm_num) ?_
  intro βstar hβstar
  obtain ⟨D, hD, hOne⟩ := hExchange βstar hβstar
  refine ⟨D, hD, ?_⟩
  intro l₀ _
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  refine ⟨(64 * R)⁻¹, inv_pos.mpr (mul_pos (by norm_num) hR₀), ?_⟩
  intro i b w τ u K β slope μ hK hFloor huβ hu₁ huSmall _ huK hSlope hMu hSide hSupport
  let a' := a.canonicalDilation (densityDilationScale (hρ i))
    (canonicalKineticDilationAmplitude (densityDilationScale (hρ i)))
  have hw : w = .bounded a' := rfl
  have hu : 0 < u := w.scatteringLength_pos
  let r := R * u
  have hr : 0 < r := mul_pos hR₀ hu
  have hSmall : r ≤ 1 / 64 := by
    rw [← one_div] at huSmall
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 64) hR₀)).mp huSmall
    dsimp only [r]
    nlinarith only [h]
  have ha' : a'.range ≤ 2 * r := by
    have h := mul_le_mul_of_nonneg_left hRange (densityDilationScale (hρ i)).property.le
    have hx : a'.range ≤ R * u := by
      change confinementRange (.bounded a') ≤ R * w.scatteringLength
      rw [← hw, show w = (Interaction.bounded a).densityDilation (hρ i) from rfl, confinementRange_densityDilation,
        Interaction.densityDilation, Interaction.scatteringLength_canonicalKineticDilation]
      simpa only [confinementRange, Interaction.scatteringLength, mul_left_comm] using h
    exact hx.trans (by dsimp only [r]; linarith only [hr])
  let M := coldExchangeAuxiliarySide K (zero_lt_one.trans_le hK)
  have hM : M.val = 24 * K := rfl
  have hrL : 6 * r < b.side.val := by linarith only [hSmall, hK, hSide]
  have hrM : 6 * r < M.val := by linarith only [hSmall, hK, hM]
  have hrSmall : 3 * r ≤ K / 16 := by linarith only [hSmall, hK]
  have hc := rescaledKineticCoefficient_pos
  have hβ : 0 < β := div_pos (inv_pos.mpr τ.property) hc
  have hT : (⟨(β * rescaledKineticCoefficient)⁻¹,
      inv_pos.mpr (mul_pos hβ hc)⟩ : Temperature) = τ := by
    apply Subtype.ext
    change ((τ.val⁻¹ / rescaledKineticCoefficient) * rescaledKineticCoefficient)⁻¹ = τ.val
    rw [div_mul_cancel₀ _ hc.ne', inv_inv]
  have hβinv : β⁻¹ = τ.val * rescaledKineticCoefficient := by
    change (τ.val⁻¹ / rescaledKineticCoefficient)⁻¹ = τ.val * rescaledKineticCoefficient
    rw [inv_div, div_inv_eq_mul, mul_comm]
  have hScaledMu : rescaledKineticCoefficient * μ = 108 * u := by
    change rescaledKineticCoefficient * (108 / rescaledKineticCoefficient * u) = 108 * u
    rw [← mul_assoc, mul_div_cancel₀ _ hc.ne']
  have hu' : a'.scatteringLength = u := congrArg Interaction.scatteringLength hw.symm
  unfold CanonicalSeparatedCoarseExchangeAuxiliary
  rw [hw]
  dsimp only
  intro p hp hLo hHi j hj U hn cells hCells hSep
  let _ : NeZero p := ⟨hp.ne'⟩
  let E := U.canonicalExchangeExcess τ μ
  have hRef (k : ℕ) (hk : 0 < interactionPartitionFunction (b.withParticles k) (.bounded a') τ) :
      rescaledKineticCoefficient * canonicalFreeEnergy b (.bounded a') τ +
        slope * ((k : ℝ) - b.particles) - u ^ 2 * |(k : ℝ) - b.particles| ≤
      rescaledKineticCoefficient * canonicalFreeEnergy (b.withParticles k) (.bounded a') τ := by
    have hk' : 0 < interactionPartitionFunction (b.withParticles k) w τ := by rwa [hw]
    simpa only [hw] using hSupport k hk'
  have hjN : (j.val : ℝ) ≤ b.particles := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hE : 0 ≤ E := by
    have hCanon := hRef j.val (U.canonicalFreeEnergy_le τ).1
    have hMu' := mul_le_mul_of_nonneg_right hMu (sub_nonneg.mpr hjN)
    rw [abs_of_nonpos (sub_nonpos.mpr hjN)] at hCanon
    apply U.canonicalExchangeExcess_nonneg τ
    apply (mul_le_mul_iff_right₀ hc).mp
    rw [mul_sub, ← mul_assoc, hScaledMu]
    nlinarith only [hMu', hCanon]
  have hExcess :
      rescaledKineticCoefficient * U.energy - U.entropy / β -
        rescaledKineticCoefficient * canonicalFreeEnergy b (.bounded a') τ +
          (108 * u) * ((b.particles : ℝ) - j.val) = rescaledKineticCoefficient * E := by
    unfold E SectorSpectralTrial.canonicalExchangeExcess
    rw [div_eq_mul_inv, hβinv]
    nlinarith only [congrArg (fun x : ℝ ↦ x * ((b.particles : ℝ) - j.val)) hScaledMu]
  have h := hOne U hj M hn hK hSide.le hM hHi cells hCells hSep
    hr hrL hrM hrSmall ha' (by rw [hu']) (hu' ▸ hu₁) (hu' ▸ huK) hβ hFloor (hu' ▸ huβ)
    (ref := rescaledKineticCoefficient * canonicalFreeEnergy b (.bounded a') τ)
    (nref := b.particles) (slope := slope) (μ := 108 * u) (E := E)
    hjN (hu' ▸ hMu) hE (hu' ▸ hSlope)
    (fun k hk ↦ by rw [hT] at hk ⊢; simpa only [hu'] using hRef k hk) hExcess.le
  simpa only [Interaction.scatteringLength, hu', E, M, β] using h

end
end BoseEinstein
