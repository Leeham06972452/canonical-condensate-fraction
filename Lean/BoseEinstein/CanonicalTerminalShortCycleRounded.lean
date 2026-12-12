import BoseEinstein.CanonicalTerminalShortCyclePressure
import BoseEinstein.MarkedSegmentCutBuffers

/-! # Physical short-cycle density at a varying rounded cutoff -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

private theorem canonicalTerminalShortCount_mono (b : Box) (A : Set (Torus b.side))
    (p : CanonicalLoopSample b) {P Q : ℕ} (hPQ : P ≤ Q) :
    canonicalTerminalCount b A (fun j ↦ {σ | (Finset.univ.filter (σ.SameCycle j)).card ≤ P}) p ≤
      canonicalTerminalCount b A (fun j ↦ {σ | (Finset.univ.filter (σ.SameCycle j)).card ≤ Q}) p := by
  classical
  rw [canonicalTerminalCount_shortCycle_eq_card, canonicalTerminalCount_shortCycle_eq_card]
  exact_mod_cast Finset.card_le_card (show terminalShortCycleLabels p.1
      (Finset.univ.filter fun j ↦ canonicalPhaseZeroPosition b j p ∈ A) P ⊆
    terminalShortCycleLabels p.1 (Finset.univ.filter fun j ↦ canonicalPhaseZeroPosition b j p ∈ A) Q from by
      intro j hj
      rw [terminalShortCycleLabels, Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, hj.2.trans hPQ⟩)

/-- The normalized error at any intermediate cutoff is controlled by the
errors at its two bounding cutoffs. -/
theorem canonicalTerminalShortDensityError_le_of_cutoff_bounds (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (ρ thermal : ℝ) (hρ : 0 ≤ ρ)
    {lower P upper : ℕ} (hl : lower ≤ P) (hu : P ≤ upper) :
    canonicalTerminalShortDensityError b v T A P ρ thermal ≤
      canonicalTerminalShortDensityError b v T A lower ρ thermal +
        canonicalTerminalShortDensityError b v T A upper ρ thermal := by
  let μ := canonicalLoopMeasure b v T
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let V := ρ * (volume : Measure (Torus b.side)).real A
  have hV : 0 ≤ V := mul_nonneg hρ ENNReal.toReal_nonneg
  let X (k : ℕ) (p : CanonicalLoopSample b) :=
    canonicalTerminalCount b A (fun j ↦ {σ | (Finset.univ.filter (σ.SameCycle j)).card ≤ k}) p / V - thermal
  have hIntegrable (k : ℕ) : Integrable (fun p ↦ |X k p|) μ :=
    (((canonicalTerminalCount_integrable b A hA _ μ).div_const V).sub (integrable_const _)).abs
  change (∫ p, |X P p| ∂μ) ≤ (∫ p, |X lower p| ∂μ) + ∫ p, |X upper p| ∂μ
  rw [← integral_add (hIntegrable lower) (hIntegrable upper)]
  apply integral_mono (hIntegrable P) ((hIntegrable lower).add (hIntegrable upper))
  intro p
  have hLower : X lower p ≤ X P p :=
    sub_le_sub_right (div_le_div_of_nonneg_right (canonicalTerminalShortCount_mono b A p hl) hV) thermal
  have hUpper : X P p ≤ X upper p :=
    sub_le_sub_right (div_le_div_of_nonneg_right (canonicalTerminalShortCount_mono b A p hu) hV) thermal
  change |X P p| ≤ |X lower p| + |X upper p|
  exact abs_le.mpr ⟨by linarith only [neg_abs_le (X lower p), abs_nonneg (X upper p), hLower],
    by linarith only [le_abs_self (X upper p), abs_nonneg (X lower p), hUpper]⟩

set_option maxHeartbeats 1600000 in
/-- The short-cycle density converges when the cutoff depends on the
actual box and dilute parameter, subject to deterministic bounds at
each nominal scale. -/
theorem eventually_canonicalTerminalShortDensityError_thermal_of_cutoff_bounds
    {ι σ : Type*} {dilute : Filter ι} {large : Filter σ}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ u, 0 < ρ u) (hρ₀ : Tendsto ρ dilute (𝓝 0))
    (T : ι → Temperature) (μ : ι → ℝ)
    (m n : σ → ι → Box → ℕ) (hm : ∀ s u b, 0 < m s u b) (hn : ∀ s u b, 0 < n s u b)
    (site : ∀ s u b, Fin 3 → Fin (m s u b)) (cell : ∀ s u b, Fin 3 → Fin (n s u b))
    (w : σ → ι → Box → ℝ) (hw : ∀ s u b, 0 ≤ w s u b) (hw₁ : ∀ s u b, w s u b < 1 / 2)
    (P : σ → ι → Box → ℕ) (lower upper : σ → ℕ) (width : σ → ℝ) (hWidth : ∀ s, 0 < width s) {β : ℝ} (hβ : 0 < β)
    (hThermal : zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) ≤ 1)
    (hCube : ∀ s, ∀ᶠ p : ι × Box in volumeThenDilute dilute ρ,
      width s ≤ torusTerminalCubeWidth p.2.side (m s p.1 p.2)
        (n s p.1 p.2) (w s p.1 p.2) / densityLength (ρ p.1))
    (hLower : Tendsto lower large atTop)
    (hUpper : Tendsto upper large atTop)
    (hLowerRatio : Tendsto (fun s ↦ (lower s : ℝ) / (width s) ^ 3) large (𝓝 0))
    (hUpperRatio : Tendsto (fun s ↦ (upper s : ℝ) / (width s) ^ 3) large (𝓝 0))
    (hBounds : ∀ s, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u), lower s ≤ P s u b ∧ P s u b ≤ upper s)
    (hTemp : Tendsto (fun u ↦ scaledInverseTemperature (ρ u) (T u)) dilute (𝓝 β))
    (hRate : Tendsto (fun u ↦ (T u).val⁻¹ * μ u) dilute (𝓝 0))
    (hSupport : ∀ M : ℕ, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u), ∀ k ≤ min b.particles (2 * M),
      canonicalFreeEnergy b v (T u) - μ u * k ≤ canonicalFreeEnergy (b.withParticles (b.particles - k)) v (T u)) :
    let thermal := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
    ∀ ε > (0 : ℝ), ∀ᶠ s in large, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u),
      canonicalTerminalShortDensityError b v (T u)
        (torusTerminalCube b.side (site s u b) (w s u b) (cell s u b)) (P s u b) (ρ u) thermal < ε := by
  intro thermal ε hε
  have hLow := eventually_canonicalTerminalShortDensityError_thermal_of_width_lower v ρ hρ hρ₀ T μ
    m n hm hn site cell w hw hw₁ lower width hWidth hβ hThermal hCube hLower hLowerRatio hTemp hRate hSupport
    (ε / 2) (half_pos hε)
  have hHigh := eventually_canonicalTerminalShortDensityError_thermal_of_width_lower v ρ hρ hρ₀ T μ
    m n hm hn site cell w hw hw₁ upper width hWidth hβ hThermal hCube hUpper hUpperRatio hTemp hRate hSupport
    (ε / 2) (half_pos hε)
  have hZ := eventually_positive_canonicalPartition_of_finiteThermalPressure v ρ hρ hρ₀ T hβ hTemp hThermal
  filter_upwards [hLow, hHigh] with s hLs hHs
  filter_upwards [hLs, hHs, hBounds s, hZ] with u hLu hHu hBu hZu
  filter_upwards [hLu, hHu, hBu, hZu] with b hLb hHb hBb hZb
  exact (canonicalTerminalShortDensityError_le_of_cutoff_bounds b v (T u) hZb
    (measurableSet_torusTerminalCube _ _ _ _) (ρ u) thermal (hρ u).le hBb.1 hBb.2).trans_lt
    (by linarith only [hLb, hHb])

private theorem tendsto_terminalOddCutoff {σ : Type*} {large : Filter σ} {R : σ → ℝ}
    (hR : Tendsto R large atTop) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s ↦ MarkedSegment.halfPieces ⌊a * (R s) ^ 2⌋₊) large atTop := by
  have hQuadratic : Tendsto (fun s ↦ a * (R s) ^ 2) large atTop :=
    (((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hR)).const_mul_atTop ha
  refine tendsto_atTop.2 fun n ↦ ?_
  filter_upwards [tendsto_atTop.1 hQuadratic (n : ℝ)] with s hs
  have h := Nat.le_floor hs
  unfold MarkedSegment.halfPieces
  omega

private theorem tendsto_terminalOddCutoff_div_cubeVolume {σ : Type*} {large : Filter σ} {R : σ → ℝ}
    (hR : Tendsto R large atTop) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun s ↦ (MarkedSegment.halfPieces ⌊a * (R s) ^ 2⌋₊ : ℝ) / (c * R s) ^ 3) large (𝓝 0) := by
  refine tendsto_terminalShortCutoff_div_cubeVolume
    (fun s ↦ MarkedSegment.halfPieces ⌊a * (R s) ^ 2⌋₊) R (fun s ↦ c * R s)
    hc (show 0 ≤ 2 * a + 1 by positivity) hR ?_ (Eventually.of_forall fun _ ↦ le_rfl)
  filter_upwards [tendsto_atTop.1 hR (1 : ℝ)] with s hs
  have hFloor := Nat.floor_le (show 0 ≤ a * (R s) ^ 2 by positivity)
  have hSquare : 1 ≤ (R s) ^ 2 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hs 2
  simp only [MarkedSegment.halfPieces, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  nlinarith only [hFloor, hSquare]

set_option maxHeartbeats 1600000 in
/-- The physical count uses the same odd rounded cutoff as the
whole-period marked segment. The cube and segment rounding may both
vary along the thermodynamic and dilute limits. -/
theorem eventually_canonicalTerminalShortDensityError_wholePeriod_thermal
    {ι σ : Type*} {dilute : Filter ι} {large : Filter σ}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ u, 0 < ρ u) (hρ₀ : Tendsto ρ dilute (𝓝 0))
    (T : ι → Temperature) (μ : ι → ℝ)
    (m n : σ → ι → Box → ℕ) (hm : ∀ s u b, 0 < m s u b) (hn : ∀ s u b, 0 < n s u b)
    (site : ∀ s u b, Fin 3 → Fin (m s u b)) (cell : ∀ s u b, Fin 3 → Fin (n s u b))
    (w : σ → ι → Box → ℝ) (hw : ∀ s u b, 0 ≤ w s u b) (hw₁ : ∀ s u b, w s u b < 1 / 2)
    (R : σ → ℝ) (r : σ → ι → Box → ℝ) (hR₀ : ∀ s, 0 < R s) (hR : Tendsto R large atTop)
    {β t₀ c B : ℝ} (hβ : 0 < β) (ht₀ : 0 < t₀) (hc : 0 < c) (hB : 0 < B)
    (hThermal : zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) ≤ 1)
    (hCube : ∀ s, ∀ᶠ p : ι × Box in volumeThenDilute dilute ρ,
      c * R s ≤ torusTerminalCubeWidth p.2.side (m s p.1 p.2)
        (n s p.1 p.2) (w s p.1 p.2) / densityLength (ρ p.1))
    (hRounded : ∀ s, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u),
      R s ≤ r s u b ∧ r s u b ≤ B * R s)
    (hTemp : Tendsto (fun u ↦ scaledInverseTemperature (ρ u) (T u)) dilute (𝓝 β))
    (hRate : Tendsto (fun u ↦ (T u).val⁻¹ * μ u) dilute (𝓝 0))
    (hSupport : ∀ M : ℕ, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u), ∀ k ≤ min b.particles (2 * M),
      canonicalFreeEnergy b v (T u) - μ u * k ≤ canonicalFreeEnergy (b.withParticles (b.particles - k)) v (T u)) :
    let thermal := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
    ∀ ε > (0 : ℝ), ∀ᶠ s in large, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u),
      canonicalTerminalShortDensityError b v (T u)
        (torusTerminalCube b.side (site s u b) (w s u b) (cell s u b))
        (MarkedSegment.halfPieces ⌊t₀ * (r s u b) ^ 2 / scaledInverseTemperature (ρ u) (T u)⌋₊)
        (ρ u) thermal < ε := by
  let lower (s : σ) := MarkedSegment.halfPieces ⌊(t₀ / (2 * β)) * (R s) ^ 2⌋₊
  let upper (s : σ) := MarkedSegment.halfPieces ⌊(t₀ * B ^ 2 / (β / 2)) * (R s) ^ 2⌋₊
  have hl : 0 < t₀ / (2 * β) := by positivity
  have hu : 0 < t₀ * B ^ 2 / (β / 2) := by positivity
  refine eventually_canonicalTerminalShortDensityError_thermal_of_cutoff_bounds v ρ hρ hρ₀ T μ
    m n hm hn site cell w hw hw₁ _ lower upper (fun s ↦ c * R s) (fun s ↦ mul_pos hc (hR₀ s)) hβ
    hThermal hCube (tendsto_terminalOddCutoff hR hl) (tendsto_terminalOddCutoff hR hu)
    (tendsto_terminalOddCutoff_div_cubeVolume hR hl hc) (tendsto_terminalOddCutoff_div_cubeVolume hR hu hc)
    ?_ hTemp hRate hSupport
  intro s
  have hTempLower := (tendsto_order.1 hTemp).1 (β / 2) (half_lt_self hβ)
  have hTempUpper := (tendsto_order.1 hTemp).2 (2 * β) (by linarith)
  filter_upwards [hTempLower, hTempUpper, hRounded s] with u hTl hTu hu
  filter_upwards [hu] with b hb
  have hLoSquare := pow_le_pow_left₀ (hR₀ s).le hb.1 2
  have hHiSquare := pow_le_pow_left₀ ((hR₀ s).le.trans hb.1) hb.2 2
  have hlo : (t₀ / (2 * β)) * (R s) ^ 2 ≤ t₀ * (r s u b) ^ 2 / scaledInverseTemperature (ρ u) (T u) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hLoSquare ht₀.le)
      ((half_pos hβ).trans hTl) hTu.le
  have hhi : t₀ * (r s u b) ^ 2 / scaledInverseTemperature (ρ u) (T u) ≤
      (t₀ * B ^ 2 / (β / 2)) * (R s) ^ 2 := by
    rw [div_mul_eq_mul_div, show t₀ * B ^ 2 * (R s) ^ 2 = t₀ * (B * R s) ^ 2 by ring]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hHiSquare ht₀.le) (half_pos hβ) hTl.le
  have hl' := Nat.floor_mono hlo
  have hu' := Nat.floor_mono hhi
  exact ⟨by dsimp [lower, MarkedSegment.halfPieces]; omega,
    by dsimp [upper, MarkedSegment.halfPieces]; omega⟩

end
end BoseEinstein
