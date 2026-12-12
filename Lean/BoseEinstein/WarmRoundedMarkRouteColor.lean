import BoseEinstein.WarmRoundedCanonicalMarkShortage

/-! Rounded mark shortages as the original canonical route-test color. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting GoodSiteWitness MarkedSegment OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

/-- The manuscript's mark clock and the native heat clock give the same
integer window after kinetic rescaling. -/
theorem floor_warmNativeMarkClock_eq {ρ : ℝ} (hρ : 0 < ρ) (T : Temperature) (t₀ r : ℝ) :
    ⌊(t₀ * rescaledKineticCoefficient) * r ^ 2 / (densityDilationTemperature hρ T).val⁻¹⌋₊ =
      ⌊t₀ * r ^ 2 / scaledInverseTemperature ρ T⌋₊ := by
  change ⌊(t₀ * rescaledKineticCoefficient) * r ^ 2 /
    ((scaledInverseTemperature ρ T * rescaledKineticCoefficient)⁻¹)⁻¹⌋₊ = _
  rw [inv_inv]
  congr 1
  field_simp [rescaledKineticCoefficient_pos.ne', (scaledInverseTemperature_pos hρ T).ne']

/-- The manuscript's half-period healing cutoff is admissible for the
rounded mark windows once their maximal time is below the healing time. -/
theorem warmRoundedMarkHealingCutoff_admissible {ρ : ℝ} (hρ : 0 < ρ) (T : Temperature)
    {t₀ r ξ K : ℝ} (ht₀ : 0 < t₀)
    (hPeriod : scaledInverseTemperature ρ T ≤ t₀ * r ^ 2)
    (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 2) (hScale : 3 * t₀ * r ^ 2 ≤ ξ * K ^ 2) :
    let τ := densityDilationTemperature hρ T
    let k := ⌊t₀ * r ^ 2 / scaledInverseTemperature ρ T⌋₊
    let Q := 2 * ⌊ξ * K ^ 2 / scaledInverseTemperature ρ T⌋₊
    halfPieces k ≤ Q ∧ (Q : ℝ) * τ.val⁻¹ ≤ 4 * K ^ 2 := by
  intro τ k Q
  let c := rescaledKineticCoefficient
  let β := scaledInverseTemperature ρ T
  have hc := rescaledKineticCoefficient_pos
  have hβ := scaledInverseTemperature_pos hρ T
  have hNative : τ.val⁻¹ = β * c := inv_inv _
  have hPeriod' : τ.val⁻¹ ≤ (t₀ * c) * r ^ 2 := by
    rw [hNative, show t₀ * c * r ^ 2 = (t₀ * r ^ 2) * c by ring]
    exact mul_le_mul_of_nonneg_right hPeriod hc.le
  have hk : ⌊(t₀ * c) * r ^ 2 / τ.val⁻¹⌋₊ = k := floor_warmNativeMarkClock_eq hρ T t₀ r
  have hDuration := (wholePeriodSegmentDuration_floor_bounds τ (mul_pos ht₀ hc) hPeriod').2
  change (halfPieces ⌊(t₀ * c) * r ^ 2 / τ.val⁻¹⌋₊ : ℝ) * τ.val⁻¹ ≤ 3 * (t₀ * c) * r ^ 2 at hDuration
  rw [hk, hNative, ← mul_assoc, show 3 * (t₀ * c) * r ^ 2 = (3 * t₀ * r ^ 2) * c by ring] at hDuration
  have hWin := (le_of_mul_le_mul_right hDuration hc)
  have hClock : halfPieces k ≤ ⌊ξ * K ^ 2 / β⌋₊ := Nat.le_floor ((le_div_iff₀ hβ).mpr (hWin.trans hScale))
  refine ⟨hClock.trans ?_, warmShortProbe_healingCutoff_duration_le hρ T hξ hξ₁⟩
  change ⌊ξ * K ^ 2 / β⌋₊ ≤ 2 * ⌊ξ * K ^ 2 / β⌋₊
  omega

set_option maxHeartbeats 1200000 in
/-- The fine-cell polynomial estimate is exactly the shortage color of
the original canonical site test, with identical coordinates and quota. -/
theorem WarmRoundedCanonicalMarkShortage.measure_witnessColor
    {b : Box} {w : Interaction} {τ : Temperature} {K unmarked t₀ η : ℝ}
    {hη : η ∈ Ioc (0 : ℝ) (1 / 8)} {p : ℝ≥0∞} {m : ℕ} (hm : 0 < m)
    (V : Finset GoodSiteWitness.Position) (hValid : ∀ x ∈ V, ∀ i, x i < m)
    (h : WarmRoundedCanonicalMarkShortage unmarked t₀ η hη p b w τ K (subperiodWitnessSites V hValid))
    (reg clearance : ℝ) (cap : ℕ) (Q : ℕ) :
    let r := torusMeshWidth b.side m
    let k := ⌊t₀ * r ^ 2 / τ.val⁻¹⌋₊
    let α := warmRoundedRouteMarkRate η ⟨hη.1, hη.2.trans (by norm_num)⟩ k
    let quota := warmRoundedMarkQuota unmarked α r
    let site := warmTransportWitnessSite hm
    let center (x : GoodSiteWitness.Position) := torusMeshCenter b.side (site x)
    let region (x : GoodSiteWitness.Position) := torusTerminalCube b.side (site x) (1 / 4) (fun _ ↦ (0 : Fin 1))
    halfPieces k ≤ Q → (Q : ℝ) * τ.val⁻¹ ≤ 4 * K ^ 2 →
    canonicalMarkedLoopMeasure b w τ α {ω | ∀ x ∈ V, ω ∈
      warmTransportCanonicalSiteFailureColor b τ k r reg clearance cap Q quota (r / 8)
        center region (.inl 2) x} ≤ p ^ V.card := by
  intro r k α quota site center region hQ hClock
  have hRaw := h.2.2 Q hQ hClock
  rw [card_subperiodWitnessSites] at hRaw
  refine (measure_mono ?_).trans hRaw
  intro ω hω j hj
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hj
  have hx := hω x.val x.property
  have hSite : site x.val = fun i ↦ ⟨x.val i, hValid x.val x.property i⟩ :=
    funext fun i ↦ Fin.ext (Nat.mod_eq_of_lt (hValid x.val x.property i))
  change ((canonicalTerminalShortDiameterEligibleLabels b τ
    (torusTerminalCube b.side (site x.val) (1 / 4) (fun _ ↦ (0 : Fin 1))) Q k (r / 8) ω).card : ℝ≥0∞) <
      (quota : ℝ≥0∞) at hx
  rw [hSite] at hx
  exact hx

end
end BoseEinstein
