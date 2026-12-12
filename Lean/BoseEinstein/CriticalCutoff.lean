import BoseEinstein.IdealAnnulusUniformUpper

/-!
# The condensate law when the ideal fraction tends to zero

The uniform low-momentum upper bound determines the full cutoff error
in the critical window and above the ideal temperature.
-/

namespace BoseEinstein

open Filter
open scoped Topology

noncomputable section

/-- The uniform upper-tail bound determines the cutoff error whenever
the ideal fraction is sufficiently small. -/
theorem eventually_canonical_cutoffLimitError_le_of_idealFraction_small (v : Interaction)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T : Temperature, idealFraction ρ T ≤ ε / 3 →
      cutoffLimitError (canonicalOccupationLaw v) ρ T ≤ ε := by
  have hUpper := canonical_lowMomentumUpperEstimate v (ε / 3) (by positivity)
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)), hUpper] with ρ hρ hT
  intro T hSmall
  let law := canonicalOccupationLaw v
  have hρ₀ : 0 ≤ ρ := le_of_lt hρ
  obtain ⟨κ, hκ⟩ := hT T
  refine (cutoffLimitError_le law hρ₀ T κ).trans
    (thermodynamicError_le_of_eventually law hρ₀ T κ.val ?_)
  filter_upwards [hκ] with b hTail
  have hMean := meanFraction_nonneg law b T 0
  have hError := meanSquareError_le_of_tails law hρ₀ b T κ.property.le
  linarith

/-- Along every dilute sequence whose ideal fraction tends to zero,
the spectral cutoff error tends to zero. -/
theorem tendsto_canonical_cutoffLimitError_of_idealFraction_zeroLimit {ι : Type*} {l : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (T : ι → Temperature)
    (hρ : Tendsto ρ l (𝓝[>] (0 : ℝ)))
    (hFrac : Tendsto (fun i ↦ idealFraction (ρ i) (T i)) l (𝓝 0)) :
    Tendsto (fun i ↦ cutoffLimitError (canonicalOccupationLaw v) (ρ i) (T i)) l (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro x hx
    filter_upwards [hρ.eventually self_mem_nhdsWithin] with i hi
    exact hx.trans_le (cutoffLimitError_nonneg _ (le_of_lt (show 0 < ρ i from hi)) (T i))
  · intro ε hε
    have hTail := hρ.eventually
      (eventually_canonical_cutoffLimitError_le_of_idealFraction_small v (half_pos hε))
    have hSmall := (tendsto_order.1 hFrac).2 (ε / 2 / 3) (by positivity)
    filter_upwards [hTail, hSmall] with i hi hFi
    exact (hi (T i) hFi.le).trans_lt (half_lt_self hε)

/-- This covers the ideal temperature itself and all warmer temperatures,
uniformly in the dilute limit. -/
theorem eventually_canonical_cutoffLimitError_le_at_or_above_ideal (v : Interaction) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T : Temperature, idealTemperature ρ ≤ T.val →
      cutoffLimitError (canonicalOccupationLaw v) ρ T ≤ ε := by
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)),
    eventually_canonical_cutoffLimitError_le_of_idealFraction_small v hε] with ρ hρ hTail
  intro T hT
  have hFrac : idealFraction ρ T = 0 := by
    unfold idealFraction
    refine max_eq_right (sub_nonpos.mpr ?_)
    apply Real.one_le_rpow _ (by norm_num)
    exact (le_div_iff₀ (idealTemperature_pos hρ)).2 (by simpa only [one_mul] using hT)
  exact hTail T (by rw [hFrac]; positivity)

end
end BoseEinstein
