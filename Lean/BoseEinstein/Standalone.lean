import BoseEinstein.CanonicalLaw
import BoseEinstein.ZeroModeLimit
import BoseEinstein.IdealAnnulusUniformUpper

/-!
# Statements of the standalone manuscript

Theorem 1 concerns the physical canonical law in both interaction
classes. Corollary 2 also requires the normal-phase cycle bound.
-/

namespace BoseEinstein

open Filter
open scoped Topology

noncomputable section

/-- The theorem labelled Theorem 1 in the standalone proof. -/
def StandaloneTheorem1 : Prop :=
  ∀ v : Interaction, CanonicalCondensateLimit (canonicalOccupationLaw v)

/-- The fixed-density bounds and the two normalized temperature limits
in Corollary 2. -/
def StandaloneCorollary2 : Prop :=
  ∀ v : Interaction,
    let law := canonicalOccupationLaw v
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      (∀ T : Temperature, T.val ≤ (1 - ε) * idealTemperature ρ →
        0 < lowerCondensateDensity law ρ T) ∧
      (∀ T : Temperature, (1 + ε) * idealTemperature ρ ≤ T.val →
        upperCondensateDensity law ρ T = 0)) ∧
    Tendsto (fun ρ ↦ lowerCriticalTemperature law ρ / idealTemperature ρ) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ρ ↦ upperCriticalTemperature law ρ / idealTemperature ρ) (𝓝[>] 0) (𝓝 1)

/-- The checked upper-tail bound reduces the main theorem to the lower
estimate on the mean zero-mode occupation. -/
theorem standaloneTheorem1_iff_zeroModeLowerEstimate :
    StandaloneTheorem1 ↔ ∀ v : Interaction, ZeroModeLowerEstimate (canonicalOccupationLaw v) := by
  constructor
  · intro h v
    exact zeroModeLowerEstimate_of_canonicalCondensateLimit _ (h v)
  · intro h v
    exact canonicalCondensateLimit_of_estimates _ (h v) (canonical_lowMomentumUpperEstimate v)

theorem standaloneCorollary2_of_main_and_normal (hmain : StandaloneTheorem1)
    (hnormal : ∀ v : Interaction, NormalPhaseCountEstimate (canonicalOccupationLaw v)) :
    StandaloneCorollary2 := by
  intro v
  let law := canonicalOccupationLaw v
  have hlower := zeroModeLowerEstimate_of_canonicalCondensateLimit law (hmain v)
  refine ⟨?_, tendsto_criticalTemperature_ratios law hlower (hnormal v)⟩
  intro ε hε hε₁
  exact (lowerCondensateDensity_pos_below_ideal law hlower hε hε₁).and
    (upperCondensateDensity_eq_zero_above_ideal law (hnormal v) hε)

/-- The verified normal-phase estimate reduces Corollary 2 to Theorem 1. -/
theorem standaloneCorollary2_of_main (hmain : StandaloneTheorem1) : StandaloneCorollary2 :=
  standaloneCorollary2_of_main_and_normal hmain canonical_normalPhaseCountEstimate

/-- The endpoint error for any cutoff tending to zero is bounded by the
iterated error in equation (1). -/
theorem thermodynamic_variableCutoffError_le (law : OccupationLaw) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (T : Temperature) {s : Box → ℝ} (ht : Tendsto s (thermodynamic ρ) (𝓝 0))
    (h₀ : ∀ᶠ b in thermodynamic ρ, 0 ≤ s b) :
    limsup (fun b ↦ meanSquareError law ρ b T (s b)) (thermodynamic ρ) ≤ cutoffLimitError law ρ T := by
  let _ := thermodynamic_neBot hρ
  apply le_ciInf
  intro κ
  have hb : ∀ᶠ b in thermodynamic ρ,
      meanSquareError law ρ b T (s b) ≤ meanSquareError law ρ b T κ.val := by
    filter_upwards [h₀, (tendsto_order.1 ht).2 _ κ.property] with b hb₀ hbκ
    exact meanSquareError_mono law hρ b T hb₀ hbκ.le
  exact limsup_le_limsup hb
    (isCoboundedUnder_le_of_le _ (fun b ↦ meanSquareError_nonneg law ρ b T (s b)))
    (isBoundedUnder_of ⟨1, fun b ↦ meanSquareError_le_one law hρ b T κ.val⟩)

end
end BoseEinstein
