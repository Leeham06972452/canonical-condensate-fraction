import BoseEinstein.Measurement

/-!
# Order of limits in Theorem 1

Section 12 combines a lower bound on the expected zero-mode fraction with a
bound on the upper tail of the low-momentum count. The statements of those
two input estimates below retain the order of limits in the manuscript.
-/

namespace BoseEinstein

open Filter
open scoped Topology

noncomputable section

abbrev PositiveCutoff := {κ : ℝ // 0 < κ}

instance : Nonempty PositiveCutoff := ⟨⟨1, zero_lt_one⟩⟩

/-- The inner thermodynamic limsup in equation (1). -/
def thermodynamicError (law : OccupationLaw) (ρ : ℝ) (T : Temperature) (κ : ℝ) : ℝ :=
  limsup (fun b ↦ meanSquareError law ρ b T κ) (thermodynamic ρ)

private theorem thermodynamicError_boundedAbove (law : OccupationLaw) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (T : Temperature) (κ : ℝ) :
    IsBoundedUnder (· ≤ ·) (thermodynamic ρ) (fun b ↦ meanSquareError law ρ b T κ) :=
  isBoundedUnder_of ⟨1, fun b ↦ meanSquareError_le_one law hρ b T κ⟩

theorem thermodynamicError_le_of_eventually (law : OccupationLaw) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (T : Temperature) (κ : ℝ) {C : ℝ}
    (h : ∀ᶠ b in thermodynamic ρ, meanSquareError law ρ b T κ ≤ C) :
    thermodynamicError law ρ T κ ≤ C := by
  let := thermodynamic_neBot hρ
  exact limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun b ↦
    meanSquareError_nonneg law ρ b T κ)) h

theorem thermodynamicError_nonneg (law : OccupationLaw) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (T : Temperature) (κ : ℝ) : 0 ≤ thermodynamicError law ρ T κ := by
  let := thermodynamic_neBot hρ
  refine le_limsup_of_le (thermodynamicError_boundedAbove law hρ T κ) (fun C hC ↦ ?_)
  obtain ⟨b, hb⟩ := hC.exists
  exact (meanSquareError_nonneg law ρ b T κ).trans hb

theorem thermodynamicError_le_one (law : OccupationLaw) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (T : Temperature) (κ : ℝ) : thermodynamicError law ρ T κ ≤ 1 :=
  thermodynamicError_le_of_eventually law hρ T κ
    (Eventually.of_forall fun b ↦ meanSquareError_le_one law hρ b T κ)

theorem thermodynamicError_mono (law : OccupationLaw) {ρ : ℝ} (hρ : 0 ≤ ρ) (T : Temperature)
    {κ κ' : ℝ} (hκ : 0 ≤ κ) (h : κ ≤ κ') :
    thermodynamicError law ρ T κ ≤ thermodynamicError law ρ T κ' := by
  let := thermodynamic_neBot hρ
  exact limsup_le_limsup
    (Eventually.of_forall fun b ↦ meanSquareError_mono law hρ b T hκ h)
    (isCoboundedUnder_le_of_le _ (fun b ↦ meanSquareError_nonneg law ρ b T κ))
    (thermodynamicError_boundedAbove law hρ T κ')

/-- The infimum over positive cutoffs equals the limit from the right at zero. -/
def cutoffLimitError (law : OccupationLaw) (ρ : ℝ) (T : Temperature) : ℝ :=
  ⨅ κ : PositiveCutoff, thermodynamicError law ρ T κ.val

theorem cutoffLimitError_nonneg (law : OccupationLaw) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (T : Temperature) : 0 ≤ cutoffLimitError law ρ T :=
  le_ciInf (fun κ ↦ thermodynamicError_nonneg law hρ T κ.val)

theorem cutoffLimitError_le (law : OccupationLaw) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (T : Temperature) (κ : PositiveCutoff) :
    cutoffLimitError law ρ T ≤ thermodynamicError law ρ T κ.val :=
  ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact thermodynamicError_nonneg law hρ T s.val⟩ κ

theorem cutoffLimitError_le_one (law : OccupationLaw) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (T : Temperature) : cutoffLimitError law ρ T ≤ 1 :=
  (cutoffLimitError_le law hρ T ⟨1, zero_lt_one⟩).trans
    (thermodynamicError_le_one law hρ T 1)

theorem tendsto_cutoffLimitError (law : OccupationLaw) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (T : Temperature) :
    Tendsto (thermodynamicError law ρ T) (𝓝[>] 0) (𝓝 (cutoffLimitError law ρ T)) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with s hs
      using ha.trans_le (cutoffLimitError_le law hρ T ⟨s, hs⟩)
  · intro a ha
    obtain ⟨κ, hκ⟩ : ∃ κ : PositiveCutoff, thermodynamicError law ρ T κ.val < a :=
      exists_lt_of_ciInf_lt ha
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)),
      (gt_mem_nhds κ.property).filter_mono nhdsWithin_le_nhds] with s hs hsκ
      using (thermodynamicError_mono law hρ T (le_of_lt hs) hsκ.le).trans_lt hκ

/-- The supremum over positive temperatures at a given density. -/
def uniformError (law : OccupationLaw) (ρ : ℝ) : ℝ :=
  ⨆ T : Temperature, cutoffLimitError law ρ T

theorem cutoffLimitError_le_uniformError (law : OccupationLaw) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (T : Temperature) : cutoffLimitError law ρ T ≤ uniformError law ρ :=
  le_ciSup ⟨1, by rintro _ ⟨t, rfl⟩; exact cutoffLimitError_le_one law hρ t⟩ T

theorem uniformError_nonneg (law : OccupationLaw) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ uniformError law ρ :=
  (cutoffLimitError_nonneg law hρ ⟨1, zero_lt_one⟩).trans
    (cutoffLimitError_le_uniformError law hρ ⟨1, zero_lt_one⟩)

/-- Equation (1) for a family of occupation laws. For Theorem 1 the family
is the joint measurement in the interacting canonical Gibbs state. -/
def CanonicalCondensateLimit (law : OccupationLaw) : Prop :=
  Tendsto (uniformError law) (𝓝[>] 0) (𝓝 0)

/-- The zero-mode lower estimate used in Section 12, in eventual form. -/
def ZeroModeLowerEstimate (law : OccupationLaw) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T : Temperature,
    ∀ᶠ b in thermodynamic ρ, idealFraction ρ T ≤ meanFraction law b T 0 + ε

/-- The upper-tail estimate used in Section 12, in eventual form. -/
def LowMomentumUpperEstimate (law : OccupationLaw) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T : Temperature, ∃ κ : PositiveCutoff,
    ∀ᶠ b in thermodynamic ρ, meanUpperTail law ρ b T κ.val ≤ ε

/-- Section 12 assembles the two estimates into the temperature-uniform law. -/
theorem canonicalCondensateLimit_of_estimates (law : OccupationLaw)
    (hlower : ZeroModeLowerEstimate law) (hupper : LowMomentumUpperEstimate law) :
    CanonicalCondensateLimit law := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ρ hρ
      using ha.trans_le (uniformError_nonneg law (le_of_lt hρ))
  · intro ε hε
    have hε' : 0 < ε / 4 := by positivity
    have hsmall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), uniformError law ρ ≤ 3 * (ε / 4) := by
      filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)), hlower (ε / 4) hε',
        hupper (ε / 4) hε'] with ρ hρ hl hu
      refine ciSup_le (fun T ↦ ?_)
      obtain ⟨κ, hκ⟩ := hu T
      refine (cutoffLimitError_le law (le_of_lt hρ) T κ).trans
        (thermodynamicError_le_of_eventually law (le_of_lt hρ) T κ.val ?_)
      filter_upwards [hl T, hκ] with b hb₁ hb₂
      have he := meanSquareError_le_of_tails law (le_of_lt hρ) b T κ.property.le
      linarith
    exact hsmall.mono (fun ρ hρ ↦ hρ.trans_lt (by linarith))

end
end BoseEinstein
