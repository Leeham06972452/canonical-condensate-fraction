import BoseEinstein.CanonicalSubperiodTerminalGlobalCellMeasure
import BoseEinstein.CanonicalSubperiodTerminalPairCellUnary

/-! # The physical terminal intensities on the measured exterior -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal

noncomputable section

variable (b : Box)

/-- The physical pairing and the observed compact-set and cell code. -/
abbrev CanonicalSubperiodTerminalCellIndex (m : ℕ) := Σ j, CanonicalSubperiodPairCellCode b j m

/-- An observed exterior together with its discrete cell index. -/
abbrev CanonicalSubperiodTerminalExterior (m : ℕ) :=
  Σ k : CanonicalSubperiodTerminalCellIndex b m, CanonicalSubperiodPairCellFibre b k.1 k.2

variable {b} (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Pos" => Torus b.side
local notation "E[" k "]" => CanonicalSubperiodPairCellFibre b (Sigma.fst k) (Sigma.snd k)
local notation "w[" k "]" => canonicalSubperiodPairCellEndpointWeight b (Sigma.fst k) v hr radius regularity
  clearance anchorCap visitorCap baseline fill

/-- The law on the retained record in one cell before choosing a label. -/
def canonicalSubperiodTerminalCellMarginal (q : ℝ) {m : ℕ} (hm : 0 < m)
    (k : CanonicalSubperiodTerminalCellIndex b m) : Measure E[k] := by
  letI : ∀ c : CanonicalSubperiodPairCellCode b k.1 m,
      MeasurableSpace (CanonicalSubperiodPairCellFibre b k.1 c) := fun _ ↦ inferInstance
  exact deletionRefinedFibreMeasure (E := fun c ↦ CanonicalSubperiodPairCellFibre b k.1 c)
    (canonicalSubperiodPairFibreMeasure b v l hr radius regularity clearance
      anchorCap visitorCap baseline fill q k.1) (canonicalSubperiodPairCellCode b k.1 hm)
    (canonicalSubperiodPairCellRead b k.1) k.2

theorem canonicalSubperiodTerminalCellEnvironment_eq_sigma (T : Temperature) (q : ℝ)
    {m : ℕ} (hm : 0 < m) :
    canonicalSubperiodTerminalCellEnvironment b v l hr radius regularity clearance anchorCap visitorCap
      baseline fill T q hm =
      deletionSigmaEnvironment (fun k : CanonicalSubperiodTerminalCellIndex b m ↦
        canonicalSubperiodPairFibreWeight b v T k.1)
        (canonicalSubperiodTerminalCellMarginal v l hr radius regularity clearance anchorCap visitorCap
          baseline fill q hm) := rfl

/-- The sum of the actual endpoint masses over retained labels with the chosen home. -/
def canonicalSubperiodTerminalCellIntensity {m : ℕ} (hm : 0 < m)
    (k : CanonicalSubperiodTerminalCellIndex b m) (site : Child m) (denom : ℝ) (Q : Set Pos)
    (e : E[k]) : ℝ :=
  deletionLabelWeight (fun a : k.2.1 ↦ w[k] hm k.2 a site denom Q) e

local notation "intensity" => canonicalSubperiodTerminalCellIntensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill

theorem measurable_canonicalSubperiodTerminalCellIntensity {m : ℕ} (hm : 0 < m)
    (k : CanonicalSubperiodTerminalCellIndex b m) (site : Child m) (denom : ℝ) (Q : Set Pos) :
    Measurable (intensity hm k site denom Q) :=
  measurable_deletionLabelWeight fun a ↦ measurable_canonicalSubperiodPairCellEndpointWeight b k.1 v hr
    radius regularity clearance anchorCap visitorCap baseline fill hm k.2 a site denom Q

theorem canonicalSubperiodTerminalCellIntensity_mem_Icc {m : ℕ} (hm : 0 < m)
    (k : CanonicalSubperiodTerminalCellIndex b m) (site : Child m) {denom : ℝ} (hD : 0 < denom)
    (Q : Set Pos) (e : E[k]) :
    intensity hm k site denom Q e ∈ Icc (0 : ℝ) (k.2.1.card / denom) := by
  let f (a : k.2.1) := canonicalSubperiodPairCellEndpointUnary b k.1 v hr radius regularity clearance
    anchorCap visitorCap baseline fill k.2 e a
  refine ⟨Finset.sum_nonneg fun a _ ↦ canonicalSubperiodPairCellEndpointWeight_nonneg b k.1 v hr
    radius regularity clearance anchorCap visitorCap baseline fill hm k.2 a site hD.le Q e, ?_⟩
  change (∑ a : k.2.1, w[k] hm k.2 a site denom Q e) ≤ _
  calc
    _ ≤ ∑ _ : k.2.1, (1 : ℝ) / denom := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      unfold canonicalSubperiodPairCellEndpointWeight
      split
      · change (∫ x in Q, deletionNormalizedDensity volume (f a) x) / denom ≤ 1 / denom
        apply div_le_div_of_nonneg_right _ hD.le
        unfold deletionNormalizedDensity
        rw [integral_div]
        have h₀ (x : Pos) : 0 ≤ f a x := indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
        by_cases hz : (∫ x, f a x) = 0
        · simp [hz]
        · have hp := lt_of_le_of_ne (integral_nonneg h₀) (Ne.symm hz)
          exact (div_le_one hp).mpr (setIntegral_le_integral (Integrable.of_integral_ne_zero hz)
            (Filter.Eventually.of_forall h₀))
      · positivity
    _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]

/-- The observed intensity on the full canonical terminal exterior. -/
def canonicalSubperiodTerminalIntensity {m : ℕ} (hm : 0 < m)
    (site : Child m) (denom : ℝ) (Q : Set Pos) (e : CanonicalSubperiodTerminalExterior b m) : ℝ :=
  intensity hm e.1 site denom Q e.2

local notation "L" => canonicalSubperiodTerminalIntensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill

theorem measurable_canonicalSubperiodTerminalIntensity {m : ℕ} (hm : 0 < m)
    (site : Child m) (denom : ℝ) (Q : Set Pos) : Measurable (L hm site denom Q) :=
  measurable_deletionSigmaFamily fun k ↦ measurable_canonicalSubperiodTerminalCellIntensity v hr
    radius regularity clearance anchorCap visitorCap baseline fill hm k site denom Q

theorem canonicalSubperiodTerminalIntensity_mem_Icc {m : ℕ} (hm : 0 < m)
    (site : Child m) {denom : ℝ} (hD : 0 < denom) (Q : Set Pos)
    (e : CanonicalSubperiodTerminalExterior b m) :
    L hm site denom Q e ∈ Icc (0 : ℝ) (b.particles / denom) := by
  have hCard := Fintype.card_le_of_injective (fun a : e.1.2.1 ↦ a.val.val : e.1.2.1 → Fin b.particles)
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h))
  rw [Fintype.card_coe, Fintype.card_fin] at hCard
  have h := canonicalSubperiodTerminalCellIntensity_mem_Icc v hr radius regularity clearance anchorCap
    visitorCap baseline fill hm e.1 site hD Q e.2
  exact ⟨h.1, h.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hCard) hD.le)⟩

theorem integrable_canonicalSubperiodTerminalIntensity {m : ℕ} (hm : 0 < m)
    (site : Child m) {denom : ℝ} (hD : 0 < denom) (Q : Set Pos)
    (ν : Measure (CanonicalSubperiodTerminalExterior b m)) [IsFiniteMeasure ν] :
    Integrable (L hm site denom Q) ν := by
  apply (integrable_const (b.particles / denom)).mono'
    (measurable_canonicalSubperiodTerminalIntensity v hr radius regularity clearance anchorCap visitorCap
      baseline fill hm site denom Q).aestronglyMeasurable
  filter_upwards with e
  have h := canonicalSubperiodTerminalIntensity_mem_Icc v hr radius regularity clearance anchorCap
    visitorCap baseline fill hm site hD Q e
  simpa only [Real.norm_of_nonneg h.1] using h.2

end
end BoseEinstein
