import BoseEinstein.ScatteringTrialWeylKineticColumns
import BoseEinstein.ScatteringTrialWeylMoments
import BoseEinstein.ScatteringTrialWeylPositionTrace
import BoseEinstein.ScatteringTrialFockComparison

/-!
# Global physical energy of the Weyl-displaced Jastrow trial

A finite position cost under the full Weyl-displaced Born law gives
summability of the interacting form energy across all particle sectors.
The energy is exactly the filtered excited reference kinetic term plus
the position cost, divided by the total filtered trace.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

private abbrev WeylColumn := ℕ × (ℕ × ExcitedOccupation)

variable {L : SideLength} {β m D Z : ℝ}

set_option maxHeartbeats 1200000 in
/-- A measurable nonnegative position observable of finite expectation is
integrable in each weighted column, and its integrals sum to that expectation. -/
theorem weylDisplacedThermalPosition_integral_referenceColumns (hβ : 0 < β) (hm : 0 < m)
    {F : CoherentPositionConfiguration (Torus L) → ℝ} (hF : Measurable F) (hF₀ : ∀ x, 0 ≤ F x)
    (hFin : (∫⁻ x, ENNReal.ofReal (F x) ∂weylDisplacedThermalPosition L hβ hm D) ≠ ⊤) :
    (∀ p : WeylColumn, Integrable (fun X ↦ F ⟨p.1, X⟩ * ‖(weylScatteringReferenceColumn L β m D p.1 p.2).val X‖ ^ 2)) ∧
      HasSum (fun p : WeylColumn ↦ ∫ X, F ⟨p.1, X⟩ * ‖(weylScatteringReferenceColumn L β m D p.1 p.2).val X‖ ^ 2)
        (∫ x, F x ∂weylDisplacedThermalPosition L hβ hm D) := by
  let B (p : WeylColumn) (X : Configuration ⟨p.1, L⟩) :=
    F ⟨p.1, X⟩ * ‖(weylScatteringReferenceColumn L β m D p.1 p.2).val X‖ ^ 2
  let Q (p : WeylColumn) := ∫⁻ X, ENNReal.ofReal (B p X)
  let μ := weylDisplacedThermalPosition L hβ hm D
  have hNonneg (p : WeylColumn) (X : Configuration ⟨p.1, L⟩) : 0 ≤ B p X := mul_nonneg (hF₀ _) (sq_nonneg _)
  have hSum : (∫⁻ x, ENNReal.ofReal (F x) ∂μ) = ∑' p, Q p := by
    rw [lintegral_weylDisplacedThermalPosition_eq_referenceColumns L hβ hm D hF.ennreal_ofReal]
    exact tsum_congr (fun p ↦ lintegral_congr (fun X ↦ (ENNReal.ofReal_mul (hF₀ ⟨p.1, X⟩)).symm))
  have hQ : ∑' p, Q p ≠ ∞ := hSum ▸ hFin
  have hQp (p : WeylColumn) : Q p ≠ ∞ := ne_top_of_le_ne_top hQ (ENNReal.le_tsum p)
  have hInt (p : WeylColumn) : Integrable (B p) := by
    have hMeas := ((Lp.stronglyMeasurable (weylScatteringReferenceColumn L β m D p.1 p.2).val).measurable.norm.pow_const 2)
    exact ⟨((hF.comp (measurable_coherentPosition_mk p.1)).mul hMeas).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hNonneg p))).2 (lt_top_iff_ne_top.2 (hQp p))⟩
  have hBR (p : WeylColumn) : (Q p).toReal = ∫ X, B p X := by
    change (∫⁻ X, ENNReal.ofReal (B p X)).toReal = ∫ X, B p X
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt p) (Eventually.of_forall (hNonneg p)),
      ENNReal.toReal_ofReal (integral_nonneg (hNonneg p))]
  have hμ : Integrable F μ := ⟨hF.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF₀)).2 (lt_top_iff_ne_top.2 hFin)⟩
  refine ⟨hInt, ?_⟩
  have hs := ((ENNReal.summable_toReal hQ).hasSum.congr_fun (fun p ↦ (hBR p).symm))
  rw [← ENNReal.tsum_toReal_eq hQp, ← hSum,
    ← ofReal_integral_eq_lintegral_ofReal hμ (Eventually.of_forall hF₀),
    ENNReal.toReal_ofReal (integral_nonneg hF₀)] at hs
  exact hs

set_option maxHeartbeats 800000 in
/-- Filtered reference kinetic energy is summable for every admissible
Jastrow factor because the multiplier is a contraction. -/
theorem summable_weylScatteringFilteredColumnBaseline (hβ : 0 < β) (hm : 0 < m) (f : ScatteringTrialProfile L) :
    Summable (weylScatteringFilteredColumnBaseline f β m D) := by
  refine (summable_weylScatteringReferenceColumns_kinetic L hβ hm D).of_nonneg_of_le
    (fun p ↦ mul_nonneg (excitedOccupationKineticEnergy_nonneg L p.2.2) (sq_nonneg _)) ?_
  intro p
  let ψ := weylScatteringReferenceColumn L β m D p.1 p.2
  have hNorm : ‖f.multiplier p.1 ψ‖ ≤ ‖ψ‖ :=
    ((f.multiplier p.1).le_opNorm ψ).trans ((mul_le_mul_of_nonneg_right (f.multiplier_norm_le p.1)
      (norm_nonneg _)).trans_eq (one_mul _))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hNorm 2)
    (excitedOccupationKineticEnergy_nonneg L p.2.2)

set_option maxHeartbeats 1200000 in
/-- The complete, unnormalized physical form energy has the reference
kinetic contribution plus the exact mean local scattering cost. -/
theorem weylScatteringFilteredColumnEnergy_hasSum (hβ : 0 < β) (hm : 0 < m)
    (f : ScatteringTrialProfile L) (v : Interaction) (hf : f.admissible v)
    (hFin : (∫⁻ x, ENNReal.ofReal (f.localEnergyCost v 1 x.1 x.2) ∂weylDisplacedThermalPosition L hβ hm D) ≠ ⊤) :
    HasSum (weylScatteringFilteredColumnEnergy f v hf β m D)
      ((∑' p, weylScatteringFilteredColumnBaseline f β m D p) +
        ∫ x, f.localEnergyCost v 1 x.1 x.2 ∂weylDisplacedThermalPosition L hβ hm D) := by
  let F (x : CoherentPositionConfiguration (Torus L)) := f.localEnergyCost v 1 x.1 x.2
  have hMeas : Measurable F := measurable_coherentPosition_of_sectors (f.measurable_localEnergyCost v 1)
  have hNonneg (x : CoherentPositionConfiguration (Torus L)) : 0 ≤ F x := f.localEnergyCost_nonneg v zero_le_one x.1 x.2
  obtain ⟨hInt, hCost⟩ := weylDisplacedThermalPosition_integral_referenceColumns hβ hm hMeas hNonneg hFin
  have hBase : Summable (weylScatteringFilteredColumnBaseline f β m D) := summable_weylScatteringFilteredColumnBaseline hβ hm f
  exact (hBase.hasSum.add hCost).congr_fun (fun p ↦ weylScatteringFilteredColumnEnergy_eq f v hf p (hInt p))

set_option maxHeartbeats 1200000 in
/-- Global energy summability for the normalized dephased spectral trial,
with its energy given by the physical column identity. -/
theorem weylScatteringFockSpectralTrial_energy_hasSum (hβ : 0 < β) (hm : 0 < m)
    (f : ScatteringTrialProfile L) (v : Interaction) (hf : f.admissible v) (hZ : 0 < Z)
    (hTrace : HasSum (weylScatteringSectorTrace (β := β) (m := m) (D := D) f) Z)
    (hNumber : Summable fun n ↦ weylScatteringSectorTrace (β := β) (m := m) (D := D) f n * (n : ℝ))
    (hFin : (∫⁻ x, ENNReal.ofReal (f.localEnergyCost v 1 x.1 x.2) ∂weylDisplacedThermalPosition L hβ hm D) ≠ ⊤) :
    let H := weylScatteringFilteredColumnEnergy_hasSum hβ hm f v hf hFin
    let s := weylScatteringFockSpectralTrial f v hf hβ hm hZ hTrace hNumber (fun n ↦ H.summable.prod_factor n)
    HasSum s.weightedSectorEnergy
      (((∑' p, weylScatteringFilteredColumnBaseline f β m D p) +
        ∫ x, f.localEnergyCost v 1 x.1 x.2 ∂weylDisplacedThermalPosition L hβ hm D) / Z) := by
  intro H s
  have hRows := H.prod_fiberwise (fun n ↦ (H.summable.prod_factor n).hasSum)
  refine (hRows.div_const Z).congr_fun (fun n ↦ ?_)
  exact weylScatteringFockSpectralTrial_weightedSectorEnergy f v hf hβ hm hZ hTrace hNumber
    (fun j ↦ H.summable.prod_factor j) n

end
end BoseEinstein
