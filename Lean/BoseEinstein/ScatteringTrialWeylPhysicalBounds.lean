import BoseEinstein.ScatteringTrialWeylGlobalEnergy
import BoseEinstein.ScatteringTrialWeylMarkedEnergy

/-!
# Physical Fock trial from position moment bounds

The normalization and particle mean are expectations under the actual
displaced thermal position law. The ordered pair and triple bounds control
the global physical form energy above the filtered reference kinetic term.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ENNReal
open private integrable_and_integral_le_of_nonneg_lintegral from BoseEinstein.ScatteringTrialKineticAssembly

noncomputable section

variable {L : SideLength} {β m D Z : ℝ}

set_option maxHeartbeats 1100000 in
/-- The weighted Fock trace is the displaced position average of the
squared physical Jastrow factor times a number observable. -/
theorem weylScatteringSectorTrace_mul_hasSum (hβ : 0 < β) (hm : 0 < m)
    (f : ScatteringTrialProfile L) (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n)
    (hFin : (∫⁻ x : CoherentPositionConfiguration (Torus L), ENNReal.ofReal (q x.1)
      ∂weylDisplacedThermalPosition L hβ hm D) ≠ ⊤) :
    HasSum (fun n ↦ weylScatteringSectorTrace (β := β) (m := m) (D := D) f n * q n)
      (∫ x, f.factor x.1 x.2 ^ 2 * q x.1 ∂weylDisplacedThermalPosition L hβ hm D) := by
  let F (x : CoherentPositionConfiguration (Torus L)) := f.factor x.1 x.2 ^ 2 * q x.1
  have hMeas : Measurable F := measurable_coherentPosition_of_sectors fun n ↦ ((f.measurable_factor n).pow_const 2).mul_const (q n)
  have hNonneg (x : CoherentPositionConfiguration (Torus L)) : 0 ≤ F x := mul_nonneg (sq_nonneg _) (hq _)
  have hDom (x : CoherentPositionConfiguration (Torus L)) : F x ≤ q x.1 :=
    mul_le_of_le_one_left (hq _) (by
      simpa only [one_pow] using pow_le_pow_left₀ (f.factor_mem_Icc x.1 x.2).1 (f.factor_mem_Icc x.1 x.2).2 2)
  have hFin' : (∫⁻ x, ENNReal.ofReal (F x) ∂weylDisplacedThermalPosition L hβ hm D) ≠ ⊤ :=
    ne_top_of_le_ne_top hFin (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hDom x))
  obtain ⟨_, h⟩ := weylDisplacedThermalPosition_integral_referenceColumns hβ hm hMeas hNonneg hFin'
  let A (p : ℕ × (ℕ × ExcitedOccupation)) := ‖f.multiplier p.1 (weylScatteringReferenceColumn L β m D p.1 p.2)‖ ^ 2 * q p.1
  have hA : HasSum A (∫ x, F x ∂weylDisplacedThermalPosition L hβ hm D) := by
    refine h.congr_fun fun p ↦ ?_
    dsimp only [A]
    rw [f.multiplier_norm_sq, ← integral_mul_const]
    apply integral_congr_ae
    exact Eventually.of_forall (fun X ↦ by dsimp only [F]; ring)
  have hRow (n : ℕ) : HasSum (fun i ↦ A (n, i)) (weylScatteringSectorTrace (β := β) (m := m) (D := D) f n * q n) :=
    (scatteringTrial_summable_map_normSq (weylScatteringReferenceColumn L β m D n)
      (weylScatteringReferenceColumn_summable L β m D hβ hm n) (f.multiplier n)).hasSum.mul_right (q n)
  exact hA.prod_fiberwise hRow

/-- Normalization of the full filtered trace follows from the probability
mass of the unfiltered Born law. -/
theorem weylScatteringSectorTrace_hasSum (hβ : 0 < β) (hm : 0 < m) (f : ScatteringTrialProfile L) :
    HasSum (weylScatteringSectorTrace (β := β) (m := m) (D := D) f)
      (∫ x, f.factor x.1 x.2 ^ 2 ∂weylDisplacedThermalPosition L hβ hm D) := by
  have hFin : (∫⁻ _ : CoherentPositionConfiguration (Torus L), ENNReal.ofReal (1 : ℝ)
    ∂weylDisplacedThermalPosition L hβ hm D) ≠ ⊤ := by simp
  simpa only [mul_one] using weylScatteringSectorTrace_mul_hasSum hβ hm f (fun _ ↦ 1) (fun _ ↦ zero_le_one) hFin

set_option maxHeartbeats 1000000 in
/-- The physical pair and triple expectation estimates give a finite
global excess-energy expectation and its normalized upper bound. -/
theorem ScatteringTrialProfile.weyl_localEnergyCost_le_marked (hβ : 0 < β) (hm : 0 < m)
    (f : ScatteringTrialProfile L) (v : Interaction) {c P T : ℝ} (hc : 0 ≤ c) (hZ : 0 < Z)
    (hP : 0 ≤ P) (hT : 0 ≤ T)
    (hFits : ∀ w, v = .bounded w → w.range < L.val / 2)
    (hPair : (∫⁻ x, ENNReal.ofReal (f.markedPairCost v c x.1 x.2) ∂weylDisplacedThermalPosition L hβ hm D) ≤ ENNReal.ofReal (Z * P))
    (hTriple : (∫⁻ x, ENNReal.ofReal (f.markedTripleCost x.1 x.2) ∂weylDisplacedThermalPosition L hβ hm D) ≤ ENNReal.ofReal (Z * T)) :
    (∫⁻ x, ENNReal.ofReal (f.localEnergyCost v c x.1 x.2) ∂weylDisplacedThermalPosition L hβ hm D) ≠ ⊤ ∧
      (∫ x, f.localEnergyCost v c x.1 x.2 ∂weylDisplacedThermalPosition L hβ hm D) / Z ≤ P + c * T := by
  let μ := weylDisplacedThermalPosition L hβ hm D
  let A (x : CoherentPositionConfiguration (Torus L)) := f.markedPairCost v c x.1 x.2
  let B (x : CoherentPositionConfiguration (Torus L)) := f.markedTripleCost x.1 x.2
  let F (x : CoherentPositionConfiguration (Torus L)) := f.localEnergyCost v c x.1 x.2
  have hAM : Measurable A := measurable_coherentPosition_of_sectors (f.measurable_markedPairCost v c)
  have hBM : Measurable B := measurable_coherentPosition_of_sectors f.measurable_markedTripleCost
  have hFM : Measurable F := measurable_coherentPosition_of_sectors (f.measurable_localEnergyCost v c)
  have hA₀ (x : CoherentPositionConfiguration (Torus L)) : 0 ≤ A x := f.markedPairCost_nonneg v hc x.1 x.2
  have hB₀ (x : CoherentPositionConfiguration (Torus L)) : 0 ≤ B x := f.markedTripleCost_nonneg x.1 x.2
  have hF₀ (x : CoherentPositionConfiguration (Torus L)) : 0 ≤ F x := f.localEnergyCost_nonneg v hc x.1 x.2
  obtain ⟨hA, hALe⟩ := integrable_and_integral_le_of_nonneg_lintegral hAM.aestronglyMeasurable hA₀ (mul_nonneg hZ.le hP) hPair
  obtain ⟨hB, hBLe⟩ := integrable_and_integral_le_of_nonneg_lintegral hBM.aestronglyMeasurable hB₀ (mul_nonneg hZ.le hT) hTriple
  have hDom (x : CoherentPositionConfiguration (Torus L)) : F x ≤ A x + c * B x :=
    f.localEnergyCost_le_marked v hc (v.scatteringTrialPairPotential_even_of_fits L hFits) x.1 x.2
  have hCost : Integrable F μ := (hA.add (hB.const_mul c)).mono' hFM.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (hF₀ x)).symm ▸ hDom x)
  refine ⟨by rw [← ofReal_integral_eq_lintegral_ofReal hCost (Eventually.of_forall hF₀)]; exact ENNReal.ofReal_ne_top,
    (div_le_iff₀ hZ).2 ?_⟩
  calc
    (∫ x, F x ∂μ) ≤ ∫ x, (A x + c * B x) ∂μ := integral_mono hCost (hA.add (hB.const_mul c)) hDom
    _ = (∫ x, A x ∂μ) + c * (∫ x, B x ∂μ) := by rw [integral_add hA (hB.const_mul c), integral_const_mul]
    _ ≤ Z * P + c * (Z * T) := add_le_add hALe (mul_le_mul_of_nonneg_left hBLe hc)
    _ = (P + c * T) * Z := by ring

end
end BoseEinstein
