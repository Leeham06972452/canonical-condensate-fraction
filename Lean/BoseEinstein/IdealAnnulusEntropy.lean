import BoseEinstein.IdealAnnulus
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Transfer of the annular deficit estimate

A canonical occupation is sent to its full mode-count vector, then to
the coordinates measured on the annulus. This puts the fixed-sector
measurement and the grand-canonical reference on a common space before
applying classical entropy data processing.
-/

namespace BoseEinstein

open MeasureTheory InformationTheory Set
open scoped ENNReal BigOperators

noncomputable section

/-- The full measured count vector of an occupation. -/
def Occupation.modeCounts {N : ℕ} (n : Occupation N) : Mode → ℕ := n.counts

/-- The measured canonical law viewed as a measure on mode-count vectors. -/
def measuredModeCountLaw (law : OccupationLaw) (b : Box) (T : Temperature) : Measure (Mode → ℕ) :=
  (law b T : Measure (Occupation b.particles)).map Occupation.modeCounts

instance (law : OccupationLaw) (b : Box) (T : Temperature) :
    IsProbabilityMeasure (measuredModeCountLaw law b T) := by
  let f : Occupation b.particles → Mode → ℕ := Occupation.modeCounts
  have hf : Measurable f := Measurable.of_discrete
  change IsProbabilityMeasure ((law b T : Measure (Occupation b.particles)).map f)
  exact (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance

/-- Transfer the exponentially small deficit event for the chosen momentum
coordinates, using relative entropy on the full mode-count space. -/
theorem measureReal_annulusDeficit_le_of_massiveIdealReference (law : OccupationLaw)
    (b : Box) (T : Temperature) (L : SideLength) {β m r R M a d : ℝ}
    (hβ : 0 ≤ β) (hm : 0 ≤ m) (ha : 0 < a) (hN : 0 < b.particles)
    (hthreshold : M * (b.particles : ℝ) ≤ d)
    (href : (idealAnnulusReference L hβ hm r R).real
      {n | (∑ k : annulusModes L r R, (n k : ℝ)) ≤ d} ≤ Real.exp (-a))
    (hKL : klDiv (measuredModeCountLaw law b T) (massiveIdealReference L hβ hm) ≠ ⊤) :
    (law b T : Measure (Occupation b.particles)).real {n | n.annulusFraction L r R < M} ≤
      ((klDiv (measuredModeCountLaw law b T) (massiveIdealReference L hβ hm)).toReal +
        Real.log 2) / a := by
  classical
  let A := annulusModes L r R
  let σ : Measure (Occupation b.particles) := law b T
  let μ := measuredModeCountLaw law b T
  let ν := massiveIdealReference L hβ hm
  let F : Occupation b.particles → Mode → ℕ := Occupation.modeCounts
  let G := A.restrict (π := fun _ ↦ ℕ)
  let E : Set (A → ℕ) := {n | (∑ k : A, (n k : ℝ)) ≤ d}
  have hF : Measurable F := Measurable.of_discrete
  have hG : Measurable G := measurable_pi_iff.2 fun k ↦ measurable_pi_apply k.val
  have hE : MeasurableSet E := by
    refine measurableSet_le (Finset.measurable_fun_sum _ (fun k _ ↦ ?_)) measurable_const
    exact (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_pi_apply k)
  let _ : IsProbabilityMeasure (μ.map G) := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2
    (by dsimp only [μ]; infer_instance)
  let _ : IsProbabilityMeasure (ν.map G) := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2
    (by dsimp only [ν]; infer_instance)
  have hmap : ν.map G = idealAnnulusReference L hβ hm r R :=
    massiveIdealReference_annulus_marginal L hβ hm r R
  have href' : (ν.map G).real E ≤ Real.exp (-a) := by rw [hmap]; exact href
  have hw : klDiv (μ.map G) (ν.map G) ≤ klDiv μ ν := klDiv_map_le μ ν hG
  have hKL' : klDiv (μ.map G) (ν.map G) ≠ ⊤ :=
    (hw.trans_lt (lt_top_iff_ne_top.2 hKL)).ne
  have hbad := measureReal_le_of_exp_small_reference (μ.map G) (ν.map G) hE ha href' hKL'
  have hsubset : {n : Occupation b.particles | n.annulusFraction L r R < M} ⊆
      F ⁻¹' (G ⁻¹' E) := by
    intro n hn
    have hlt := (div_lt_iff₀ (Nat.cast_pos.2 hN : (0 : ℝ) < b.particles)).1 hn
    rw [n.annulusCount_eq_sum_modes, Nat.cast_sum, ← Finset.sum_coe_sort A] at hlt
    exact hlt.le.trans hthreshold
  calc
    _ ≤ (μ.map G).real E := by
      change _ ≤ ((σ.map F).map G).real E
      rw [map_measureReal_apply hG hE, map_measureReal_apply hF (hG hE)]
      exact measureReal_mono hsubset
    _ ≤ ((klDiv (μ.map G) (ν.map G)).toReal + Real.log 2) / a := hbad
    _ ≤ _ := div_le_div_of_nonneg_right
      (add_le_add (ENNReal.toReal_mono hKL hw) le_rfl) ha.le

/-- Entropy against the massive ideal reference transfers the exponential
annular deficit estimate to the measured low-momentum upper tail. -/
theorem meanUpperTail_le_of_massiveIdealReference (law : OccupationLaw) (ρ : ℝ)
    (b : Box) (T : Temperature) {β m κ r R M η a d : ℝ}
    (hβ : 0 ≤ β) (hm : 0 ≤ m) (hsep : κ < r) (hη : 0 ≤ η) (ha : 0 < a)
    (hN : 0 < b.particles) (hM : 1 - M ≤ idealFraction ρ T + η)
    (hthreshold : M * (b.particles : ℝ) ≤ d)
    (href : (idealAnnulusReference b.side hβ hm r R).real
      {n | (∑ k : annulusModes b.side r R, (n k : ℝ)) ≤ d} ≤ Real.exp (-a))
    (hKL : klDiv (measuredModeCountLaw law b T) (massiveIdealReference b.side hβ hm) ≠ ⊤) :
    meanUpperTail law ρ b T κ ≤ η +
      ((klDiv (measuredModeCountLaw law b T) (massiveIdealReference b.side hβ hm)).toReal +
        Real.log 2) / a := by
  exact (meanUpperTail_le_add_annulusEvent law ρ b T hsep hη hM).trans
    (add_le_add le_rfl (measureReal_annulusDeficit_le_of_massiveIdealReference law b T b.side
      hβ hm ha hN hthreshold href hKL))

end
end BoseEinstein
