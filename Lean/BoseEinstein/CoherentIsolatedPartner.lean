import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Isolated partners under the coherent-state configuration weights

After distinguishing two ordered particles, the bath coordinates have
product intensity. Summing the remaining sectors gives the Poisson
avoidance factor for a neighborhood of the partner.
-/

open scoped ENNReal

namespace BoseEinstein

open MeasureTheory Set

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The mass of the bath configurations whose coordinates avoid `s`. -/
def coherentAvoidingBath (ν : Measure Ω) (s : Set Ω) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x : Fin n → Ω, (univ.pi fun _ ↦ sᶜ).indicator 1 x ∂Measure.pi (fun _ ↦ ν)

/-- The squared coherent-state sector coefficient for the intensity measure
`ν`. The product of intensities carries the spatial dependence. -/
def coherentConfigurationWeight (ν : Measure Ω) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-ν.real univ) / (n.factorial : ℝ))

theorem coherentAvoidingBath_eq (ν : Measure Ω) [IsFiniteMeasure ν] {s : Set Ω}
    (hs : MeasurableSet s) (n : ℕ) : coherentAvoidingBath ν s n = ν sᶜ ^ n := by
  rw [coherentAvoidingBath, lintegral_indicator_one (MeasurableSet.univ_pi fun _ ↦ hs.compl),
    Measure.pi_pi]
  simp

/-- The coherent-state weight of having no bath particle in a given
measurable neighborhood. -/
theorem coherentAvoidingBath_tsum (ν : Measure Ω) [IsFiniteMeasure ν] {s : Set Ω}
    (hs : MeasurableSet s) :
    (∑' n, coherentConfigurationWeight ν n * coherentAvoidingBath ν s n) =
      ENNReal.ofReal (Real.exp (-ν.real s)) := by
  let a := ν.real sᶜ
  let c := Real.exp (-ν.real univ)
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hTerm (n : ℕ) : coherentConfigurationWeight ν n * coherentAvoidingBath ν s n =
      ENNReal.ofReal (c * (a ^ n / (n.factorial : ℝ))) := by
    rw [coherentAvoidingBath_eq ν hs, coherentConfigurationWeight,
      show ν sᶜ = ENNReal.ofReal a from (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm,
      ← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [c]
    ring
  simp_rw [hTerm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    ((Real.summable_pow_div_factorial a).mul_left c), tsum_mul_left]
  have hExp : (∑' n : ℕ, a ^ n / (n.factorial : ℝ)) = Real.exp a := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp a).tsum_eq
  rw [hExp]
  dsimp only [a, c]
  rw [← Real.exp_add, measureReal_compl hs]
  congr 2
  ring

/-- Choosing an ordered distinguished particle and partner cancels the
first two factorials of the coherent-state sector weight. -/
theorem coherentConfigurationWeight_orderedPair (ν : Measure Ω) (n : ℕ) :
    (↑((n + 2) * (n + 1) : ℕ) : ℝ≥0∞) * coherentConfigurationWeight ν (n + 2) =
      coherentConfigurationWeight ν n := by
  rw [coherentConfigurationWeight, coherentConfigurationWeight, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  rw [show n + 2 = (n + 1) + 1 by rfl, Nat.factorial_succ (n + 1), Nat.factorial_succ n]
  push_cast
  field_simp [Nat.factorial_ne_zero]

/-- The coherent-state expectation of an ordered isolated partner,
with its weight `g` after integrating the distinguished particle.
The measurable pair set `D` gives the forbidden neighbors of each partner. -/
theorem coherentIsolatedPartner_tsum (ν : Measure Ω) [IsFiniteMeasure ν]
    {D : Set (Ω × Ω)} (hD : MeasurableSet D) {g : Ω → ℝ≥0∞} (hg : Measurable g) :
    (∑' n : ℕ, (↑((n + 2) * (n + 1) : ℕ) : ℝ≥0∞) * coherentConfigurationWeight ν (n + 2) *
        (∫⁻ y, g y * coherentAvoidingBath ν (Prod.mk y ⁻¹' D) n ∂ν)) =
      ∫⁻ y, g y * ENNReal.ofReal (Real.exp (-ν.real (Prod.mk y ⁻¹' D))) ∂ν := by
  have hMeas (n : ℕ) : Measurable (fun y ↦ g y * coherentAvoidingBath ν (Prod.mk y ⁻¹' D) n) := by
    simp_rw [coherentAvoidingBath_eq ν (measurable_prodMk_left hD), ← preimage_compl]
    exact hg.mul ((measurable_measure_prodMk_left hD.compl).pow_const n)
  have hPull (n : ℕ) : coherentConfigurationWeight ν n *
      (∫⁻ y, g y * coherentAvoidingBath ν (Prod.mk y ⁻¹' D) n ∂ν) =
      ∫⁻ y, g y * (coherentConfigurationWeight ν n * coherentAvoidingBath ν (Prod.mk y ⁻¹' D) n) ∂ν := by
    rw [← lintegral_const_mul _ (hMeas n)]
    exact lintegral_congr fun y ↦ mul_left_comm _ _ _
  have hMeas' (n : ℕ) :
      AEMeasurable (fun y ↦ g y * (coherentConfigurationWeight ν n *
        coherentAvoidingBath ν (Prod.mk y ⁻¹' D) n)) ν := by
    have h : Measurable (fun y ↦ coherentConfigurationWeight ν n *
        (g y * coherentAvoidingBath ν (Prod.mk y ⁻¹' D) n)) := measurable_const.mul (hMeas n)
    simpa only [mul_left_comm (coherentConfigurationWeight ν n)] using h.aemeasurable
  simp_rw [coherentConfigurationWeight_orderedPair, hPull]
  rw [← lintegral_tsum hMeas']
  refine lintegral_congr fun y ↦ ?_
  rw [ENNReal.tsum_mul_left, coherentAvoidingBath_tsum ν (measurable_prodMk_left hD)]

end
end BoseEinstein
