import Mathlib.Analysis.Convex.Deriv
import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# From perturbed density bounds to long-cycle occupation tails

The finite-volume steps apply to the logarithms of the sector weights in
Section 7. The density lower bound is needed at a sector that attains the
maximum at the chosen field strength. Convexity of that sector's log-Laplace
transform bounds its secant slope by its derivative at the stronger field.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory

/-- A rerooted bridge loses at most the probability of contact and the expected
field action. The integral is over the proposed bridge law. -/
theorem bridgeSurvivalWeight_ge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {contactFree : Set Ω} (hclear : MeasurableSet contactFree)
    (action : Ω → ℝ) (haction : Integrable action μ) (hnonneg : ∀ ω, 0 ≤ action ω)
    (hweight : Integrable (contactFree.indicator fun ω ↦ Real.exp (-action ω)) μ) :
    max 0 (μ.real contactFree - ∫ ω, action ω ∂μ) ≤
      ∫ ω, contactFree.indicator (fun ω ↦ Real.exp (-action ω)) ω ∂μ := by
  have hpoint (ω : Ω) :
      contactFree.indicator (fun _ ↦ (1 : ℝ)) ω - action ω ≤
        contactFree.indicator (fun ω ↦ Real.exp (-action ω)) ω := by
    by_cases hω : ω ∈ contactFree
    · simp only [Set.indicator_of_mem hω]
      linarith [Real.add_one_le_exp (-action ω)]
    · simp [Set.indicator_of_notMem hω, hnonneg ω]
  have hone : Integrable (contactFree.indicator fun _ ↦ (1 : ℝ)) μ :=
    (integrable_const _).indicator hclear
  apply max_le
  · apply integral_nonneg
    intro ω
    by_cases hω : ω ∈ contactFree
    · rw [Set.indicator_of_mem hω]
      exact Real.exp_nonneg _
    · simp only [Set.indicator_of_notMem hω, Pi.zero_apply, le_refl]
  · have hcomp := integral_mono (hone.sub haction) hweight hpoint
    have hmeasure : (∫ ω, contactFree.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) =
        μ.real contactFree := by
      rw [integral_indicator hclear, integral_const, smul_eq_mul, mul_one,
        measureReal_def, Measure.restrict_apply_univ, measureReal_def]
    simpa only [Pi.sub_apply, integral_sub hone haction, hmeasure] using hcomp

private theorem logWeight_le_of_derivative {f : ℝ → ℝ} {field slopeBound derivative : ℝ}
    (hfield : 0 < field) (hconvex : ConvexOn ℝ (Set.Icc 0 field) f)
    (hzero : f 0 ≤ 0) (hderiv : HasDerivAt f derivative field)
    (hbound : derivative ≤ slopeBound) : f field ≤ field * slopeBound := by
  have hslope := hconvex.slope_le_of_hasDerivAt
    (x := 0) (y := field) ⟨le_rfl, hfield.le⟩ ⟨hfield.le, le_rfl⟩ hfield hderiv
  rw [slope_def_field, sub_zero] at hslope
  have hdiff := (div_le_iff₀ hfield).mp (hslope.trans hbound)
  linarith

theorem probeLaplace_le_of_activeSectorDensity {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (occupation : Ω → ℝ) (logWeight : ι → ℝ → ℝ)
    {field density : ℝ} (hfield : 0 < field)
    (hconvex : ∀ j, ConvexOn ℝ (Set.Icc 0 field) (logWeight j))
    (hzero : ∀ j, logWeight j 0 ≤ 0)
    (hactive : ∃ j derivative, (∀ k, logWeight k field ≤ logWeight j field) ∧
      HasDerivAt (logWeight j) derivative field ∧ derivative ≤ -density)
    (canonical : ι)
    (hcanonical : mgf occupation μ (-field) ≤ Real.exp (logWeight canonical field)) :
    mgf occupation μ (-field) ≤ Real.exp (-field * density) := by
  obtain ⟨j, derivative, hmax, hderiv, hbound⟩ := hactive
  have h := logWeight_le_of_derivative hfield (hconvex j) (hzero j) hderiv hbound
  apply hcanonical.trans
  apply Real.exp_le_exp.mpr
  linarith [hmax canonical]

theorem longCycleOccupation_lowerTail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (total short : Ω → ℝ)
    {field fieldShort thermal margin scale : ℝ}
    (hfield : 0 ≤ field) (hfieldShort : 0 ≤ fieldShort)
    (htotalInt : Integrable (fun ω ↦ Real.exp ((-field) * total ω)) μ)
    (hshortInt : Integrable (fun ω ↦ Real.exp (fieldShort * short ω)) μ)
    (htotal : mgf total μ (-field) ≤ Real.exp (-field * ((thermal + margin) * scale)))
    (hshort : mgf short μ fieldShort ≤ Real.exp (fieldShort * ((thermal + margin / 8) * scale))) :
    μ.real {ω | total ω - short ω ≤ (margin / 4) * scale} ≤
      Real.exp (-field * (margin * scale / 2)) +
        Real.exp (-fieldShort * (margin * scale / 8)) := by
  let low := {ω | total ω ≤ (thermal + margin / 2) * scale}
  let high := {ω | (thermal + margin / 4) * scale ≤ short ω}
  have hsub : {ω | total ω - short ω ≤ (margin / 4) * scale} ⊆ low ∪ high := by
    intro ω hω
    change total ω - short ω ≤ (margin / 4) * scale at hω
    by_cases hlo : total ω ≤ (thermal + margin / 2) * scale
    · exact Or.inl hlo
    · right
      change (thermal + margin / 4) * scale ≤ short ω
      linarith [lt_of_not_ge hlo]
  have hlo : μ.real low ≤ Real.exp (-field * (margin * scale / 2)) := by
    calc
      _ ≤ Real.exp (-(-field) * ((thermal + margin / 2) * scale)) * mgf total μ (-field) :=
        measure_le_le_exp_mul_mgf _ (neg_nonpos.mpr hfield) htotalInt
      _ ≤ Real.exp (-(-field) * ((thermal + margin / 2) * scale)) *
          Real.exp (-field * ((thermal + margin) * scale)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hhi : μ.real high ≤ Real.exp (-fieldShort * (margin * scale / 8)) := by
    calc
      _ ≤ Real.exp (-fieldShort * ((thermal + margin / 4) * scale)) * mgf short μ fieldShort :=
        measure_ge_le_exp_mul_mgf _ hfieldShort hshortInt
      _ ≤ Real.exp (-fieldShort * ((thermal + margin / 4) * scale)) *
          Real.exp (fieldShort * ((thermal + margin / 8) * scale)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ μ.real (low ∪ high) := measureReal_mono hsub
    _ ≤ μ.real low + μ.real high := measureReal_union_le low high
    _ ≤ _ := add_le_add hlo hhi

theorem probeCount_lowerTail_of_softCount {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (count softCount : Ω → ℝ)
    {density : ℝ} (hcount : ∀ ω, softCount ω ≤ count ω)
    (hint : Integrable (fun ω ↦ Real.exp ((-1 : ℝ) * softCount ω)) μ)
    (hmgf : mgf softCount μ (-1) ≤ Real.exp (-density)) :
    μ.real {ω | count ω ≤ density / 2} ≤ Real.exp (-density / 2) := by
  have hsub : {ω | count ω ≤ density / 2} ⊆ {ω | softCount ω ≤ density / 2} :=
    fun ω hω ↦ (hcount ω).trans hω
  calc
    _ ≤ μ.real {ω | softCount ω ≤ density / 2} := measureReal_mono hsub
    _ ≤ Real.exp (-(-1 : ℝ) * (density / 2)) * mgf softCount μ (-1) :=
      measure_le_le_exp_mul_mgf _ (by norm_num) hint
    _ ≤ Real.exp (-(-1 : ℝ) * (density / 2)) * Real.exp (-density) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The static-field variational lower bound and the energy cost of the cut
tilt yield the instantaneous count estimate in the cold regime. `loss` is
the entropy cost at unit tilt and `gradientCost` is its kinetic coefficient. -/
theorem probeCount_lowerTail_of_cutTilt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (count softCount : Ω → ℝ)
    (logLaplace : ℝ → ℝ) {excessEnergy weightedDensity barrier loss field gradientCost : ℝ}
    (hcount : ∀ ω, softCount ω ≤ count ω)
    (hint : Integrable (fun ω ↦ Real.exp ((-1 : ℝ) * softCount ω)) μ)
    (hlog : mgf softCount μ (-1) ≤ Real.exp (logLaplace 1))
    (hconvex : ConvexOn ℝ (Set.Icc 0 1) logLaplace) (hzero : logLaplace 0 ≤ 0)
    (hderiv : HasDerivAt logLaplace (-weightedDensity) 1)
    (hstatic : barrier ≤ excessEnergy + field * weightedDensity)
    (htilt : excessEnergy ≤ loss + gradientCost * weightedDensity)
    (hcost : 0 < field + gradientCost) :
    μ.real {ω | count ω ≤ ((barrier - loss) / (field + gradientCost)) / 2} ≤
      Real.exp (-((barrier - loss) / (field + gradientCost)) / 2) := by
  have hdensity : (barrier - loss) / (field + gradientCost) ≤ weightedDensity := by
    apply (div_le_iff₀ hcost).mpr
    linarith
  apply probeCount_lowerTail_of_softCount μ count softCount hcount hint
  apply hlog.trans
  apply Real.exp_le_exp.mpr
  simpa using logWeight_le_of_derivative (show (0 : ℝ) < 1 by norm_num)
    hconvex hzero hderiv (neg_le_neg hdensity)

end BoseEinstein
