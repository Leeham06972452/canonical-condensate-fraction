import BoseEinstein.CanonicalSubperiodTerminalUnaryMeasurable

/-! # The unary terminal approximation on the canonical tagged remainder -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

open private measurable_subperiodRemainder_of_fibres from BoseEinstein.OpenArmCanonicalSubperiodRemainderMeasure
open private subperiodTerminalActualCellProbability_mem_Icc from BoseEinstein.CanonicalSubperiodTerminalLabelTilt

noncomputable section

variable {b : Box} (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Pos" => Torus b.side
local notation "Ω" => SubperiodRemainder b
local notation "W" => subperiodTerminalAssignmentWeight v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "retained" => canonicalSubperiodTerminalRetainedDensity v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "prob" => subperiodTerminalActualCellProbability v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "raw" => subperiodTerminalRetainedUnaryRaw v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "unary" => subperiodTerminalRetainedUnaryDensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill

/-- The unary-probability tilt of each physical unrestricted deletion
fibre, added on the common tagged remainder and normalized by the
marking rate and terminal volume. -/
def canonicalSubperiodTerminalUnaryRemainderDensity (keep : SubperiodTerminalRetention b)
    (q width α : ℝ) (Q : Set Pos) (p : Ω) : ℝ :=
  (∑ a ∈ keep p.1 p.2, (∫ x, (W p.1 p.2 a q x).toReal) *
    ∫ x in Q, unary p.1 p.2 a width x) / (α * (volume : Measure Pos).real Q)

local notation "approx" => canonicalSubperiodTerminalUnaryRemainderDensity v l hr radius
  regularity clearance anchorCap visitorCap baseline fill

set_option maxHeartbeats 1000000 in
theorem measurable_canonicalSubperiodTerminalUnaryRemainderDensity
    (keep : SubperiodTerminalRetention b)
    (hKeep : ∀ t (a : SubperiodTerminalAssignment t), MeasurableSet {p | a ∈ keep t p})
    (q width α : ℝ) (Q : Set Pos) : Measurable (approx keep q width α Q) := by
  apply measurable_subperiodRemainder_of_fibres b
  intro t
  let Y := SubperiodRemainderFibre b t
  let Z (a : SubperiodTerminalAssignment t) (p : Y) := ∫ x, (W t p a q x).toReal
  let w (a : SubperiodTerminalAssignment t) (p : Y) := Z a p * ∫ x in Q, unary t p a width x
  have hZ (a : SubperiodTerminalAssignment t) : Measurable (Z a) :=
    ((measurable_subperiodTerminalAssignmentWeight_joint v l hr radius regularity clearance anchorCap
      visitorCap baseline fill t a q).ennreal_toReal.stronglyMeasurable.integral_prod_right'
        (ν := volume)).measurable
  have hw (a : SubperiodTerminalAssignment t) : Measurable (w a) :=
    (hZ a).mul (measurable_subperiodTerminalUnaryCellProbability t a v hr radius regularity clearance
      anchorCap visitorCap baseline fill width Q)
  let f (p : Y) := ∑ a : SubperiodTerminalAssignment t, {z | a ∈ keep t z}.indicator (w a) p
  have hf : Measurable f := Finset.measurable_sum _ fun a _ ↦ (hw a).indicator (hKeep t a)
  have hEq : (fun p : Y ↦ approx keep q width α Q ⟨t, p⟩) =
      fun p ↦ f p / (α * (volume : Measure Pos).real Q) := by
    funext p
    change (∑ a ∈ keep t p, w a p) / _ = _
    congr 1
    rw [← Finset.filter_univ_mem (keep t p), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    change (if p ∈ {z : Y | a ∈ keep t z} then w a p else 0) = _
    by_cases hp : p ∈ {z : Y | a ∈ keep t z}
    · rw [ite_eq_left hp, indicator_of_mem hp]
    · rw [ite_eq_right hp, indicator_of_notMem hp]
  rw [hEq]
  exact hf.div_const _

private theorem integral_retained_eq_integral_assignment_sum (keep : SubperiodTerminalRetention b)
    (q : ℝ) (Q : Set Pos) (p : Ω)
    (hI : ∀ a ∈ keep p.1 p.2, Integrable (fun x ↦ (W p.1 p.2 a q x).toReal) volume) :
    (∫ x in Q, retained keep q p x) = ∑ a ∈ keep p.1 p.2, ∫ x in Q, (W p.1 p.2 a q x).toReal := by
  unfold canonicalSubperiodTerminalRetainedDensity
  exact integral_finsetSum _ (fun a ha ↦ (hI a ha).integrableOn)

private theorem weighted_actualCellProbability_eq (t : SubperiodRemainderTag b)
    (p : SubperiodRemainderFibre b t) (a : SubperiodTerminalAssignment t)
    (q : ℝ) (Q : Set Pos)
    (hI : Integrable (fun x ↦ (W t p a q x).toReal) volume) :
    (∫ x, (W t p a q x).toReal) * prob t p a q Q = ∫ x in Q, (W t p a q x).toReal := by
  let f (x : Pos) := (W t p a q x).toReal
  let Z := ∫ x, f x
  have h₀ (x : Pos) : 0 ≤ f x := ENNReal.toReal_nonneg
  change Z * (∫ x in Q, f x / Z) = ∫ x in Q, f x
  rw [integral_div]
  by_cases hz : Z = 0
  · rw [hz, zero_mul]
    exact (le_antisymm ((setIntegral_le_integral hI (Filter.Eventually.of_forall h₀)).trans_eq hz)
      (integral_nonneg h₀)).symm
  · rw [mul_comm, div_mul_cancel₀ _ hz]

variable (T : Temperature)
local notation "κ" => canonicalSubperiodRemainderReference b l hr v T

/-- The positive approximation used by the terminal rectangle theorem. -/
def canonicalSubperiodTerminalUnaryRemainderMeasure (keep : SubperiodTerminalRetention b)
    (q width α : ℝ) (Q : Set Pos) : Measure Ω :=
  (κ).withDensity (fun p ↦ ENNReal.ofReal (approx keep q width α Q p))

set_option maxHeartbeats 1500000 in
/-- The canonical approximate marginal satisfies the rectangle
comparison's signed total-variation estimate. The only replacement
error is the uniform per-section error times the physical unrestricted
retained mass, divided by the marking rate and terminal volume. -/
theorem canonicalSubperiodTerminalUnaryRemainderMeasure_totalVariation_le
    (keep : SubperiodTerminalRetention b)
    (hKeep : ∀ t (a : SubperiodTerminalAssignment t), MeasurableSet {p | a ∈ keep t p})
    (q width : ℝ) {α : ℝ} (hα : 0 < α) (Q : Set Pos)
    (hVol : 0 < (volume : Measure Pos).real Q)
    (hExactInt : ∀ p : Ω, ∀ a ∈ keep p.1 p.2, Integrable (fun x ↦ (W p.1 p.2 a q x).toReal) volume)
    (hRawInt : ∀ p : Ω, ∀ a ∈ keep p.1 p.2, Integrable (raw p.1 p.2 a width) volume)
    (hMass : Integrable (fun p : Ω ↦ ∫ x, retained keep q p x) κ)
    {ε : ℝ}
    (hErr : ∀ᵐ p : Ω ∂κ, ∀ a ∈ keep p.1 p.2, (0 < ∫ x, (W p.1 p.2 a q x).toReal) →
      |prob p.1 p.2 a q Q - ∫ x in Q, unary p.1 p.2 a width x| ≤ ε) :
    let P := canonicalSubperiodTerminalUnaryRemainderMeasure v l hr radius regularity clearance
      anchorCap visitorCap baseline fill T keep q width α Q
    let fMass := fun p : Ω ↦ (∫ x, retained keep q p x ∂terminalEndpointMeasure volume Q) / α
    ∃ hP : IsFiniteMeasure P,
      SignedMeasure.totalVariation ((κ).withDensityᵥ fMass - @Measure.toSignedMeasure Ω _ P hP) univ ≤
        ENNReal.ofReal (ε / (α * (volume : Measure Pos).real Q) * (∫ p, (∫ x, retained keep q p x) ∂κ)) := by
  intro P fMass
  let D := α * (volume : Measure Pos).real Q
  have hD : 0 < D := mul_pos hα hVol
  let μ := (volume : Measure Pos)
  let exact (p : Ω) := (∫ x in Q, retained keep q p x) / D
  let app := approx keep q width α Q
  let all (p : Ω) := ∫ x, retained keep q p x
  let Z (p : Ω) (a : SubperiodTerminalAssignment p.1) := ∫ x, (W p.1 p.2 a q x).toReal
  let U (p : Ω) (a : SubperiodTerminalAssignment p.1) := ∫ x in Q, unary p.1 p.2 a width x
  have h₀ (p : Ω) (x : Pos) : 0 ≤ retained keep q p x :=
    canonicalSubperiodTerminalRetainedDensity_nonneg v l hr radius regularity clearance
      anchorCap visitorCap baseline fill keep q p x
  have hZ₀ (p : Ω) (a : SubperiodTerminalAssignment p.1) : 0 ≤ Z p a :=
    integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
  have hU (p : Ω) (a : SubperiodTerminalAssignment p.1) (ha : a ∈ keep p.1 p.2) :
      U p a ∈ Icc (0 : ℝ) 1 :=
    subperiodTerminalUnaryCellProbability_mem_Icc p.1 a v hr radius regularity clearance
      anchorCap visitorCap baseline fill width Q p.2 (hRawInt p a ha)
  have hExactInt' (p : Ω) : Integrable (retained keep q p) volume :=
    integrable_finsetSum _ (hExactInt p)
  have hAll (p : Ω) : all p = ∑ a ∈ keep p.1 p.2, Z p a := by
    exact integral_finsetSum _ (hExactInt p)
  have hE₀ (p : Ω) : 0 ≤ exact p := div_nonneg (integral_nonneg (h₀ p)) hD.le
  have hA₀ (p : Ω) : 0 ≤ app p :=
    div_nonneg (Finset.sum_nonneg fun a ha ↦ mul_nonneg (hZ₀ p a) (hU p a ha).1) hD.le
  have hEBound (p : Ω) : exact p ≤ all p / D :=
    div_le_div_of_nonneg_right (setIntegral_le_integral (hExactInt' p)
      (Filter.Eventually.of_forall (h₀ p))) hD.le
  have hABound (p : Ω) : app p ≤ all p / D := by
    rw [hAll]
    apply div_le_div_of_nonneg_right _ hD.le
    exact Finset.sum_le_sum fun a ha ↦ mul_le_of_le_one_right (hZ₀ p a) (hU p a ha).2
  have hR : Measurable (fun p : Ω × Pos ↦ retained keep q p.1 p.2) :=
    measurable_canonicalSubperiodTerminalRetainedDensity v l hr radius regularity clearance
      anchorCap visitorCap baseline fill keep hKeep q
  have hExact : Measurable exact :=
    (hR.stronglyMeasurable.integral_prod_right' (ν := μ.restrict Q)).measurable.div_const _
  have hApp : Measurable app := measurable_canonicalSubperiodTerminalUnaryRemainderDensity v l hr
    radius regularity clearance anchorCap visitorCap baseline fill keep hKeep q width α Q
  have hEI : Integrable exact κ := (hMass.div_const D).mono_nonneg hExact.aestronglyMeasurable
    (Filter.Eventually.of_forall hE₀) (Filter.Eventually.of_forall hEBound)
  have hAI : Integrable app κ := (hMass.div_const D).mono_nonneg hApp.aestronglyMeasurable
    (Filter.Eventually.of_forall hA₀) (Filter.Eventually.of_forall hABound)
  have hAvg : fMass = exact := by
    funext p
    change (∫ x, retained keep q p x ∂terminalEndpointMeasure μ Q) / α = _
    rw [terminalEndpointMeasure, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
    change ((μ.real Q)⁻¹ * ∫ x in Q, retained keep q p x) / α = _
    unfold exact D
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hPoint : ∀ᵐ p ∂κ, |exact p - app p| ≤ (ε / D) * all p := by
    filter_upwards [hErr] with p hp
    have hE : (∫ x in Q, retained keep q p x) =
        ∑ a ∈ keep p.1 p.2, Z p a * prob p.1 p.2 a q Q := by
      rw [integral_retained_eq_integral_assignment_sum v l hr radius regularity clearance
        anchorCap visitorCap baseline fill keep q Q p (hExactInt p)]
      exact Finset.sum_congr rfl fun a ha ↦ (weighted_actualCellProbability_eq v l hr radius
        regularity clearance anchorCap visitorCap baseline fill p.1 p.2 a q Q (hExactInt p a ha)).symm
    change |((∫ x in Q, retained keep q p x) / D) -
      (∑ a ∈ keep p.1 p.2, Z p a * U p a) / D| ≤ _
    rw [hE, ← sub_div, abs_div, abs_of_pos hD, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    calc
      _ ≤ (∑ a ∈ keep p.1 p.2, |Z p a * (prob p.1 p.2 a q Q - U p a)|) / D :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hD.le
      _ ≤ (∑ a ∈ keep p.1 p.2, Z p a * ε) / D := by
        apply div_le_div_of_nonneg_right _ hD.le
        apply Finset.sum_le_sum
        intro a ha
        rw [abs_mul, abs_of_nonneg (hZ₀ p a)]
        by_cases h : Z p a = 0
        · simp [h]
        · exact mul_le_mul_of_nonneg_left (hp a ha (lt_of_le_of_ne (hZ₀ p a) (Ne.symm h))) (hZ₀ p a)
      _ = _ := by rw [← Finset.sum_mul, ← hAll]; ring
  have hP : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hAI.2
  refine ⟨hP, ?_⟩
  have hP' : P.toSignedMeasure = (κ).withDensityᵥ app :=
    deletion_withDensity_toSignedMeasure hAI (Filter.Eventually.of_forall hA₀)
  rw [hAvg, hP', deletionTotalVariation_withDensityVec_eq hEI hAI]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∫ p, (ε / D) * all p ∂κ :=
      integral_mono_ae (hEI.sub hAI).abs (hMass.const_mul _) hPoint
    _ = _ := integral_const_mul _ _

end
end BoseEinstein
