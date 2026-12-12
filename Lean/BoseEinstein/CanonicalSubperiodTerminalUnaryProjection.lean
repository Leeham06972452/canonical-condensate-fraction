import BoseEinstein.CanonicalSubperiodTerminalUnaryAggregate

/-! # The canonical unary approximation is a sum of physical label laws -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

open private measurable_subperiodRemainder_mk lintegral_canonicalSubperiodRemainderReference
  from BoseEinstein.OpenArmCanonicalSubperiodRemainderMeasure

noncomputable section

variable {b : Box} (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Pos" => Torus b.side
local notation "Ω" => SubperiodRemainder b
local notation "W" => subperiodTerminalAssignmentWeight v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "unary" => subperiodTerminalRetainedUnaryDensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "raw" => subperiodTerminalRetainedUnaryRaw v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "labelLaw" => canonicalSubperiodTerminalAssignmentUnaryDeletion v l hr radius regularity
  clearance anchorCap visitorCap baseline fill

set_option maxHeartbeats 1100000 in
private theorem terminalAssignmentUnaryDeletion_eq_withDensity (hl : 0 < l)
    (t : SubperiodRemainderTag b) (a : SubperiodTerminalAssignment t)
    (q width : ℝ) (Q : Set Pos) (B : Set (SubperiodRemainderFibre b t)) (hB : MeasurableSet B)
    (hInt : ∀ p ∈ B, Integrable (fun x ↦ (W t p a q x).toReal) volume) :
    labelLaw t a q width Q B 1 = (subperiodRemainderFibreReference b l hr t).withDensity
      (B.indicator (fun p ↦ ENNReal.ofReal ((∫ x, (W t p a q x).toReal) *
        ∫ x in Q, unary t p a width x))) := by
  let Y := SubperiodRemainderFibre b t
  let joint (p : Y × Pos) := W t p.1 a q p.2
  have hj : Measurable joint :=
    measurable_subperiodTerminalAssignmentWeight_joint v l hr radius regularity clearance anchorCap
      visitorCap baseline fill t a q
  let Z (p : Y) := ∫⁻ x, joint (p, x)
  have hZ : Measurable Z := hj.lintegral_prod_right' (ν := volume)
  let U (p : Y) := ∫ x in Q, unary t p a width x
  have hU : Measurable U := measurable_subperiodTerminalUnaryCellProbability t a v hr radius regularity
    clearance anchorCap visitorCap baseline fill width Q
  unfold canonicalSubperiodTerminalAssignmentUnaryDeletion
  rw [one_smul, canonicalSubperiodTerminalAssignmentDeletion_eq_withDensity b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl t a q univ MeasurableSet.univ, Measure.restrict_univ,
    restrict_withDensity hB, ← withDensity_indicator hB]
  change ((subperiodRemainderFibreReference b l hr t).withDensity (B.indicator Z)).withDensity
    (fun p ↦ ENNReal.ofReal (U p)) = _
  rw [← withDensity_mul _ (hZ.indicator hB) hU.ennreal_ofReal]
  congr 1
  funext p
  by_cases hp : p ∈ B
  · simp only [Pi.mul_apply, indicator_of_mem hp]
    let f (x : Pos) := (W t p a q x).toReal
    have hF (x : Pos) : ENNReal.ofReal (f x) = W t p a q x := ENNReal.ofReal_toReal
      (subperiodTerminalAssignmentWeight_ne_top v l hr radius regularity clearance anchorCap visitorCap
        baseline fill hl t p a q x)
    have hZeq : Z p = ENNReal.ofReal (∫ x, f x) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hInt p hp)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
      exact lintegral_congr fun x ↦ (hF x).symm
    rw [hZeq, ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]
  · simp only [Pi.mul_apply, indicator_of_notMem hp, zero_mul]

set_option maxHeartbeats 1000000 in
private theorem terminalAssignmentUnaryDeletionSum_eq_withDensity (hl : 0 < l)
    (keep : SubperiodTerminalRetention b)
    (hKeep : ∀ t (a : SubperiodTerminalAssignment t), MeasurableSet {p | a ∈ keep t p})
    (t : SubperiodRemainderTag b) (q width : ℝ) (Q : Set Pos)
    (hInt : ∀ p : SubperiodRemainderFibre b t, ∀ a ∈ keep t p,
      Integrable (fun x ↦ (W t p a q x).toReal) volume)
    (hRaw : ∀ p : SubperiodRemainderFibre b t, ∀ a ∈ keep t p, Integrable (raw t p a width) volume) :
    (∑ a : SubperiodTerminalAssignment t, labelLaw t a q width Q {p | a ∈ keep t p} 1) =
      (subperiodRemainderFibreReference b l hr t).withDensity
        (fun p ↦ ENNReal.ofReal (∑ a ∈ keep t p, (∫ x, (W t p a q x).toReal) *
          ∫ x in Q, unary t p a width x)) := by
  let Y := SubperiodRemainderFibre b t
  let Z (a : SubperiodTerminalAssignment t) (p : Y) := ∫ x, (W t p a q x).toReal
  let U (a : SubperiodTerminalAssignment t) (p : Y) := ∫ x in Q, unary t p a width x
  let w (a : SubperiodTerminalAssignment t) (p : Y) := Z a p * U a p
  let E (a : SubperiodTerminalAssignment t) := {p : Y | a ∈ keep t p}
  have hZ (a : SubperiodTerminalAssignment t) : Measurable (Z a) :=
    ((measurable_subperiodTerminalAssignmentWeight_joint v l hr radius regularity clearance anchorCap
      visitorCap baseline fill t a q).ennreal_toReal.stronglyMeasurable.integral_prod_right'
        (ν := volume)).measurable
  have hw (a : SubperiodTerminalAssignment t) :
      Measurable ((E a).indicator (ENNReal.ofReal ∘ w a)) :=
    ((hZ a).mul (measurable_subperiodTerminalUnaryCellProbability t a v hr radius regularity clearance
      anchorCap visitorCap baseline fill width Q)).ennreal_ofReal.indicator (hKeep t a)
  have hEq (p : Y) : ENNReal.ofReal (∑ a ∈ keep t p, w a p) =
      ∑ a : SubperiodTerminalAssignment t, (E a).indicator (ENNReal.ofReal ∘ w a) p := by
    have hw₀ (a : SubperiodTerminalAssignment t) (ha : a ∈ keep t p) : 0 ≤ w a p :=
      mul_nonneg (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
        (subperiodTerminalUnaryCellProbability_mem_Icc t a v hr radius regularity clearance anchorCap
          visitorCap baseline fill width Q p (hRaw p a ha)).1
    rw [ENNReal.ofReal_sum_of_nonneg hw₀, ← Finset.filter_univ_mem (keep t p), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    change (if p ∈ E a then ENNReal.ofReal (w a p) else 0) = _
    by_cases hp : p ∈ E a
    · rw [ite_eq_left hp, indicator_of_mem hp]
      rfl
    · rw [ite_eq_right hp, indicator_of_notMem hp]
  ext A hA
  rw [Measure.finsetSum_apply, withDensity_apply _ hA,
    show (fun p : Y ↦ ENNReal.ofReal (∑ a ∈ keep t p, w a p)) = _ from funext hEq,
    lintegral_finsetSum _ (fun a _ ↦ hw a)]
  apply Finset.sum_congr rfl
  intro a _
  rw [terminalAssignmentUnaryDeletion_eq_withDensity v l hr radius regularity clearance anchorCap
    visitorCap baseline fill hl t a q width Q (E a) (hKeep t a) (fun p ha ↦ hInt p a ha),
    withDensity_apply _ hA]
  rfl

set_option maxHeartbeats 1400000 in
/-- The probability-weighted environment construction and the explicit
unary approximation in the rectangle comparison give the identical
measure on physically observed tagged remainders. -/
theorem canonicalSubperiodTerminalUnaryRemainderMeasure_eq_labelSum (hl : 0 < l) (T : Temperature)
    (keep : SubperiodTerminalRetention b)
    (hKeep : ∀ t (a : SubperiodTerminalAssignment t), MeasurableSet {p | a ∈ keep t p})
    (q width : ℝ) {α : ℝ} (hα : 0 < α) (Q : Set Pos) (hVol : 0 < (volume : Measure Pos).real Q)
    (hInt : ∀ p : Ω, ∀ a ∈ keep p.1 p.2, Integrable (fun x ↦ (W p.1 p.2 a q x).toReal) volume)
    (hRaw : ∀ p : Ω, ∀ a ∈ keep p.1 p.2, Integrable (raw p.1 p.2 a width) volume) :
    let scale := (ENNReal.ofReal (α * (volume : Measure Pos).real Q))⁻¹
    canonicalSubperiodTerminalUnaryRemainderMeasure v l hr radius regularity clearance anchorCap visitorCap
      baseline fill T keep q width α Q =
      scale • (((ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
        (b.particles.factorial : ℝ≥0∞)⁻¹ * (b.particles.factorial : ℝ≥0∞)⁻¹) •
        ∑ t : SubperiodRemainderTag b,
          (∑ a : SubperiodTerminalAssignment t, labelLaw t a q width Q {p | a ∈ keep t p} 1).map (Sigma.mk t)) := by
  intro scale
  let κ := canonicalSubperiodRemainderReference b l hr v T
  let D := α * (volume : Measure Pos).real Q
  have hD : 0 < D := mul_pos hα hVol
  let W₀ (p : Ω) := ∑ a ∈ keep p.1 p.2, (∫ x, (W p.1 p.2 a q x).toReal) *
    ∫ x in Q, unary p.1 p.2 a width x
  let g := ENNReal.ofReal ∘ W₀
  have hW : Measurable W₀ := by
    have he : W₀ = fun p ↦ canonicalSubperiodTerminalUnaryRemainderDensity v l hr radius regularity clearance
        anchorCap visitorCap baseline fill keep q width α Q p * D := by
      funext p
      exact (div_mul_cancel₀ (W₀ p) hD.ne').symm
    rw [he]
    exact (measurable_canonicalSubperiodTerminalUnaryRemainderDensity v l hr radius regularity clearance
      anchorCap visitorCap baseline fill keep hKeep q width α Q).mul_const D
  have hg : Measurable g := hW.ennreal_ofReal
  have hBase : κ.withDensity g =
      (((ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
        (b.particles.factorial : ℝ≥0∞)⁻¹ * (b.particles.factorial : ℝ≥0∞)⁻¹) •
        ∑ t : SubperiodRemainderTag b,
          (∑ a : SubperiodTerminalAssignment t, labelLaw t a q width Q {p | a ∈ keep t p} 1).map (Sigma.mk t)) := by
    ext A hA
    rw [Measure.smul_apply, Measure.finsetSum_apply, withDensity_apply _ hA, ← lintegral_indicator hA,
      lintegral_canonicalSubperiodRemainderReference b l hr v T _ (hg.indicator hA)]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    let e : SubperiodRemainderFibre b t → Ω := Sigma.mk t
    have he := measurable_subperiodRemainder_mk b t
    rw [Measure.map_apply he hA, terminalAssignmentUnaryDeletionSum_eq_withDensity v l hr radius
      regularity clearance anchorCap visitorCap baseline fill hl keep hKeep t q width Q
      (fun p ↦ hInt ⟨t, p⟩) (fun p ↦ hRaw ⟨t, p⟩), withDensity_apply _ (he hA),
      ← lintegral_indicator (he hA)]
    apply lintegral_congr
    intro p
    change A.indicator g (e p) = (e ⁻¹' A).indicator (g ∘ e) p
    by_cases hp : e p ∈ A
    · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ e ⁻¹' A from hp)]
      rfl
    · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ e ⁻¹' A from hp)]
  rw [← hBase, ← withDensity_smul _ hg]
  unfold canonicalSubperiodTerminalUnaryRemainderMeasure
  congr 1
  funext p
  change ENNReal.ofReal (W₀ p / D) = (ENNReal.ofReal D)⁻¹ * ENNReal.ofReal (W₀ p)
  rw [ENNReal.ofReal_div_of_pos hD, div_eq_mul_inv, mul_comm]

end
end BoseEinstein
