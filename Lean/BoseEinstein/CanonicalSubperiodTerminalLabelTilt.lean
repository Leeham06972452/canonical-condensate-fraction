import BoseEinstein.CanonicalSubperiodTerminalUnaryReplacement
import BoseEinstein.DeletionTransportAveragedProjection

/-! # The exact and one-body terminal weights on one physical deletion fibre -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable {b : Box} (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

variable (t : SubperiodRemainderTag b) (a : SubperiodTerminalAssignment t) (q : ℝ)

local notation "Pos" => Torus b.side
local notation "Y" => SubperiodRemainderFibre b t
local notation "W" => fun p ↦ subperiodTerminalAssignmentWeight v l hr radius regularity clearance
  anchorCap visitorCap baseline fill t p a q
local notation "delete" => canonicalSubperiodTerminalAssignmentDeletion b v l hr radius regularity
  clearance anchorCap visitorCap baseline fill t a q
local notation "prob" => fun Q p ↦ subperiodTerminalActualCellProbability v l hr radius regularity clearance
  anchorCap visitorCap baseline fill t p a q Q

theorem measurable_subperiodTerminalActualCellProbability (Q : Set Pos) :
    Measurable (prob Q : Y → ℝ) := by
  let w (p : Y × Pos) := (W p.1 p.2).toReal
  have hw : Measurable w :=
    (measurable_subperiodTerminalAssignmentWeight_joint v l hr radius regularity clearance anchorCap
      visitorCap baseline fill t a q).ennreal_toReal
  have hI (μ : Measure Pos) [SFinite μ] : Measurable (fun p : Y ↦ ∫ x, w (p, x) ∂μ) :=
    (hw.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hEq : (prob Q : Y → ℝ) =
      fun p ↦ (∫ x in Q, w (p, x)) / ∫ x, w (p, x) := by
    funext p
    exact integral_div _ _
  rw [hEq]
  exact (hI (volume.restrict Q)).div (hI volume)

private theorem subperiodTerminalActualCellProbability_mem_Icc (Q : Set Pos)
    (p : Y) (hInt : Integrable (fun x ↦ (W p x).toReal) volume) :
    prob Q p ∈ Icc (0 : ℝ) 1 := by
  let f (x : Pos) := (W p x).toReal
  let Z := ∫ x, f x
  have h₀ : ∀ x, 0 ≤ f x := fun _ ↦ ENNReal.toReal_nonneg
  change (∫ x in Q, f x / Z) ∈ Icc (0 : ℝ) 1
  rw [integral_div]
  have hN : 0 ≤ Z := integral_nonneg h₀
  refine ⟨div_nonneg (integral_nonneg h₀) hN, ?_⟩
  by_cases hz : Z = 0
  · simp [hz]
  · exact (div_le_one (lt_of_le_of_ne hN (Ne.symm hz))).mpr
      (setIntegral_le_integral hInt (Filter.Eventually.of_forall h₀))

set_option maxHeartbeats 900000 in
/-- The exact single-label terminal-cell measure is the true deleted
outer law tilted by the conditional cell probability. -/
theorem canonicalSubperiodTerminalAssignmentDeletion_eq_tilt (hl : 0 < l)
    (Q : Set Pos) (hQ : MeasurableSet Q)
    (hInt : ∀ p : Y, Integrable (fun x ↦ (W p x).toReal) volume) :
    delete Q = (delete univ).withDensity (fun p ↦ ENNReal.ofReal (prob Q p)) := by
  have hW : Measurable (fun y : Y × Pos ↦ W y.1 y.2) :=
    measurable_subperiodTerminalAssignmentWeight_joint v l hr radius regularity clearance anchorCap
      visitorCap baseline fill t a q
  let Z (p : Y) := ∫⁻ x, W p x
  have hZ : Measurable Z := hW.lintegral_prod_right' (ν := volume)
  have hProb : Measurable (fun p : Y ↦ ENNReal.ofReal (prob Q p)) :=
    (measurable_subperiodTerminalActualCellProbability v l hr radius regularity clearance anchorCap
      visitorCap baseline fill t a q Q).ennreal_ofReal
  rw [canonicalSubperiodTerminalAssignmentDeletion_eq_withDensity b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl t a q Q hQ,
    canonicalSubperiodTerminalAssignmentDeletion_eq_withDensity b v l hr radius regularity clearance
      anchorCap visitorCap baseline fill hl t a q univ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [← withDensity_mul _ hZ hProb]
  congr 1
  funext p
  let f (x : Pos) := (W p x).toReal
  have hf₀ (x : Pos) : 0 ≤ f x := ENNReal.toReal_nonneg
  have hEnn (x : Pos) : ENNReal.ofReal (f x) = W p x := ENNReal.ofReal_toReal
    (subperiodTerminalAssignmentWeight_ne_top v l hr radius regularity clearance anchorCap visitorCap
      baseline fill hl t p a q x)
  have hJ : Z p = ENNReal.ofReal (∫ x, f x) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hInt p) (Filter.Eventually.of_forall hf₀)]
    exact lintegral_congr (fun x ↦ (hEnn x).symm)
  have hQ' : (∫⁻ x in Q, W p x) = ENNReal.ofReal (∫ x in Q, f x) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hInt p).integrableOn (Filter.Eventually.of_forall hf₀)]
    exact lintegral_congr (fun x ↦ (hEnn x).symm)
  change _ = Z p * ENNReal.ofReal (prob Q p)
  rw [hJ, hQ']
  have hE : prob Q p = (∫ x in Q, f x) / ∫ x, f x := integral_div _ _
  rw [hE, ← ENNReal.ofReal_mul (integral_nonneg hf₀)]
  by_cases hz : (∫ x, f x) = 0
  · rw [hz, zero_mul, show (∫ x in Q, f x) = 0 from le_antisymm
      ((setIntegral_le_integral (hInt p) (Filter.Eventually.of_forall hf₀)).trans_eq hz) (integral_nonneg hf₀)]
  · rw [mul_comm, div_mul_cancel₀ _ hz]

local notation "unaryProb" => fun width Q p ↦ ∫ x in Q,
  subperiodTerminalRetainedUnaryDensity v hr radius regularity clearance anchorCap visitorCap
    baseline fill t p a width x

/-- A single terminal-label measure used for transport. It samples the
actual unconditioned deleted outer law and weights by the paired unary
probability of the terminal cell. -/
def canonicalSubperiodTerminalAssignmentUnaryDeletion (width : ℝ) (Q : Set Pos) (B : Set Y)
    (scale : ℝ≥0∞) : Measure Y :=
  scale • ((delete univ).restrict B).withDensity (fun p ↦ ENNReal.ofReal (unaryProb width Q p))

set_option maxHeartbeats 1050000 in
/-- Total variation of the actual and unary-weighted single-label
projections is the conditional error times their common unweighted
deleted outer mass. -/
theorem canonicalSubperiodTerminalAssignmentDeletion_totalVariation_le
    (hl : 0 < l) (Q : Set Pos) (hQ : MeasurableSet Q) (B : Set Y) (hB : MeasurableSet B)
    (width : ℝ) (hInt : ∀ p : Y, Integrable (fun x ↦ (W p x).toReal) volume)
    (hMeas : Measurable (unaryProb width Q : Y → ℝ))
    [IsFiniteMeasure (delete univ)]
    (hUnary : ∀ᵐ p ∂(delete univ).restrict B, unaryProb width Q p ∈ Icc (0 : ℝ) 1)
    {ε : ℝ}
    (hErr : ∀ᵐ p ∂(delete univ).restrict B, |prob Q p - unaryProb width Q p| ≤ ε) :
    let ν := (delete univ).restrict B
    let P := (delete Q).restrict B
    let P' := canonicalSubperiodTerminalAssignmentUnaryDeletion v l hr radius regularity clearance
      anchorCap visitorCap baseline fill t a q width Q B 1
    ∃ (hP : IsFiniteMeasure P) (hP' : IsFiniteMeasure P'),
      (@Measure.toSignedMeasure Y _ P hP - @Measure.toSignedMeasure Y _ P' hP').totalVariation univ ≤
        ENNReal.ofReal (ε * ν.real univ) := by
  intro ν P P'
  let f := prob Q
  let g := unaryProb width Q
  have hf₀ (p : Y) : f p ∈ Icc (0 : ℝ) 1 :=
    subperiodTerminalActualCellProbability_mem_Icc v l hr radius regularity clearance anchorCap
      visitorCap baseline fill t a q Q p (hInt p)
  have hf := measurable_subperiodTerminalActualCellProbability v l hr radius regularity clearance
    anchorCap visitorCap baseline fill t a q Q
  have hfI : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_of_nonneg (hf₀ p).1]; exact (hf₀ p).2)
  have hgI : Integrable g ν := Integrable.of_bound hMeas.aestronglyMeasurable 1 (by
    filter_upwards [hUnary] with p hp
    rw [Real.norm_of_nonneg hp.1]
    exact hp.2)
  have hP : P = ν.withDensity (fun p ↦ ENNReal.ofReal (f p)) := by
    unfold P ν
    rw [canonicalSubperiodTerminalAssignmentDeletion_eq_tilt v l hr radius regularity clearance
      anchorCap visitorCap baseline fill t a q hl Q hQ hInt, restrict_withDensity hB]
  have hP' : P' = ν.withDensity (fun p ↦ ENNReal.ofReal (g p)) := by
    unfold P' canonicalSubperiodTerminalAssignmentUnaryDeletion
    rw [one_smul]
  have hPf : IsFiniteMeasure P := hP ▸ isFiniteMeasure_withDensity_ofReal hfI.2
  have hP'f : IsFiniteMeasure P' := hP' ▸ isFiniteMeasure_withDensity_ofReal hgI.2
  have hS : P.toSignedMeasure = ν.withDensityᵥ f := by
    rw [← deletion_withDensity_toSignedMeasure hfI (Filter.Eventually.of_forall fun p ↦ (hf₀ p).1)]
    ext S hS
    simp only [Measure.toSignedMeasure_apply_measurable hS, measureReal_def, hP]
  have hS' : P'.toSignedMeasure = ν.withDensityᵥ g := by
    rw [← deletion_withDensity_toSignedMeasure hgI (hUnary.mono fun _ h ↦ h.1)]
    ext S hS
    simp only [Measure.toSignedMeasure_apply_measurable hS, measureReal_def, hP']
  refine ⟨hPf, hP'f, ?_⟩
  rw [hS, hS', deletionTotalVariation_withDensityVec_eq hfI hgI]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∫ _ : Y, ε ∂ν := integral_mono_ae (hfI.sub hgI).abs (integrable_const _) hErr
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]

end
end BoseEinstein
