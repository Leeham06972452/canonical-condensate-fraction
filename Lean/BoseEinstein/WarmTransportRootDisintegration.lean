import BoseEinstein.WarmTransportCanonicalUnaryError
import BoseEinstein.WarmTransportClosedPositiveLaw
import BoseEinstein.DeletionTransportExteriorConditional

/-! Disintegration of the actual selected closed law at its original distinguished mark. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "split" => s.splitRootFreezeRecord t.frozen t.root
local notation "μ" => s.rootRemovedFreezeRecordMeasure t.frozen t.root
local notation "ν" => s.warmTransportClosedSelectionReference t.frozen
local notation "law" => s.warmTransportPhysicalClosedRecordLaw t.frozen v r reg clearance cap visitors fill
local notation "W" => fun q (p : Z × X) ↦ s.openRootPositiveBranchWeight t v (Prod.snd p) (Prod.snd p)
  r reg clearance cap visitors fill q t.selection (Prod.fst p)
local notation "f" => fun q p ↦ ENNReal.toReal (W q p)

set_option maxHeartbeats 950000 in
/-- Splitting the original physical mark from the selected closed law
leaves the exact two-coordinate diagonal density on the branch prior. -/
theorem map_warmTransportPhysicalClosedRecordLaw_splitRoot (q : ℝ) :
    ((law q t.selection).map split) = ((μ).prod volume).withDensity (W q) := by
  let _ : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite _
  let _ : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite _
  have hSplit : MeasurePreserving split ν ((μ).prod volume) :=
    s.measurePreserving_splitRootFreezeRecord t.frozen t.root t.root_unfrozen
  have hW : Measurable (W q) := s.measurable_openRootPositiveBranchWeight_diagonal t v r reg clearance cap visitors fill q
  have hEq : s.warmTransportClosedSelectionWeight t.frozen v r reg clearance cap visitors fill q t.selection =
      (W q) ∘ split := funext fun p ↦
    (s.openRootPositiveBranchWeight_splitRootFreezeRecord_eq_closed v r reg clearance cap visitors fill t p q).symm
  change ((ν).withDensity _).map split = _
  rw [hEq]
  exact map_withDensity_comp_of_preserving hSplit hW

private theorem integrable_warmTransportRootDiagonalWeight {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    Integrable (f q) ((μ).prod volume) := by
  obtain ⟨C, hC, hBound⟩ := s.exists_warm_openRootPositiveBranchWeight_bound t v r reg clearance cap visitors fill hq hq₁
  have hW : Measurable (W q) := s.measurable_openRootPositiveBranchWeight_diagonal t v r reg clearance cap visitors fill q
  refine (integrable_const C.toReal).mono' hW.ennreal_toReal.aestronglyMeasurable ?_
  exact Eventually.of_forall fun p ↦ (Real.norm_of_nonneg ENNReal.toReal_nonneg).symm ▸
    ENNReal.toReal_mono hC (hBound p.2 p.2 p.1)

set_option maxHeartbeats 1550000 in
/-- With its original closed mass normalized, the selected branch
disintegrates into the actual root-removed marginal and the exact
conditional density of the surviving mark position. -/
theorem map_normalized_warmTransportPhysicalClosedRecordLaw_splitRoot
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hMass : 0 < law q t.selection univ) :
    (((law q t.selection univ)⁻¹ • law q t.selection).map split) =
      deletionExteriorMeasure μ volume (f q) ⊗ₘ deletionExteriorConditional volume (f q) := by
  let _ : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite _
  have hW : Measurable (W q) := s.measurable_openRootPositiveBranchWeight_diagonal t v r reg clearance cap visitors fill q
  have hF : Measurable (f q) := hW.ennreal_toReal
  have hInt := s.integrable_warmTransportRootDiagonalWeight t v r reg clearance cap visitors fill hq hq₁
  obtain ⟨C, hC, hBound⟩ := s.exists_warm_openRootPositiveBranchWeight_bound t v r reg clearance cap visitors fill hq hq₁
  have hFR (p : Z × X) : ENNReal.ofReal (f q p) = W q p :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top hC (hBound p.2 p.2 p.1))
  have hMap := s.map_warmTransportPhysicalClosedRecordLaw_splitRoot t v r reg clearance cap visitors fill q
  have hPart : law q t.selection univ = ENNReal.ofReal (∫ p, f q p ∂(μ).prod volume) := by
    have h := congrArg (fun m : Measure (Z × X) ↦ m univ) hMap
    rw [Measure.map_apply (split).measurable MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    rw [h]
    exact (lintegral_congr (fun p ↦ (hFR p).symm)).trans
      (ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)).symm
  have hp : 0 < ∫ p, f q p ∂(μ).prod volume := ENNReal.ofReal_pos.mp (hPart ▸ hMass)
  rw [Measure.map_smul _ (split).measurable.aemeasurable, hMap, hPart,
    ← withDensity_smul _ hW, deletionExteriorMeasure_compProd μ volume hF (fun _ ↦ ENNReal.toReal_nonneg) hInt]
  congr 1
  funext p
  change (ENNReal.ofReal (∫ p, f q p ∂(μ).prod volume))⁻¹ * W q p =
    ENNReal.ofReal (f q p / (∫ p, f q p ∂(μ).prod volume))
  rw [← hFR p, ← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), div_eq_inv_mul]

set_option maxHeartbeats 1150000 in
omit [Fintype s.Exposed] in
/-- The actual conditional kernel sees a terminal hit with exactly the
normalized diagonal section probability used by the warm one-site error. -/
theorem warmTransportRootConditionalProbability_real {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (z : Z) (Q : Set X) (hQ : MeasurableSet Q) :
    (deletionExteriorConditional volume (f q) z).real Q =
      ∫ x in Q, deletionNormalizedDensity volume (fun x ↦ f q (z, x)) x := by
  have hW : Measurable (W q) := s.measurable_openRootPositiveBranchWeight_diagonal t v r reg clearance cap visitors fill q
  obtain ⟨C, hC, hBound⟩ := s.exists_warm_openRootPositiveBranchWeight_bound t v r reg clearance cap visitors fill hq hq₁
  let g (x : X) := f q (z, x)
  have hG : Integrable g volume := (integrable_const C.toReal).mono'
    (hW.ennreal_toReal.comp measurable_prodMk_left).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (Real.norm_of_nonneg ENNReal.toReal_nonneg).symm ▸
      ENNReal.toReal_mono hC (hBound x x z))
  have hNonneg (x : X) : 0 ≤ deletionNormalizedDensity volume g x :=
    div_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
  have hInt : Integrable (deletionNormalizedDensity volume g) ((volume : Measure X).restrict Q) :=
    (hG.div_const _).integrableOn
  rw [deletionExteriorConditional_apply volume hW.ennreal_toReal, Measure.real_def, withDensity_apply _ hQ]
  change (∫⁻ x in Q, ENNReal.ofReal (deletionNormalizedDensity volume g x)).toReal = _
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hNonneg),
    ENNReal.toReal_ofReal (integral_nonneg hNonneg)]

end
end BoseEinstein.OpenArmWholePeriodStitch
