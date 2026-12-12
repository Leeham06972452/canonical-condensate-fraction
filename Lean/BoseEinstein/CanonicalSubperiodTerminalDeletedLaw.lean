import BoseEinstein.OpenArmCanonicalSubperiodTaggedDeletionMass
import BoseEinstein.OpenArmCanonicalSubperiodDeletionCells
import BoseEinstein.DeletionTransportProjectedTV

/-! # The actual retained terminal deletion law -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

open private subperiodRemainderFibreReference_eq_assignments from BoseEinstein.OpenArmCanonicalSubperiodTaggedDeletion
open private measurable_subperiodRemainder_mk lintegral_canonicalSubperiodRemainderReference
  from BoseEinstein.OpenArmCanonicalSubperiodRemainderMeasure

noncomputable section

variable (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Pos" => Torus b.side
local notation "Ω" => SubperiodRemainder b
local notation "W" => subperiodTerminalAssignmentWeight v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "retained" => canonicalSubperiodTerminalRetainedDensity v l hr radius regularity clearance
  anchorCap visitorCap baseline fill

/-- The actual selected branch with one full assignment and its
distinguished root in the prescribed terminal cell, after root deletion. -/
def canonicalSubperiodTerminalAssignmentDeletion (t : SubperiodRemainderTag b)
    (a : SubperiodTerminalAssignment t) (q : ℝ) (Q : Set Pos) :
    Measure (SubperiodRemainderFibre b t) :=
  let M := canonicalSubperiodClosedSelectionSummand b v l hr a.1.val a.2.val t.frozen radius
    regularity clearance anchorCap visitorCap baseline fill q t.selection
  let E := {p : SubperiodFrozenMarkExterior b t.frozen × UnfrozenMarkPositions b t.frozen |
    p.2 ⟨t.1, t.root_not_mem_frozen⟩ ∈ Q}
  (M.restrict E).map (Prod.fst ∘ splitCanonicalSubperiodRootBath b t.1 t.frozen t.root_not_mem_frozen)

theorem canonicalSubperiodTerminalAssignmentDeletion_eq_withDensity (hl : 0 < l)
    (t : SubperiodRemainderTag b) (a : SubperiodTerminalAssignment t)
    (q : ℝ) (Q : Set Pos) (hQ : MeasurableSet Q) :
    canonicalSubperiodTerminalAssignmentDeletion b v l hr radius regularity clearance anchorCap visitorCap
      baseline fill t a q Q =
    (subperiodRemainderFibreReference b l hr t).withDensity (fun p ↦ ∫⁻ x in Q, W t p a q x) := by
  have h := map_canonicalSubperiodClosedSelectionSummand_deleteRoot b t.1 t.frozen t.root_not_mem_frozen
    v l hr a.1.val a.2.val radius regularity clearance anchorCap visitorCap baseline fill hl q t.selection Q hQ
  dsimp only at h
  rw [subperiodRemainderFibreReference_eq_assignments b l hr hl t a.1 a.2] at h
  exact h

variable (T : Temperature)

local notation "κ" => canonicalSubperiodRemainderReference b l hr v T
local notation "oneDeletion" => canonicalSubperiodTerminalAssignmentDeletion b v l hr radius regularity
  clearance anchorCap visitorCap baseline fill

/-- The canonical law obtained by deleting the actual distinguished
mark on each retained assignment and forgetting that full assignment.
The retention event may record cells and any other observed bath data. -/
def canonicalSubperiodTerminalRetainedDeletion (keep : SubperiodTerminalRetention b)
    (q : ℝ) (Q : Set Pos) (scale : ℝ≥0∞) : Measure Ω :=
  scale • (((ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
      (b.particles.factorial : ℝ≥0∞)⁻¹ * (b.particles.factorial : ℝ≥0∞)⁻¹) •
    ∑ t : SubperiodRemainderTag b,
      (∑ a : SubperiodTerminalAssignment t, (oneDeletion t a q Q).restrict {p | a ∈ keep t p}).map (Sigma.mk t))

set_option maxHeartbeats 1200000 in
private theorem terminalRetainedDeletionFibre_eq_withDensity (hl : 0 < l)
    (keep : SubperiodTerminalRetention b)
    (hKeep : ∀ t (a : SubperiodTerminalAssignment t), MeasurableSet {p | a ∈ keep t p})
    (t : SubperiodRemainderTag b) (q : ℝ) (Q : Set Pos) (hQ : MeasurableSet Q) :
    (∑ a : SubperiodTerminalAssignment t, (oneDeletion t a q Q).restrict {p | a ∈ keep t p}) =
      (subperiodRemainderFibreReference b l hr t).withDensity
        (fun p ↦ ∫⁻ x in Q, ENNReal.ofReal (retained keep q ⟨t, p⟩ x)) := by
  let Y := SubperiodRemainderFibre b t
  let μ := subperiodRemainderFibreReference b l hr t
  let w (a : SubperiodTerminalAssignment t) (p : Y) := ∫⁻ x in Q, W t p a q x
  let joint (a : SubperiodTerminalAssignment t) (p : Y × Pos) := W t p.1 a q p.2
  have hj (a : SubperiodTerminalAssignment t) : Measurable (joint a) :=
    measurable_subperiodTerminalAssignmentWeight_joint v l hr radius regularity clearance anchorCap
      visitorCap baseline fill t a q
  have hw (a : SubperiodTerminalAssignment t) : Measurable (w a) :=
    (hj a).lintegral_prod_right' (ν := (volume : Measure Pos).restrict Q)
  let C (a : SubperiodTerminalAssignment t) := {p : Y | a ∈ keep t p}
  have hW (p : Y) : (∫⁻ x in Q, ENNReal.ofReal (retained keep q ⟨t, p⟩ x)) =
      ∑ a : SubperiodTerminalAssignment t, (C a).indicator (w a) p := by
    have hM (a : SubperiodTerminalAssignment t) : Measurable (W t p a q) := by
      change Measurable (joint a ∘ Prod.mk p)
      exact (hj a).comp measurable_prodMk_left
    simp_rw [ofReal_canonicalSubperiodTerminalRetainedDensity_eq v l hr radius regularity clearance
      anchorCap visitorCap baseline fill hl keep q]
    rw [lintegral_finsetSum _ (fun a _ ↦ hM a), ← Finset.filter_univ_mem (keep t p), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    change (if p ∈ C a then w a p else 0) = _
    by_cases h : p ∈ C a
    · rw [ite_eq_left h, indicator_of_mem h]
    · rw [ite_eq_right h, indicator_of_notMem h]
  ext A hA
  rw [Measure.finsetSum_apply, withDensity_apply _ hA,
    show (fun p ↦ ∫⁻ x in Q, ENNReal.ofReal (retained keep q ⟨t, p⟩ x)) = _ from funext hW,
    lintegral_finsetSum _ (fun a _ ↦ (hw a).indicator (hKeep t a))]
  apply Finset.sum_congr rfl
  intro a _
  rw [canonicalSubperiodTerminalAssignmentDeletion_eq_withDensity b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl t a q Q hQ, restrict_withDensity (hKeep t a),
    ← withDensity_indicator (hKeep t a), withDensity_apply _ hA]

set_option maxHeartbeats 1200000 in
/-- Integrating the retained diagonal density gives exactly the
physically projected retained submeasure. -/
theorem canonicalSubperiodTerminalRetainedDeletion_eq_withDensity
    (hl : 0 < l) (keep : SubperiodTerminalRetention b)
    (hKeep : ∀ t (a : SubperiodTerminalAssignment t), MeasurableSet {p | a ∈ keep t p})
    (q : ℝ) (Q : Set Pos) (hQ : MeasurableSet Q) (scale : ℝ≥0∞) :
    canonicalSubperiodTerminalRetainedDeletion b v l hr radius regularity clearance anchorCap visitorCap
      baseline fill T keep q Q scale =
      scale • (κ).withDensity (fun p ↦ ∫⁻ x in Q, ENNReal.ofReal (retained keep q p x)) := by
  let g (p : Ω) := ∫⁻ x in Q, ENNReal.ofReal (retained keep q p x)
  have hg : Measurable g :=
    (measurable_canonicalSubperiodTerminalRetainedDensity v l hr radius regularity clearance anchorCap
      visitorCap baseline fill keep hKeep q).ennreal_ofReal.lintegral_prod_right'
  unfold canonicalSubperiodTerminalRetainedDeletion
  congr 1
  ext A hA
  rw [Measure.smul_apply, Measure.finsetSum_apply, withDensity_apply _ hA, ← lintegral_indicator hA,
    lintegral_canonicalSubperiodRemainderReference b l hr v T _ (hg.indicator hA)]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  let e : SubperiodRemainderFibre b t → Ω := Sigma.mk t
  have hE := measurable_subperiodRemainder_mk b t
  rw [Measure.map_apply hE hA, terminalRetainedDeletionFibre_eq_withDensity b v l hr radius regularity
    clearance anchorCap visitorCap baseline fill hl keep hKeep t q Q hQ, withDensity_apply _ (hE hA),
    ← lintegral_indicator (hE hA)]
  apply lintegral_congr
  intro p
  change (e ⁻¹' A).indicator (g ∘ e) p = A.indicator g (e p)
  by_cases hp : e p ∈ A
  · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ e ⁻¹' A from hp)]
    rfl
  · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ e ⁻¹' A from hp)]

local notation "retainedDeletion" => canonicalSubperiodTerminalRetainedDeletion b v l hr radius
  regularity clearance anchorCap visitorCap baseline fill T

/-- Recording extra cells or other observed data gives a genuine
submeasure of the full actual tagged deletion law. -/
theorem canonicalSubperiodTerminalRetainedDeletion_le_tagged
    (hl : 0 < l) (keep : SubperiodTerminalRetention b)
    (hKeep : ∀ t (a : SubperiodTerminalAssignment t), MeasurableSet {p | a ∈ keep t p})
    (q : ℝ) (Q : Set Pos) (hQ : MeasurableSet Q) (scale : ℝ≥0∞) :
    retainedDeletion keep q Q scale ≤ scale • canonicalSubperiodTaggedDeletionMeasure b v l hr radius
      regularity clearance anchorCap visitorCap baseline fill T q Q := by
  rw [canonicalSubperiodTerminalRetainedDeletion_eq_withDensity b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill T hl keep hKeep q Q hQ scale,
    canonicalSubperiodTaggedDeletionMeasure_eq_withDensity b v l hr radius regularity clearance
      anchorCap visitorCap baseline fill hl T q Q hQ]
  gcongr
  exact withDensity_mono (Filter.Eventually.of_forall fun p ↦ lintegral_mono fun x ↦
    ofReal_canonicalSubperiodTerminalRetainedDensity_le_grouped v l hr radius regularity clearance
      anchorCap visitorCap baseline fill keep q p x)

set_option maxHeartbeats 1000000 in
/-- The rectangle theorem's averaged real density is the positive
measure from deleting the actual retained assignments in the terminal
cell, with its prescribed endpoint-volume and marking normalization. -/
theorem canonicalSubperiodTerminalRetainedDeletion_normalized_eq_withDensity
    (hl : 0 < l) (keep : SubperiodTerminalRetention b)
    (hKeep : ∀ t (a : SubperiodTerminalAssignment t), MeasurableSet {p | a ∈ keep t p})
    (q : ℝ) (Q : Set Pos) (hQ : MeasurableSet Q) {ρ : ℝ} (hρ : 0 < ρ)
    (hInt : ∀ p, Integrable (retained keep q p) (terminalEndpointMeasure volume Q)) :
    retainedDeletion keep q Q ((ENNReal.ofReal ρ)⁻¹ * ((volume : Measure Pos) Q)⁻¹) =
      (κ).withDensity (fun p ↦ ENNReal.ofReal
        ((∫ x, retained keep q p x ∂terminalEndpointMeasure volume Q) / ρ)) := by
  let g (p : Ω) := ∫⁻ x in Q, ENNReal.ofReal (retained keep q p x)
  have hg : Measurable g :=
    (measurable_canonicalSubperiodTerminalRetainedDensity v l hr radius regularity clearance anchorCap
      visitorCap baseline fill keep hKeep q).ennreal_ofReal.lintegral_prod_right'
  rw [canonicalSubperiodTerminalRetainedDeletion_eq_withDensity b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill T hl keep hKeep q Q hQ, ← withDensity_smul _ hg]
  congr 1
  funext p
  have hPos := canonicalSubperiodTerminalRetainedDensity_nonneg v l hr radius regularity clearance
    anchorCap visitorCap baseline fill keep q p
  rw [ENNReal.ofReal_div_of_pos hρ,
    ofReal_integral_eq_lintegral_ofReal (hInt p) (Filter.Eventually.of_forall hPos),
    terminalEndpointMeasure, lintegral_smul_measure, smul_eq_mul, div_eq_mul_inv]
  change ((ENNReal.ofReal ρ)⁻¹ * ((volume : Measure Pos) Q)⁻¹) * g p =
    (((volume : Measure Pos) Q)⁻¹ * g p) * (ENNReal.ofReal ρ)⁻¹
  ac_rfl

end
end BoseEinstein
