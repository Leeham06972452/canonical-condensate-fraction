import BoseEinstein.CanonicalSubperiodTerminalRetention
import BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss
import BoseEinstein.OpenArmEndpointSelectionBounds

/-! # Integrability of the physical terminal profiles in finite volume -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private exists_freeTorusHeatKernel_fixedSide_bound from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss

noncomputable section

variable (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (fill : SubperiodSplitArm b)

local notation "X" => Torus b.side
local notation "I" => Fin b.particles
local notation "Ω" => SubperiodRemainder b
local notation "retained" => canonicalSubperiodTerminalRetainedDensity v l hr radius regularity
  clearance anchorCap visitorCap baseline fill

private theorem subperiodSplitFrozenInteraction_le_one (hl : 0 < l)
    (root : I) (τ σ : Equiv.Perm I) (F : Finset I) (z : SubperiodSplitFrozenArray b root F) :
    subperiodSplitFrozenInteraction b root r fill τ σ v l z ≤ 1 := by
  let pieces (d : Fin 2) := subperiodArmPieces F d (subperiodCanonicalAssignment τ σ d)
    (subperiodSplitTrajectory b root r) (measurable_subperiodSplitTrajectory b root r)
  have hPieces (d : Fin 2) : (pieces d).factor subperiodArmInterval v r (.inl ()) z (fun _ ↦ fill) ≤ 1 :=
    (pieces d).factor_le_one subperiodArmInterval v r (.inl ()) z (fun _ ↦ fill)
  have hExterior (d : Fin 2) : interactionPathWeight b v l (subperiodOpenRootExterior b root z.1 d) ≤ 1 :=
    interactionPathWeight_le_one b v hl.le _
  exact mul_le_one' (mul_le_one' (hExterior 0) (hExterior 1)) (mul_le_one' (hPieces 0) (hPieces 1))

private theorem subperiodSplitPositiveBranchBase_le_free (hl : 0 < l)
    (t : SubperiodRemainderTag b) (a : SubperiodTerminalAssignment t)
    (z : SubperiodSplitFrozenArray b t.1 t.frozen) (x : X) :
    subperiodSplitPositiveBranchBase b t.1 v l hr a.1.val a.2.val t.frozen radius regularity
      clearance anchorCap visitorCap baseline fill t.root_not_mem_frozen x x z ≤
      subperiodSplitHeat b t.1 a.1.val a.2.val x x l r z.1 := by
  rw [subperiodSplitPositiveBranchBase_eq_actual]
  have hInteraction := subperiodSplitFrozenInteraction_le_one b v l (r := r) fill hl t.1 a.1.val a.2.val t.frozen z
  have hMass (j : RemainingArm t.frozen) :
      subperiodSplitTestedArmMeasure b t.1 v a.1.val a.2.val t.frozen hr x x radius regularity clearance
        anchorCap visitorCap baseline Finset.univ fill z j univ ≤ 1 :=
    subperiodSplitTestedArmMeasure_univ_le_one b t.1 v a.1.val a.2.val t.frozen hr x x radius regularity
      clearance anchorCap visitorCap baseline Finset.univ fill z j
  have hProduct : (∏ j : RemainingArm t.frozen,
      subperiodSplitTestedArmMeasure b t.1 v a.1.val a.2.val t.frozen hr x x radius regularity clearance
        anchorCap visitorCap baseline Finset.univ fill z j univ) ≤ 1 := by
    simpa only [Finset.prod_const_one] using
      Finset.prod_le_prod (g := fun _ : RemainingArm t.frozen ↦ (1 : ℝ≥0∞)) (fun j _ ↦ hMass j)
  refine (mul_le_mul' (indicator_le_self' (fun _ _ ↦ bot_le) _) hProduct).trans ?_
  rw [mul_one]
  exact (mul_le_mul' le_rfl hInteraction).trans_eq (mul_one _)

private theorem exists_subperiodSplitHeat_fixedSide_bound (hl : 0 < l) (hr : 0 < r) :
    ∃ H : ℝ≥0∞, H ≠ ∞ ∧ ∀ (root : I) (τ σ : Equiv.Perm I) (x y : X)
      (z : SubperiodSplitRecord b root), subperiodSplitHeat b root τ σ x y l r z ≤ H := by
  obtain ⟨L₀, hL₀, hL⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side hl
  obtain ⟨R₀, hR₀, hR⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side hr
  let H₀ := (∏ _ : I, L₀) * ∏ _ : I, R₀
  let H := H₀ * H₀
  have hH₀ : H₀ ≠ ∞ := ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ ↦ hL₀)
    (ENNReal.prod_ne_top fun _ _ ↦ hR₀)
  have hH : H ≠ ∞ := ENNReal.mul_ne_top hH₀ hH₀
  have hLPart (a : LabelledEndpoints b) :
      bridgeEndpointKernel b l (fun _ ↦ 1) a ≤ ∏ _ : I, L₀ := by
    rw [bridgeEndpointKernel_const_one_eq_prod]
    exact Finset.prod_le_prod fun i _ ↦ hL (a.1 i) (a.2 i)
  have hRPart (a : LabelledEndpoints b) :
      bridgeEndpointKernel b r (fun _ ↦ 1) a ≤ ∏ _ : I, R₀ := by
    rw [bridgeEndpointKernel_const_one_eq_prod]
    exact Finset.prod_le_prod fun i _ ↦ hR (a.1 i) (a.2 i)
  refine ⟨H, hH, ?_⟩
  intro root τ σ x y z
  unfold subperiodSplitHeat subperiodEndpointHeat subperiodHalfHeat H H₀
  exact mul_le_mul' (mul_le_mul' (hLPart _) (hRPart _)) (mul_le_mul' (hLPart _) (hRPart _))

set_option maxHeartbeats 700000 in
private theorem subperiodAssignmentBounds (hl : 0 < l) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    ∃ B : ∀ t : SubperiodRemainderTag b, SubperiodTerminalAssignment t → ℝ≥0∞,
      (∀ t a, B t a ≠ ∞) ∧
      ∀ t p a x, subperiodTerminalAssignmentWeight v l hr radius regularity clearance anchorCap
        visitorCap baseline fill t p a q x ≤ B t a := by
  classical
  obtain ⟨H, hH, hHBound⟩ := exists_subperiodSplitHeat_fixedSide_bound b l hl hr
  let B (t : SubperiodRemainderTag b) (a : SubperiodTerminalAssignment t) :=
    H * ENNReal.ofReal ((2 : ℝ) ^ Fintype.card (CanonicalSubperiodPair.Edge a.1.val a.2.val t.frozen) *
      (q ^ Fintype.card (RemainingArm t.frozen))⁻¹)
  have hB (t : SubperiodRemainderTag b) (a : SubperiodTerminalAssignment t) : B t a ≠ ∞ :=
    ENNReal.mul_ne_top hH ENNReal.ofReal_ne_top
  have hAssign (t : SubperiodRemainderTag b) (p : SubperiodRemainderFibre b t)
      (a : SubperiodTerminalAssignment t) (x : X) :
      subperiodTerminalAssignmentWeight v l hr radius regularity clearance anchorCap visitorCap baseline
        fill t p a q x ≤ B t a := by
    let z := subperiodTerminalSplitRecord t p
    let m := subperiodSplitCutoffModel b t.1 v hr a.1.val a.2.val t.frozen radius regularity clearance
      anchorCap visitorCap baseline fill z
    have hHeat := hHBound t.1 a.1.val a.2.val x x z.1
    have hBase := (subperiodSplitPositiveBranchBase_le_free b v l hr radius regularity clearance anchorCap
      visitorCap baseline fill hl t a z x).trans hHeat
    have hSel := m.abs_selectionWeight_le hq hq₁ t.selection
      (subperiodSplitObservedEndpoints b t.1 t.frozen x x z)
    unfold subperiodTerminalAssignmentWeight subperiodSplitPositiveBranchWeight
    exact mul_le_mul' hBase (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hSel))
  exact ⟨B, hB, hAssign⟩

set_option maxHeartbeats 800000 in
/-- At fixed box and cut times, the retained endpoint profiles are
uniformly bounded by free heat and the finite selection expansion. -/
theorem exists_canonicalSubperiodTerminalRetainedDensity_bound (hl : 0 < l)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (keep : SubperiodTerminalRetention b) (p : Ω) (x : X),
      retained keep q p x ≤ C := by
  classical
  obtain ⟨B, hB, hAssign⟩ := subperiodAssignmentBounds b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl hq hq₁
  let profile (t : SubperiodRemainderTag b) : ℝ := ∑ a : SubperiodTerminalAssignment t, (B t a).toReal
  have hProfile (t : SubperiodRemainderTag b) : 0 ≤ profile t :=
    Finset.sum_nonneg fun a _ ↦ ENNReal.toReal_nonneg (a := B t a)
  let C : ℝ := ∑ t : SubperiodRemainderTag b, profile t
  have hC : 0 ≤ C := Finset.sum_nonneg fun t _ ↦ hProfile t
  refine ⟨C, hC, ?_⟩
  intro keep p x
  calc
    retained keep q p x ≤ ∑ a ∈ keep p.1 p.2, (B p.1 a).toReal := by
      unfold canonicalSubperiodTerminalRetainedDensity
      exact Finset.sum_le_sum fun a _ ↦ ENNReal.toReal_mono (hB p.1 a) (hAssign p.1 p.2 a x)
    _ ≤ profile p.1 := by
      unfold profile
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ ↦
        ENNReal.toReal_nonneg (a := B p.1 a))
    _ ≤ C := Finset.single_le_sum (f := profile) (fun t _ ↦ hProfile t) (Finset.mem_univ p.1)

/-- Both the endpoint integral and its canonical environment average
are integrable for every measurable retention event in finite volume. -/
theorem canonicalSubperiodTerminalRetainedDensity_integrable_measure (hl : 0 < l)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (keep : SubperiodTerminalRetention b)
    (hKeep : ∀ t (a : SubperiodTerminalAssignment t), MeasurableSet {p | a ∈ keep t p})
    (μ : Measure X) [IsFiniteMeasure μ] :
    let κ := canonicalSubperiodRemainderReference b l hr v T
    (∀ p, Integrable (retained keep q p) μ) ∧
      Integrable (fun p ↦ ∫ x, retained keep q p x ∂μ) κ := by
  intro κ
  let _ : IsFiniteMeasure κ := isFiniteMeasure_canonicalSubperiodRemainderReference b l hr v T hl hZ
  obtain ⟨C, _, hBound⟩ := exists_canonicalSubperiodTerminalRetainedDensity_bound b v l hr radius regularity
    clearance anchorCap visitorCap baseline fill hl hq hq₁
  have hMeas := measurable_canonicalSubperiodTerminalRetainedDensity v l hr radius regularity clearance
    anchorCap visitorCap baseline fill keep hKeep q
  have hNonneg := canonicalSubperiodTerminalRetainedDensity_nonneg v l hr radius regularity clearance
    anchorCap visitorCap baseline fill keep q
  have hI (p : Ω) : Integrable (retained keep q p) μ := by
    apply (integrable_const C).mono' (hMeas.comp measurable_prodMk_left).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (hNonneg p x)).symm ▸ hBound keep p x
  refine ⟨hI, ?_⟩
  apply (integrable_const (μ.real univ * C)).mono' hMeas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_of_nonneg (integral_nonneg (hNonneg p))]
  exact (integral_mono (hI p) (integrable_const _) (hBound keep p)).trans_eq
    (by simp [smul_eq_mul])

theorem canonicalSubperiodTerminalRetainedDensity_integrable (hl : 0 < l)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (keep : SubperiodTerminalRetention b)
    (hKeep : ∀ t (a : SubperiodTerminalAssignment t), MeasurableSet {p | a ∈ keep t p})
    (Q : Set X) (hQ : (volume : Measure X) Q ≠ 0) :
    let μ := terminalEndpointMeasure volume Q
    let κ := canonicalSubperiodRemainderReference b l hr v T
    (∀ p, Integrable (retained keep q p) μ) ∧
      Integrable (fun p ↦ ∫ x, retained keep q p x ∂μ) κ := by
  let _ : IsProbabilityMeasure (terminalEndpointMeasure volume Q) := isProbabilityMeasure_terminalEndpointMeasure volume hQ
  exact canonicalSubperiodTerminalRetainedDensity_integrable_measure b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl T hZ hq hq₁ keep hKeep _

end
end BoseEinstein
