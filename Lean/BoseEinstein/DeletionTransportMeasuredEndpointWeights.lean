import BoseEinstein.CanonicalSubperiodTerminalCommonEnvironment
import BoseEinstein.DeletionTransportCanonicalRetainedBase
import BoseEinstein.DeletionTransportSubperiodRouteUnary

/-! # The physical endpoint intensity as the route-label sampling law -/

namespace BoseEinstein

open MeasureTheory OpenArmFreezeContext Set
open scoped ENNReal Classical

open private measurable_commonUnary measurable_exterior_gibbs_product
  from BoseEinstein.CanonicalSubperiodTerminalCommonEnvironment
open private measurable_deletionRetainedPositionWeight from BoseEinstein.DeletionTransportRetainedConditional

noncomputable section

variable (b : Box) (v : Interaction) {β : ℝ} (hβ : 0 < β)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Pos" => Torus b.side
local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "Ext[" R "]" => Obs × ({i : Live // i ∉ R} → Pos)
local notation "paired" => canonicalSubperiodPairedArmFactor b v hβ τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "raw" => canonicalSubperiodRouteUnary b v hβ τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "commonUnary" => canonicalSubperiodCommonUnary b v hβ τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "weight" => canonicalSubperiodCommonLabelWeight b v hβ τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill

/-- At a retained cell stratum the endpoint-sampler unary, after
normalization, agrees with the actual route unary masked by the frozen
and exposed positions and given unit mass. -/
theorem canonicalSubperiodCommonUnary_normalized_eq_route (cells : Live → Set Pos) (R : Finset Live)
    (i : R) (hCell : cells i.val = univ) (e : Ext[R])
    (hMass : (∫ x, (paired e.1 i.val x).toReal) ≠ 0) :
    let μ : Measure Pos := volume
    let fixed := (Finset.univ : Finset (F ⊕ {i : Live // i ∉ R}))
    let center := Sum.elim (fun j : F ↦ e.1.1.2 j) e.2
    let mask := deletionRetainedFixedAllowed b.side fixed center clearance
    deletionNormalizedDensity μ (commonUnary cells R i e) =
      deletionNormalizedDensity μ (mask.indicator (raw e.1 i.val)) := by
  intro μ fixed center mask
  let w (x : Pos) := (paired e.1 i.val x).toReal
  let Z := ∫ x, w x ∂μ
  let allowed := canonicalSubperiodFixedAllowed b F clearance e.1
  let outside := deletionRetainedPositionMask R (fun x y : Pos ↦ torusDistance b.side x y ≤ clearance) e.2
  have hMask : mask = outside ∩ allowed := by
    dsimp only [outside, allowed]
    rw [canonicalSubperiodFixedAllowed_eq_routeMask, deletionRetainedPositionMask_torus]
    ext x
    simp only [mask, deletionRetainedFixedAllowed, fixed, Finset.mem_univ, Set.iUnion_true, Set.mem_compl_iff,
      Set.mem_iUnion, Set.mem_inter_iff, center, not_exists]
    constructor
    · intro h
      exact ⟨fun j ↦ h (Sum.inr j), fun j ↦ h (Sum.inl j)⟩
    · rintro ⟨hOut, hF⟩ (j | j)
      · exact hF j
      · exact hOut j
  have hUn : commonUnary cells R i e = mask.indicator w := by
    unfold canonicalSubperiodCommonUnary deletionRetainedPositionUnary canonicalSubperiodCellUnary
    rw [hCell, Set.indicator_univ, hMask, ← Set.indicator_indicator]
    rfl
  have hScaled : mask.indicator w = fun x ↦ Z * mask.indicator (raw e.1 i.val) x := by
    funext x
    by_cases hx : x ∈ mask
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      change w x = Z * (w x / Z)
      rw [← mul_div_assoc, mul_comm Z, mul_div_cancel_right₀ _ hMass]
    · simp only [indicator_of_notMem hx, mul_zero]
  rw [hUn, hScaled]
  exact funext (deletionNormalizedDensity_const_mul μ (mask.indicator _) hMass)

/-- The normalized label weight in the measured terminal sampler is
exactly the route endpoint draw. This identifies its physical eligible
labels and its postmask unary masses, including the common cutoff. -/
theorem canonicalSubperiodCommonLabelWeight_eq_routeProbability
    (cells : Live → Set Pos) (R : Finset Live) (hCell : ∀ i : R, cells i.val = univ)
    (B : R → Set Ext[R]) (e : Ext[R]) {denom : ℝ} (hDenom : denom ≠ 0) (Q : Set Pos)
    (hMass : ∀ i : R, (∫ x, (paired e.1 i.val x).toReal) ≠ 0) (i : R) :
    let μ : Measure Pos := volume
    let fixed := (Finset.univ : Finset (F ⊕ {i : Live // i ∉ R}))
    let center := Sum.elim (fun j : F ↦ e.1.1.2 j) e.2
    let mask := deletionRetainedFixedAllowed b.side fixed center clearance
    let f (i : R) := deletionNormalizedDensity μ (mask.indicator (raw e.1 i.val))
    let labels := Finset.univ.filter (fun i : R ↦ e ∈ B i)
    let w := weight cells R B denom Q
    w i e / deletionLabelWeight w e = deletionEndpointLabelProbability (μ := μ) labels Q f i := by
  intro μ fixed center mask f labels w
  have hUnary (i : R) : deletionNormalizedDensity μ (commonUnary cells R i e) = f i :=
    canonicalSubperiodCommonUnary_normalized_eq_route b v hβ τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill cells R i (hCell i) e (hMass i)
  have hWeight (i : R) : w i e = if i ∈ labels then (∫ x in Q, f i x ∂μ) / denom else 0 := by
    simp only [w, canonicalSubperiodCommonLabelWeight, labels, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Set.indicator_apply]
    by_cases he : e ∈ B i
    · simp only [ite_eq_left he]
      rw [show deletionNormalizedDensity volume (commonUnary cells R i e) = f i from hUnary i]
    · simp only [ite_eq_right he]
  have hSum : deletionLabelWeight w e = (∑ j ∈ labels, ∫ x in Q, f j x ∂μ) / denom := by
    unfold deletionLabelWeight
    simp_rw [hWeight]
    rw [← Finset.sum_filter]
    simp only [labels, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.sum_div]
  rw [hWeight, hSum, deletionEndpointLabelProbability]
  by_cases hi : i ∈ labels
  · rw [ite_eq_left hi, ite_eq_left hi]
    by_cases h : (∑ j ∈ labels, ∫ x in Q, f j x ∂μ) = 0
    · simp [h]
    · field_simp
  · simp [hi]

/-- The measured common-environment intensity cutoff is the same cutoff
as the physical endpoint PMF construction. -/
theorem canonicalSubperiodCommonLabelWeight_sum_eq_routeIntensity
    (cells : Live → Set Pos) (R : Finset Live) (hCell : ∀ i : R, cells i.val = univ)
    (B : R → Set Ext[R]) (e : Ext[R]) (α : ℝ) (Q : Set Pos)
    (hMass : ∀ i : R, (∫ x, (paired e.1 i.val x).toReal) ≠ 0) :
    let μ : Measure Pos := volume
    let denom := α * μ.real Q
    let fixed := (Finset.univ : Finset (F ⊕ {i : Live // i ∉ R}))
    let center := Sum.elim (fun j : F ↦ e.1.1.2 j) e.2
    let mask := deletionRetainedFixedAllowed b.side fixed center clearance
    let f (i : R) := deletionNormalizedDensity μ (mask.indicator (raw e.1 i.val))
    let labels := Finset.univ.filter (fun i : R ↦ e ∈ B i)
    deletionLabelWeight (weight cells R B denom Q) e = deletionEndpointIntensity (μ := μ) labels Q α f := by
  intro μ denom fixed center mask f labels
  let w := weight cells R B denom Q
  have hWeight (i : R) : w i e = if i ∈ labels then (∫ x in Q, f i x ∂μ) / denom else 0 := by
    have hUnary : deletionNormalizedDensity volume (commonUnary cells R i e) = f i :=
      canonicalSubperiodCommonUnary_normalized_eq_route b v hβ τ σ F radius regularity clearance
        anchorCap visitorCap baseline fill cells R i (hCell i) e (hMass i)
    simp only [w, canonicalSubperiodCommonLabelWeight, labels, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Set.indicator_apply]
    by_cases he : e ∈ B i
    · simp only [ite_eq_left he, hUnary]
      rfl
    · simp only [ite_eq_right he]
  change deletionLabelWeight w e = _
  unfold deletionLabelWeight deletionEndpointIntensity
  simp_rw [hWeight]
  rw [← Finset.sum_filter]
  simp only [labels, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.sum_div]

set_option maxHeartbeats 900000 in
/-- The common cell Gibbs kernel agrees pointwise with the physical
retained Gibbs section used for the route changes when the retained
cells carry no position restrictions. -/
theorem canonicalSubperiodCommonCellConditional_eq_retained
    (cells : Live → Set Pos) (hCellsMeas : ∀ i, MeasurableSet (cells i))
    (R : Finset Live) (hCell : ∀ i : R, cells i.val = univ) (e : Ext[R]) :
    let μ : Measure Pos := volume
    let μR := Measure.pi (fun _ : R ↦ μ)
    let bad (x y : Pos) := torusDistance b.side x y ≤ clearance
    let f := canonicalSubperiodCellUnary b v hβ τ σ F radius regularity clearance anchorCap visitorCap baseline fill cells
    let unary := canonicalSubperiodRetainedUnary b v hβ τ σ F radius regularity clearance anchorCap visitorCap baseline fill
    let W := fun p : Ext[R] × (R → Pos) ↦ deletionRetainedPositionWeight R bad (f p.1.1) (p.1.2, p.2)
    deletionExteriorConditional μR W e = deletionExteriorConditional μR (deletionRetainedPositionWeight R bad (unary e.1)) e.2 := by
  intro μ μR bad f unary W
  let H (x y : Pos) : ℝ := if bad x y then 0 else 1
  have hBad : MeasurableSet {p : Pos × Pos | bad p.1 p.2} :=
    measurableSet_le (continuous_torusDistance b.side).measurable measurable_const
  have hH : Measurable (Function.uncurry H) := measurable_const.piecewise hBad measurable_const
  have hW : Measurable W := by
    unfold W deletionRetainedPositionWeight
    exact measurable_exterior_gibbs_product (E := Ext[R]) (J := R) (X := Pos) (fun e i ↦ commonUnary cells R i e) H
      (measurable_commonUnary b v hβ τ σ F radius regularity clearance anchorCap visitorCap baseline fill
        cells hCellsMeas R) hH
  have hRaw (i : Live) : Measurable (unary e.1 i) := by
    have hJoint : Measurable (fun p : Obs × Pos ↦ unary p.1 i p.2) :=
      measurable_canonicalSubperiodRetainedUnary b v hβ τ σ F radius regularity clearance anchorCap
        visitorCap baseline fill i
    have hp : Measurable (fun x : Pos ↦ (e.1, x)) := measurable_const.prodMk measurable_id
    change Measurable ((fun p : Obs × Pos ↦ unary p.1 i p.2) ∘ fun x : Pos ↦ (e.1, x))
    exact hJoint.comp hp
  have hF := measurable_deletionRetainedPositionWeight R bad hBad (unary e.1) hRaw
  have hEq (u : R → Pos) : W (e, u) = deletionRetainedPositionWeight R bad (unary e.1) (e.2, u) := by
    have hUnaries : deletionRetainedPositionUnary R bad (f e.1) e.2 =
        deletionRetainedPositionUnary R bad (unary e.1) e.2 := by
      funext i
      have hi : f e.1 i.val = unary e.1 i.val := by
        simp only [f, canonicalSubperiodCellUnary, hCell i, Set.indicator_univ]
        rfl
      exact congrArg ((deletionRetainedPositionMask R bad e.2).indicator) hi
    change deletionRetainedPositionWeight R bad (f e.1) (e.2, u) = _
    unfold deletionRetainedPositionWeight
    rw [hUnaries]
  let density (g : (R → Pos) → ℝ) :=
    μR.withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity μR g u))
  calc
    deletionExteriorConditional μR W e = density (fun u ↦ W (e, u)) :=
      deletionExteriorConditional_apply μR hW e
    _ = density (fun u ↦ deletionRetainedPositionWeight R bad (unary e.1) (e.2, u)) :=
      congrArg density (funext hEq)
    _ = deletionExteriorConditional μR (deletionRetainedPositionWeight R bad (unary e.1)) e.2 :=
      (deletionExteriorConditional_apply μR hF e.2).symm

end
end BoseEinstein
