import BoseEinstein.WarmTransportHeldUnaryComparison
import BoseEinstein.DeletionTransportGibbsCoordinateDomination

/-! Multiplicative clearance comparison for the actual warm terminal intensity. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private integrable_warmTransportHeldUnary warmTransportHeldUnary_integral_pos
  from BoseEinstein.WarmTransportHeldUnaryMarginal
open private warmTransportHeldEvent_selection from BoseEinstein.WarmTransportHeldUnaryComparison

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1950000

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport mark)
  (hFrozen : Disjoint (deletionOrderedRouteSupport mark) t.frozen)
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "G" => deletionOrderedRouteSupport mark
local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "Pos" => Fin (m + 1) → X
local notation "ρ" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))
local notation "ν" => s.warmTransportOrderedHeldMeasure t mark hRoot
local notation "w" => s.warmTransportOrderedClosedRouteWeight t mark hRoot v r reg clearance cap visitors fill
local notation "raw" => s.warmTransportOrderedClosedRouteUnary t mark hRoot v r reg clearance cap visitors fill hFrozen
local notation "norm" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill mark hRoot hFrozen
local notation "anchor" => s.warmTransportOrderedIncomingAnchor t mark hRoot hFrozen
local notation "labels" => s.warmTransportOrderedHomeLabels t mark hRoot hFrozen
local notation "bad" => fun x y ↦ torusDistance b.side x y ≤ clearance
local notation "event" => s.warmTransportClosedRetainedHeldEvent t mark hRoot r
local notation "heldMarginal[" q "," sites "]" => (deletionExteriorMeasure ν ρ (w q)).restrict (event sites)
local notation "loss" M => M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))

/-- Multiplicative control of a physical held Gibbs terminal hit by the
ordinary unilateral mass, using the actual incident anchor cap. -/
theorem warmTransportHeldGibbsCoordinateHit_mul_le_unary
    (a : Held) (i : Fin (m + 1)) {U : Set X} (hU : MeasurableSet U)
    (hClear : 0 ≤ clearance) (hClearR : clearance ≤ r) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ᵐ x ∂(volume : Measure X), norm i (a, x) ≤ M)
    (hPart : 0 < ∫ u, deletionCompleteGibbsWeight bad (raw a) u ∂ρ) :
    (1 - loss M) * ((ρ).withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ
      (deletionCompleteGibbsWeight bad (raw a)) u))).real {u | u i ∈ U} ≤ ∫ x in U, norm i (a, x) := by
  let f := raw a
  let E := deletionTorusAnchorEdges b.side (anchor a) r clearance
  let W := deletionCompleteGibbsWeight bad f
  let B := 4 * Real.pi * clearance ^ 3
  have hN : 0 < ∫ x, f i x :=
    warmTransportHeldUnary_integral_pos s t mark hRoot hFrozen v r reg clearance cap visitors fill a i hPart
  have hLocal (j : Fin (m + 1)) (x : X) (hx : f j x ≠ 0) :
      torusDistance b.side (anchor a j) x ≤ 6 * r :=
    s.torusDistance_le_of_warmTransportOrderedClosedRouteUnary_ne_zero t mark hRoot hFrozen v r reg clearance
      cap visitors fill a j x hx
  have hE : deletionPositionGibbsWeight E f (fun x y ↦ if bad x y then 0 else 1) = W := by
    funext u
    unfold W deletionCompleteGibbsWeight
    convert deletionPositionGibbsWeight_torusAnchorEdges b.side (anchor a) f r clearance hLocal u using 2
    ext e
    simp
  have hCap : (deletionIncidentEdges E i).card ≤ 2 * cap := by
    obtain ⟨x, hx⟩ : ∃ x, f i x ≠ 0 := by
      by_contra! h
      exact hN.ne' (by simp only [h, integral_zero])
    exact card_deletionIncidentEdges_torusAnchorEdges_le_of_anchorCap b.side (anchor a) (hClear.trans hClearR)
      hClearR i (s.card_warmTransportHeldAnchorNeighbors_le t mark hRoot hFrozen v r reg clearance cap visitors fill a i x hx)
  have hBad : MeasurableSet {z : X × X | bad z.1 z.2} :=
    measurableSet_le (continuous_torusDistance b.side).measurable measurable_const
  have hfI : Integrable (f i) volume :=
    integrable_warmTransportHeldUnary s t mark hRoot hFrozen v r reg clearance cap visitors fill a i
  have hf₀ (j : Fin (m + 1)) (x : X) : 0 ≤ f j x := ENNReal.toReal_nonneg
  have hWI : Integrable W ρ := by
    by_contra h
    exact hPart.ne' (integral_undef h)
  have hVol (y : X) : (volume : Measure X).real {x | bad x y} ≤ B := by
    simpa only [B, deletionTorusExclusionBall, torusDistance_comm b.side] using
      volume_deletionTorusExclusionBall_le b.side y hClear
  have hDensity : ∀ᵐ x ∂(volume : Measure X), deletionNormalizedDensity volume (f i) x ≤ M := hM
  have hResult := deletionGibbsCoordinateMarginal_mul_le_unary (volume : Measure X) E f bad i hU hBad
    (fun x y ↦ by rw [torusDistance_comm b.side x y])
    (fun e he ↦ ((mem_deletionTorusAnchorEdges b.side (anchor a) r clearance e).mp he).1)
    hf₀ hfI hN hM₀ hDensity (show 0 ≤ B by positivity) hVol hCap
  change Integrable (deletionPositionGibbsWeight E f (fun x y ↦ if bad x y then 0 else 1)) ρ → _ at hResult
  simp only [hE] at hResult
  exact hResult hWI hPart

/-- On the actual retained stratum the ordinary terminal intensity dominates
the exact hit intensity times the survival factor. The factor is uniform in
the size and placement of the terminal set. -/
theorem ae_warmTransportHeldExactIntensity_mul_le_unary (q α : ℝ) (home sites : Set X)
    {U : Set X} (hU : MeasurableSet U) (hDenom : 0 < α * (volume : Measure X).real U)
    (hClear : 0 ≤ clearance) (hClearR : clearance ≤ r)
    (κ : Kernel Held Pos) (hκ : κ =ᵐ[heldMarginal[q, sites]] deletionExteriorConditional ρ (w q))
    {M : ℝ} (hM₀ : 0 ≤ M)
    (hEnvelope : ∀ᵐ a ∂heldMarginal[q, sites], ∀ i ∈ labels home a, ∀ᵐ x ∂(volume : Measure X), norm i (a, x) ≤ M) :
    ∀ᵐ a ∂heldMarginal[q, sites],
      (1 - loss M) * ((∑ i ∈ labels home a, (κ a).real {u | u i ∈ U}) / (α * (volume : Measure X).real U)) ≤
        deletionEndpointIntensity (μ := volume) (labels home a) U α (fun i x ↦ norm i (a, x)) := by
  by_cases hSelected : ∀ j : RemainingArm F, t.selection j = true → j.val.1 ∉ G
  · have hPart := s.ae_warmTransportHeldGibbs_partition_pos t mark hRoot hFrozen v r reg clearance cap visitors fill hSelected q
    have hExact := s.warmTransportOrderedClosedRouteConditional_ae_eq_gibbs t mark hRoot v r reg clearance cap visitors
      fill hFrozen hSelected q
    filter_upwards [hκ, ae_restrict_of_ae hPart, ae_restrict_of_ae hExact, hEnvelope] with a hVer ha hGibbs hM
    rw [deletionEndpointIntensity, ← mul_div_assoc, Finset.mul_sum, hVer, hGibbs]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi ↦
      s.warmTransportHeldGibbsCoordinateHit_mul_le_unary t mark hRoot hFrozen v r reg clearance cap visitors fill
        a i hU hClear hClearR hM₀ (hM i hi) ha) hDenom.le
  · have hEmpty : event sites = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun a ha ↦ hSelected (warmTransportHeldEvent_selection s t mark hRoot r sites ha)
    simp [hEmpty]

end
end BoseEinstein.OpenArmWholePeriodStitch
