import BoseEinstein.WarmTransportHeldUnaryMarginal
import BoseEinstein.WarmTransportOrderedTerminalIntensity
import BoseEinstein.WarmTransportHeldTerminalMean

/-! Exact terminal hits and the ordinary unary intensity on the same held stratum. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1900000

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

open private warmTransportHeldUnary_integral_pos from BoseEinstein.WarmTransportHeldUnaryMarginal

omit [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm] in
private theorem warmTransportHeldEvent_selection (sites : Set X) {a : Held} (ha : a ∈ event sites) :
    ∀ j : RemainingArm F, t.selection j = true → j.val.1 ∉ G := by
  let split := s.warmTransportSplitFreezeRecord t G hRoot
  let z := (s.splitRootExposed t.root).symm (a.2, ((split).symm (a.1, fun _ ↦ 0)).1.1)
  have h : s.warmTransportRetainedMovingSet t r sites z = G := ha
  intro j hj
  rw [← h]
  exact s.warmTransportRetainedMovingSet_notMem_of_selected t r sites z j hj

/-- The hit comparison holds on the actual retained stratum for any Markov
version of the held conditional. The error uses the number of home labels. -/
theorem ae_warmTransportHeldHitSum_sub_unary_le (q : ℝ) (home sites : Set X)
    {U : Set X} (hU : MeasurableSet U) (hClear : 0 ≤ clearance) (hClearR : clearance ≤ r)
    (κ : Kernel Held Pos) (hκ : κ =ᵐ[heldMarginal[q, sites]] deletionExteriorConditional ρ (w q))
    {M : ℝ} (hM₀ : 0 ≤ M)
    (hEnvelope : ∀ᵐ a ∂heldMarginal[q, sites], ∀ i ∈ labels home a, ∀ᵐ x ∂(volume : Measure X), norm i (a, x) ≤ M)
    (hSmall : M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3)) < 1) :
    ∀ᵐ a ∂heldMarginal[q, sites],
      |(∑ i ∈ labels home a, (κ a).real {u | u i ∈ U}) -
        ∑ i ∈ labels home a, ∫ x in U, norm i (a, x)| ≤
      ((labels home a).card : ℝ) * (M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))) := by
  by_cases hSelected : ∀ j : RemainingArm F, t.selection j = true → j.val.1 ∉ G
  · have hPart := s.ae_warmTransportHeldGibbs_partition_pos t mark hRoot hFrozen v r reg clearance cap visitors fill hSelected q
    have hExact := s.warmTransportOrderedClosedRouteConditional_ae_eq_gibbs t mark hRoot v r reg clearance cap visitors
      fill hFrozen hSelected q
    filter_upwards [hκ, ae_restrict_of_ae hPart, ae_restrict_of_ae hExact, hEnvelope] with a hVer ha hGibbs hM
    rw [hVer, hGibbs, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ labels home a, |((ρ).withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ
          (deletionCompleteGibbsWeight bad (raw a)) u))).real {u | u i ∈ U} - ∫ x in U, norm i (a, x)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ labels home a, M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3)) :=
        Finset.sum_le_sum fun i hi ↦ s.warmTransportHeldGibbsCoordinateHit_sub_unary_le t mark hRoot hFrozen v r reg
          clearance cap visitors fill a i hU hClear hClearR hM₀ (hM i hi) ha hSmall
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  · have hEmpty : event sites = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun a ha ↦ hSelected (warmTransportHeldEvent_selection s t mark hRoot r sites ha)
    simp [hEmpty]

/-- A home of diameter at most `50r` contains at most the original anchor cap
of ordered labels at almost every held record in the actual retained stratum. -/
theorem ae_card_warmTransportHeldHomeLabels_le (q : ℝ) (home sites : Set X)
    (hHome : ∀ x ∈ home, ∀ y ∈ home, torusDistance b.side x y ≤ 50 * r) :
    ∀ᵐ a ∂heldMarginal[q, sites], (labels home a).card ≤ cap := by
  by_cases hSelected : ∀ j : RemainingArm F, t.selection j = true → j.val.1 ∉ G
  · have hPart := s.ae_warmTransportHeldGibbs_partition_pos t mark hRoot hFrozen v r reg clearance cap visitors fill hSelected q
    filter_upwards [ae_restrict_of_ae hPart] with a ha
    by_cases h : (labels home a).Nonempty
    · obtain ⟨i, hi⟩ := h
      have hAnchorMem (j : Fin (m + 1)) (hj : j ∈ labels home a) : anchor a j ∈ home :=
        (Finset.mem_filter.mp hj).2
      have hSub : labels home a ⊆ deletionTorusAnchorNeighbors b.side (anchor a) (50 * r) i :=
        fun j hj ↦ (mem_deletionTorusAnchorNeighbors ..).mpr (hHome _ (hAnchorMem i hi) _ (hAnchorMem j hj))
      have hPos := warmTransportHeldUnary_integral_pos s t mark hRoot hFrozen v r reg clearance cap visitors fill a i ha
      obtain ⟨x, hx⟩ : ∃ x, raw a i x ≠ 0 := by
        by_contra! hZero
        exact hPos.ne' (by simp [hZero])
      exact (Finset.card_le_card hSub).trans
        (s.card_warmTransportHeldAnchorNeighbors_le t mark hRoot hFrozen v r reg clearance cap visitors fill a i x hx)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
      exact Nat.zero_le _
  · have hEmpty : event sites = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun a ha ↦ hSelected (warmTransportHeldEvent_selection s t mark hRoot r sites ha)
    simp [hEmpty]

/-- The physical intensity from ordinary unaries is within the local
excluded-ball error of the exact held terminal count per unit marking volume. -/
theorem ae_warmTransportHeldIntensity_sub_exact_le (q α : ℝ) (home sites : Set X)
    {U : Set X} (hU : MeasurableSet U) (hDenom : 0 < α * (volume : Measure X).real U)
    (hClear : 0 ≤ clearance) (hClearR : clearance ≤ r)
    (κ : Kernel Held Pos) (hκ : κ =ᵐ[heldMarginal[q, sites]] deletionExteriorConditional ρ (w q))
    {M : ℝ} (hM₀ : 0 ≤ M)
    (hEnvelope : ∀ᵐ a ∂heldMarginal[q, sites], ∀ i ∈ labels home a, ∀ᵐ x ∂(volume : Measure X), norm i (a, x) ≤ M)
    (hSmall : M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3)) < 1) :
    ∀ᵐ a ∂heldMarginal[q, sites],
      |deletionEndpointIntensity (μ := volume) (labels home a) U α (fun i x ↦ norm i (a, x)) -
        (∑ i ∈ labels home a, (κ a).real {u | u i ∈ U}) / (α * (volume : Measure X).real U)| ≤
      ((labels home a).card : ℝ) * (M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))) /
        (α * (volume : Measure X).real U) := by
  filter_upwards [s.ae_warmTransportHeldHitSum_sub_unary_le t mark hRoot hFrozen v r reg clearance cap visitors fill
    q home sites hU hClear hClearR κ hκ hM₀ hEnvelope hSmall] with a ha
  rw [deletionEndpointIntensity, ← sub_div, abs_div, abs_of_pos hDenom, abs_sub_comm]
  exact div_le_div_of_nonneg_right ha hDenom.le

end
end BoseEinstein.OpenArmWholePeriodStitch
