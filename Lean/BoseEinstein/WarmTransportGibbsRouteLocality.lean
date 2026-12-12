import BoseEinstein.DeletionTransportAcceptedTorusMixture
import BoseEinstein.WarmTransportHeldUnaryMarginal

/-! Local capacities in the normalized retained warm Gibbs law. -/

namespace BoseEinstein

open Filter MeasureTheory Set OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

/-- Holding any complement of the selected labels preserves the physical
anchor cap for the exterior centers that can reach the selected supports. -/
theorem ae_deletionRouteLocalCenters_empty_le_of_anchorCap
    {I : Type*} [Fintype I] [DecidableEq I] (L : SideLength) {r : ℝ} (hr : 0 ≤ r)
    (anchor : I → Torus L) (F : (I → Torus L) → ℝ) (hF : Measurable F) (h₀ : ∀ u, 0 ≤ F u)
    (hSupport : ∀ u, F u ≠ 0 → ∀ i, torusDistance L (anchor i) (u i) ≤ 6 * r)
    {cap : ℕ} (hCap : ∀ i, (deletionTorusAnchorNeighbors L anchor (50 * r) i).card ≤ cap)
    (S : Finset I) :
    let split := splitConfinedGroups (fun _ : I ↦ Torus L) S
    let μOut := Measure.pi (fun _ : {i // i ∉ S} ↦ (volume : Measure (Torus L)))
    let μIn := Measure.pi (fun _ : S ↦ (volume : Measure (Torus L)))
    ∀ᵐ y ∂deletionExteriorMeasure μOut μIn (F ∘ split.symm),
      ∀ i : S, (deletionRouteLocalCenters L r S (∅ : Finset Unit) (fun _ ↦ 0) y (anchor i)).card ≤ cap := by
  intro split μOut μIn
  filter_upwards [deletionExteriorMeasure_ae_partition_pos μOut μIn (hF.comp split.symm.measurable)
    (fun w ↦ h₀ (split.symm w))] with y hy i
  obtain ⟨u, hu⟩ : ∃ u, F (split.symm (y, u)) ≠ 0 := by
    by_contra! h
    exact hy.ne' (by simp only [Function.comp_apply, h, integral_zero])
  let near := deletionRouteLocalCenters L r S (∅ : Finset Unit) (fun _ ↦ 0) y (anchor i)
  let label := Sum.elim (fun _ : Unit ↦ i.val) (fun j : {i // i ∉ S} ↦ j.val)
  have hRight (k : Unit ⊕ {i // i ∉ S}) (hk : k ∈ near) : ∃ j, k = Sum.inr j := by
    cases k with
    | inl j => simp [near, deletionRouteLocalCenters] at hk
    | inr j => exact ⟨j, rfl⟩
  apply (Finset.card_le_card_of_injOn label (t := deletionTorusAnchorNeighbors L anchor (50 * r) i)
    ?_ ?_).trans (hCap i)
  · intro k hk
    obtain ⟨j, rfl⟩ := hRight k hk
    have hNear : torusDistance L (anchor i) (y j) ≤ 7 * r := (Finset.mem_filter.mp hk).2
    have hOutside : split.symm (y, u) j = y j := by
      simp [split, splitConfinedGroups, MeasurableEquiv.prodComm, j.property]
    have hChord := hSupport (split.symm (y, u)) hu j
    rw [hOutside] at hChord
    apply (mem_deletionTorusAnchorNeighbors L anchor (50 * r) i j).2
    rw [torusDistance_comm L (anchor j) (y j)] at hChord
    linarith only [hr, hNear, hChord, torusDistance_triangle L (anchor i) (y j) (anchor j)]
  · intro k hk k' hk' he
    obtain ⟨j, rfl⟩ := hRight k hk
    obtain ⟨j', rfl⟩ := hRight k' hk'
    exact congrArg Sum.inr (Subtype.ext he)

namespace OpenArmWholePeriodStitch

open private warmTransportHeldUnary_integral_pos from BoseEinstein.WarmTransportHeldUnaryMarginal

set_option quotPrecheck false
set_option maxHeartbeats 1100000

variable {b : Box} {k n : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "I" => Fin (n + 1)
local notation "Held" => s.WarmTransportOrderedHeld t all hAll
local notation "ρ" => Measure.pi (fun _ : I ↦ (volume : Measure X))
local notation "raw" => s.warmTransportOrderedClosedRouteUnary t all hAll v r reg clearance cap visitors fill hFrozen
local notation "norm" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill all hAll hFrozen
local notation "anchor" => s.warmTransportOrderedIncomingAnchor t all hAll hFrozen
local notation "bad" => fun x y ↦ torusDistance b.side x y ≤ clearance

/-- Normalizing the physical unaries separately leaves the actual retained
Gibbs law unchanged, and its chord supports give both overlap caps. -/
theorem warmTransportHeldGibbs_overlapProperties (a : Held) (hr : 0 ≤ r) {M : ℝ}
    (hM : ∀ i, ∀ᵐ x ∂(volume : Measure X), norm i (a, x) ≤ M)
    (hPart : 0 < ∫ u, deletionCompleteGibbsWeight bad (raw a) u ∂ρ) :
    let f := fun i x ↦ norm i (a, x)
    let F := deletionCompleteGibbsWeight bad f
    let P := (ρ).withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ F u))
    let Praw := (ρ).withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ
      (deletionCompleteGibbsWeight bad (raw a)) u))
    Praw = P ∧ IsProbabilityMeasure P ∧
      DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ f i) ∧
      (∀ i x, f i x ≠ 0 → torusDistance b.side (anchor a i) x ≤ 6 * r) ∧
      (∀ i, (deletionTorusAnchorNeighbors b.side (anchor a) (50 * r) i).card ≤ cap) ∧
      ∀ S : Finset I, ∀ᵐ y ∂deletionExteriorMeasure
          (Measure.pi (fun _ : {i // i ∉ S} ↦ (volume : Measure X)))
          (Measure.pi (fun _ : S ↦ (volume : Measure X)))
          (F ∘ (splitConfinedGroups (fun _ : I ↦ X) S).symm),
        ∀ i : S, (deletionRouteLocalCenters b.side r S (∅ : Finset Unit) (fun _ ↦ 0) y (anchor a i)).card ≤ cap := by
  intro f F P Praw
  let N j := ∫ x, raw a j x
  have hN (j : I) : 0 < N j :=
    warmTransportHeldUnary_integral_pos s t all hAll hFrozen v r reg clearance cap visitors fill a j hPart
  have hRaw (j : I) (x : X) : raw a j x = N j * f j x := by
    change raw a j x = N j * (raw a j x / N j)
    rw [mul_comm, div_mul_cancel₀ _ (hN j).ne']
  have hFactor : deletionCompleteGibbsWeight bad (raw a) = fun u ↦ (∏ j, N j) * F u := by
    funext u
    simp only [deletionCompleteGibbsWeight_eq_indicator, F]
    split_ifs
    · simp only [hRaw, Finset.prod_mul_distrib]
    · rw [mul_zero]
  have hNprod : 0 < ∏ j, N j := Finset.prod_pos fun j _ ↦ hN j
  have hZ : 0 < ∫ u, F u ∂ρ := by
    rw [hFactor, integral_const_mul] at hPart
    exact pos_of_mul_pos_right hPart hNprod.le
  have hF : DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ f i) :=
    ⟨fun i _ ↦ (s.measurable_warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill all hAll hFrozen
      i).comp measurable_prodMk_left,
      fun i _ ↦ deletionNormalizedDensity_integral (hN i).ne',
      fun i _ _ ↦ div_nonneg ENNReal.toReal_nonneg (hN i).le,
      fun i _ ↦ hM i⟩
  have hLocal (i : I) (x : X) (hx : f i x ≠ 0) : torusDistance b.side (anchor a i) x ≤ 6 * r :=
    s.torusDistance_le_of_warmTransportOrderedClosedRouteUnary_ne_zero t all hAll hFrozen v r reg clearance cap visitors
      fill a i x (fun h ↦ hx (show raw a i x / N i = 0 by rw [h, zero_div]))
  have hCap (i : I) : (deletionTorusAnchorNeighbors b.side (anchor a) (50 * r) i).card ≤ cap := by
    obtain ⟨x, hx⟩ : ∃ x, raw a i x ≠ 0 := by
      by_contra! h
      exact (hN i).ne' (by simp [N, h])
    exact s.card_warmTransportHeldAnchorNeighbors_le t all hAll hFrozen v r reg clearance cap visitors fill a i x hx
  obtain ⟨hFmeas, hFint, hF₀⟩ := deletionCompleteGibbsWeight_properties (μ := (volume : Measure X)) bad
    (measurableSet_le (continuous_torusDistance b.side).measurable measurable_const) f (fun i ↦ hF.measurable i ())
    (fun i ↦ hF.integrable i ()) (fun i ↦ hF.nonneg i ())
  have hLaw : Praw = P := by
    dsimp only [Praw, P]
    simp only [hFactor, deletionNormalizedDensity_const_mul ρ F hNprod.ne']
  have hProb : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have hInt : Integrable (deletionNormalizedDensity ρ F) ρ := hFint.div_const _
    have hPos : ∀ᵐ u ∂ρ, 0 ≤ deletionNormalizedDensity ρ F u :=
      Eventually.of_forall fun u ↦ div_nonneg (hF₀ u) hZ.le
    change ((ρ).withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ F u))) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hInt hPos, deletionNormalizedDensity_integral hZ.ne', ENNReal.ofReal_one]
  refine ⟨hLaw, hProb, hF, hLocal, hCap, fun S ↦ ?_⟩
  apply ae_deletionRouteLocalCenters_empty_le_of_anchorCap b.side hr (anchor a) F hFmeas hF₀ _ hCap S
  intro u hu i
  refine hLocal i (u i) ?_
  intro hz
  apply hu
  dsimp only [F]
  rw [deletionCompleteGibbsWeight_eq_indicator]
  split_ifs
  · exact Finset.prod_eq_zero (Finset.mem_univ i) hz
  · rfl

end OpenArmWholePeriodStitch
end
end BoseEinstein
