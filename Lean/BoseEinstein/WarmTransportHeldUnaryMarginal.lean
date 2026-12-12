import BoseEinstein.WarmTransportHeldUnaryGeometry
import BoseEinstein.WarmTransportOrderedUnaryMeasurable
import BoseEinstein.DeletionTransportGibbsCoordinateMarginal
import BoseEinstein.DeletionTransportRouteProjection

/-! The exact physical terminal marginal and its ordinary held unary. -/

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
local notation "ρ" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))
local notation "ν" => s.warmTransportOrderedHeldMeasure t mark hRoot
local notation "w" => s.warmTransportOrderedClosedRouteWeight t mark hRoot v r reg clearance cap visitors fill
local notation "raw" => s.warmTransportOrderedClosedRouteUnary t mark hRoot v r reg clearance cap visitors fill hFrozen
local notation "norm" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill mark hRoot hFrozen
local notation "anchor" => s.warmTransportOrderedIncomingAnchor t mark hRoot hFrozen
local notation "bad" => fun x y ↦ torusDistance b.side x y ≤ clearance
local notation "heldMarginal" q => deletionExteriorMeasure ν ρ (w q)

private theorem integrable_warmTransportHeldUnary (a : Held) (i : Fin (m + 1)) :
    Integrable (raw a i) volume := by
  obtain ⟨B, hB⟩ := s.exists_warmTransportHeldUnary_bound t mark hRoot hFrozen v r reg clearance cap visitors fill
  refine (integrable_const B).mono'
    (((s.measurable_warmTransportOrderedClosedRouteUnary t v r reg clearance cap visitors fill mark hRoot hFrozen i).comp
      measurable_prodMk_left).aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ raw a i x from ENNReal.toReal_nonneg)]
  exact hB a i x

private theorem warmTransportHeldUnary_integral_pos (a : Held) (i : Fin (m + 1))
    (hPart : 0 < ∫ u, deletionCompleteGibbsWeight bad (raw a) u ∂ρ) :
    0 < ∫ x, raw a i x := by
  have h₀ : ∀ x, 0 ≤ raw a i x := fun _ ↦ ENNReal.toReal_nonneg
  apply lt_of_le_of_ne (integral_nonneg h₀)
  intro hz
  have hAE : ∀ᵐ x ∂(volume : Measure X), raw a i x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall h₀)
      (integrable_warmTransportHeldUnary s t mark hRoot hFrozen v r reg clearance cap visitors fill a i)).mp hz.symm
  have hZero : deletionCompleteGibbsWeight bad (raw a) =ᵐ[ρ] 0 := by
    filter_upwards [(Measure.quasiMeasurePreserving_eval (fun _ : Fin (m + 1) ↦ (volume : Measure X)) i).ae hAE]
      with u hu
    rw [deletionCompleteGibbsWeight_eq_indicator]
    split_ifs
    · exact Finset.prod_eq_zero (Finset.mem_univ i) hu
    · rfl
  exact hPart.ne' (by simpa using integral_congr_ae hZero)

/-- The physical ordered Gibbs marginal differs from the normalized held
unary by a local excluded-ball cost. The cap is the actual freeze-rule
anchor cap. The density bound only concerns the tested coordinate. -/
theorem warmTransportHeldGibbsCoordinateHit_sub_unary_le
    (a : Held) (i : Fin (m + 1)) {U : Set X} (hU : MeasurableSet U)
    (hClear : 0 ≤ clearance) (hClearR : clearance ≤ r) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ᵐ x ∂(volume : Measure X), norm i (a, x) ≤ M)
    (hPart : 0 < ∫ u, deletionCompleteGibbsWeight bad (raw a) u ∂ρ)
    (hSmall : M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3)) < 1) :
    |((ρ).withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ
      (deletionCompleteGibbsWeight bad (raw a)) u))).real {u | u i ∈ U} -
      ∫ x in U, norm i (a, x)| ≤ M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3)) := by
  let N j := ∫ x, raw a j x
  let f j (x : X) := norm j (a, x)
  let E := deletionTorusAnchorEdges b.side (anchor a) r clearance
  let W := deletionCompleteGibbsWeight bad f
  let B := 4 * Real.pi * clearance ^ 3
  have hN (j : Fin (m + 1)) : 0 < N j :=
    warmTransportHeldUnary_integral_pos s t mark hRoot hFrozen v r reg clearance cap visitors fill a j hPart
  have hRaw (j : Fin (m + 1)) (x : X) : raw a j x = N j * f j x := by
    change raw a j x = N j * (raw a j x / N j)
    rw [mul_comm, div_mul_cancel₀ _ (hN j).ne']
  have hFactor : deletionCompleteGibbsWeight bad (raw a) = fun u ↦ (∏ j, N j) * W u := by
    funext u
    simp only [deletionCompleteGibbsWeight_eq_indicator, W]
    split_ifs
    · simp only [hRaw, Finset.prod_mul_distrib]
    · rw [mul_zero]
  have hP : 0 < ∏ j, N j := Finset.prod_pos fun j _ ↦ hN j
  have hW : 0 < ∫ u, W u ∂ρ := by
    rw [hFactor, integral_const_mul] at hPart
    exact pos_of_mul_pos_right hPart hP.le
  have hLocal (j : Fin (m + 1)) (x : X) (hx : f j x ≠ 0) :
      torusDistance b.side (anchor a j) x ≤ 6 * r := by
    apply s.torusDistance_le_of_warmTransportOrderedClosedRouteUnary_ne_zero t mark hRoot hFrozen v r reg clearance
      cap visitors fill a j x
    exact fun h ↦ hx (by change raw a j x / N j = 0; rw [h, zero_div])
  have hE : deletionPositionGibbsWeight E f (fun x y ↦ if bad x y then 0 else 1) = W := by
    funext u
    unfold W deletionCompleteGibbsWeight
    convert deletionPositionGibbsWeight_torusAnchorEdges b.side (anchor a) f r clearance hLocal u using 2
    ext e
    simp
  have hCap : (deletionIncidentEdges E i).card ≤ 2 * cap := by
    obtain ⟨x, hx⟩ : ∃ x, raw a i x ≠ 0 := by
      by_contra! h
      exact (hN i).ne' (by simp [N, h])
    exact card_deletionIncidentEdges_torusAnchorEdges_le_of_anchorCap b.side (anchor a) (hClear.trans hClearR)
      hClearR i (s.card_warmTransportHeldAnchorNeighbors_le t mark hRoot hFrozen v r reg clearance cap visitors fill a i x hx)
  have hBad : MeasurableSet {z : X × X | bad z.1 z.2} :=
    measurableSet_le (continuous_torusDistance b.side).measurable measurable_const
  have hf (j : Fin (m + 1)) : Measurable (f j) :=
    (s.measurable_warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill mark hRoot hFrozen j).comp
      measurable_prodMk_left
  have hfI (j : Fin (m + 1)) : Integrable (f j) volume :=
    (integrable_warmTransportHeldUnary s t mark hRoot hFrozen v r reg clearance cap visitors fill a j).div_const (N j)
  have hf₀ (j : Fin (m + 1)) (x : X) : 0 ≤ f j x := div_nonneg ENNReal.toReal_nonneg (hN j).le
  have hf₁ : (∫ x, f i x) = 1 := deletionNormalizedDensity_integral (hN i).ne'
  have hProp := deletionCompleteGibbsWeight_properties (μ := (volume : Measure X)) bad hBad f hf hfI hf₀
  have hVol (y : X) : (volume : Measure X).real {x | bad x y} ≤ B := by
    simpa only [B, deletionTorusExclusionBall, torusDistance_comm b.side] using
      volume_deletionTorusExclusionBall_le b.side y hClear
  have hResult := deletionGibbsCoordinateMarginal_sub_le (volume : Measure X) E f bad i hU hBad
    (fun x y ↦ by rw [torusDistance_comm b.side x y])
    (fun e he ↦ ((mem_deletionTorusAnchorEdges b.side (anchor a) r clearance e).mp he).1)
    (hfI i) (Eventually.of_forall (hf₀ i)) hf₁ hM₀ hM (show 0 ≤ B by positivity) hVol hCap hSmall
  change (∀ u, 0 ≤ deletionPositionGibbsWeight E f (fun x y ↦ if bad x y then 0 else 1) u) → _ at hResult
  simp only [hE] at hResult
  rw [hFactor]
  simp only [deletionNormalizedDensity_const_mul _ _ hP.ne']
  exact hResult hProp.2.2 hProp.2.1 hW

/-- The exact measured conditional has a positive physical Gibbs partition
at almost every held record. -/
theorem ae_warmTransportHeldGibbs_partition_pos
    (hSelected : ∀ j : RemainingArm F, t.selection j = true → j.val.1 ∉ G) (q : ℝ) :
    ∀ᵐ a ∂heldMarginal q, 0 < ∫ u, deletionCompleteGibbsWeight bad (raw a) u ∂ρ := by
  have hw := s.measurable_warmTransportOrderedClosedRouteWeight t mark hRoot v r reg clearance cap visitors fill q
  have hw₀ := s.warmTransportOrderedClosedRouteWeight_nonneg t mark hRoot v r reg clearance cap visitors fill q
  filter_upwards [deletionExteriorMeasure_ae_partition_pos ν ρ hw hw₀] with a ha
  let split := s.warmTransportSplitFreezeRecord t G hRoot
  let A := (s.warmTransportMovingFixedCoefficient t G v r reg clearance cap visitors fill a.2
    ((split).symm (a.1, fun _ ↦ 0)) q).toReal
  have h : (fun u ↦ w q (a, u)) = fun u ↦ A * deletionCompleteGibbsWeight bad (raw a) u :=
    funext (s.warmTransportOrderedClosedRouteWeight_eq_gibbs t mark hRoot v r reg clearance cap visitors fill
      hFrozen hSelected q a)
  rw [h, integral_const_mul] at ha
  exact pos_of_mul_pos_right ha ENNReal.toReal_nonneg

end
end BoseEinstein.OpenArmWholePeriodStitch
