import BoseEinstein.WarmTransportHeldUnaryComparison

/-! The ordinary warm terminal intensity inherits the observed count estimate. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2100000

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport mark)
  (hFrozen : Disjoint (deletionOrderedRouteSupport mark) t.frozen)
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "G" => deletionOrderedRouteSupport mark
local notation "C" => s.PhysicalFreezeBranchRecord F
local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "Pos" => Fin (m + 1) → X
local notation "ρ" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))
local notation "ν" => s.warmTransportOrderedHeldMeasure t mark hRoot
local notation "w" => s.warmTransportOrderedClosedRouteWeight t mark hRoot v r reg clearance cap visitors fill
local notation "norm" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill mark hRoot hFrozen
local notation "labels" => s.warmTransportOrderedHomeLabels t mark hRoot hFrozen
local notation "event" => s.warmTransportClosedRetainedHeldEvent t mark hRoot r
local notation "closed" q => s.warmTransportPhysicalClosedRecordLaw F v r reg clearance cap visitors fill q t.selection

/-- On a single actual retained-set stratum, the ordinary terminal intensity
has the projected observed-count error plus the auxiliary-root and local
clearance costs. -/
theorem integral_warmTransportHeldUnaryIntensity_deviation_le
    {home sites U : Set X} (hHome : MeasurableSet home) (hSites : MeasurableSet sites)
    (hU : MeasurableSet U) (hSubset : home ⊆ sites)
    (hDiam : ∀ x ∈ home, ∀ y ∈ home, torusDistance b.side x y ≤ 50 * r)
    {q α M : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hd : 0 < α * (volume : Measure X).real U)
    (hClear : 0 ≤ clearance) (hClearR : clearance ≤ r) (hM₀ : 0 ≤ M) (target : ℝ) :
    let P := ((closed q) univ)⁻¹ • closed q
    let S := {z : C | s.warmTransportRetainedMovingSet t r sites z.1.1 = G}
    let μ := (deletionExteriorMeasure ν ρ (w q)).restrict (event sites)
    let d := α * (volume : Measure X).real U
    let ε := M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))
    ε < 1 →
    (∀ᵐ a ∂μ, ∀ i ∈ labels home a, ∀ᵐ x ∂(volume : Measure X), norm i (a, x) ≤ M) →
    (∫ a, |deletionEndpointIntensity (μ := volume) (labels home a) U α (fun i x ↦ norm i (a, x)) - target| ∂μ) ≤
      (∫ z, |(s.warmTransportObservedTerminalCount F r t.selection home U z).toReal / d - target| ∂P.restrict S) +
        (P.restrict S).real univ * (1 + (cap : ℝ) * ε) / d := by
  intro P S μ d ε hSmall hEnvelope
  let E := s.warmTransportOrderedClosedRoute t mark hRoot
  obtain ⟨κ, hκ, hVersion, hLaw, hObserved⟩ := s.exists_warmTransportHeldTerminalMean_deviation_le t mark hRoot hFrozen
    v r reg clearance cap visitors fill hHome hSites hU hSubset hq hq₁ hd target
  let _ : IsMarkovKernel κ := hκ
  let P' := P.restrict S
  have hP : P univ ≤ 1 := by
    change ((closed q) univ)⁻¹ * (closed q) univ ≤ 1
    by_cases hZero : (closed q) univ = 0
    · simp [hZero]
    by_cases hTop : (closed q) univ = ∞
    · simp [hTop]
    rw [ENNReal.inv_mul_cancel hZero hTop]
  let _ : IsFiniteMeasure P := ⟨hP.trans_lt ENNReal.one_lt_top⟩
  let ν₀ := deletionExteriorMeasure ν ρ (w q)
  let _ : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite _
  let _ : SigmaFinite ν₀ := by unfold ν₀; infer_instance
  let _ : SigmaFinite μ := by change SigmaFinite (ν₀.restrict (event sites)); infer_instance
  have hMass : μ univ = P' univ := by
    calc
      _ = (μ ⊗ₘ κ) (univ ×ˢ univ) := by
        rw [Measure.compProd_apply_prod MeasurableSet.univ MeasurableSet.univ]
        simp only [measure_univ, setLIntegral_one]
      _ = _ := by
        rw [univ_prod_univ, ← hLaw, Measure.map_apply E.measurable MeasurableSet.univ, preimage_univ]
  let _ : IsFiniteMeasure μ := ⟨hMass.trans_lt (measure_lt_top P' univ)⟩
  let exactCount (a : Held) := ∑ i ∈ labels home a, (κ a).real {u | u i ∈ U}
  let unaryIntensity (a : Held) := deletionEndpointIntensity (μ := volume) (labels home a) U α (fun i x ↦ norm i (a, x))
  have hMeasExact : Measurable exactCount := by
    simp_rw [exactCount, warmTransportOrderedHomeLabels, Finset.sum_filter]
    apply Finset.measurable_fun_sum
    intro i _
    exact ((κ.measurable_coe ((measurable_pi_apply i) hU)).ennreal_toReal).ite
      ((s.measurable_warmTransportOrderedIncomingAnchor t mark hRoot hFrozen i) hHome) measurable_const
  have hMeasUnary : Measurable unaryIntensity := by
    simp_rw [unaryIntensity, ← s.deletionLabelWeight_warmTransportOrderedEndpointLabelWeight t mark hRoot hFrozen v r
      reg clearance cap visitors fill α home U, deletionLabelWeight]
    apply Finset.measurable_fun_sum
    exact fun i _ ↦ s.measurable_warmTransportOrderedEndpointLabelWeight t mark hRoot hFrozen v r reg clearance
      cap visitors fill α home U hHome i
  have hBound (a : Held) : exactCount a ∈ Icc (0 : ℝ) (m + 1 : ℕ) := by
    refine ⟨Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg, ?_⟩
    calc
      _ ≤ ∑ _i ∈ labels home a, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have h : (κ a) {u | u i ∈ U} ≤ 1 := (measure_mono (subset_univ _)).trans_eq (measure_univ)
        simpa only [measureReal_def, ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top h
      _ = ((labels home a).card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin (m + 1))
  have hInt : Integrable (fun a ↦ |exactCount a / d - target|) μ := by
    refine ((Integrable.div_const ((integrable_const ((m + 1 : ℕ) : ℝ)).mono' hMeasExact.aestronglyMeasurable
      (Eventually.of_forall fun a ↦ ?_)) d).sub (integrable_const target)).abs
    rw [Real.norm_of_nonneg (hBound a).1]
    exact (hBound a).2
  have hLocal := s.ae_warmTransportHeldIntensity_sub_exact_le t mark hRoot hFrozen v r reg clearance cap visitors fill
    q α home sites hU hd hClear hClearR κ hVersion hM₀ hEnvelope hSmall
  have hCap := s.ae_card_warmTransportHeldHomeLabels_le t mark hRoot hFrozen v r reg clearance cap visitors fill
    q home sites hDiam
  let cost := (cap : ℝ) * ε / d
  have hCost : ∀ᵐ a ∂μ, |unaryIntensity a - target| ≤ |exactCount a / d - target| + cost := by
    filter_upwards [hLocal, hCap] with a ha hCard
    have hε : 0 ≤ ε := by dsimp [ε]; positivity
    have hLocalCost : |unaryIntensity a - exactCount a / d| ≤ cost :=
      ha.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCard) hε) hd.le)
    exact (abs_sub_le (unaryIntensity a) (exactCount a / d) target).trans
      ((add_le_add hLocalCost le_rfl).trans_eq (add_comm _ _))
  have hRhs := hInt.add (integrable_const cost)
  have hLhs : Integrable (fun a ↦ |unaryIntensity a - target|) μ := by
    apply hRhs.mono' (hMeasUnary.sub_const target).abs.aestronglyMeasurable
    filter_upwards [hCost] with a ha
    rwa [Real.norm_of_nonneg (abs_nonneg _)]
  have hInequality := integral_mono_ae hLhs hRhs hCost
  change (∫ a, |unaryIntensity a - target| ∂μ) ≤ ∫ a, |exactCount a / d - target| + cost ∂μ at hInequality
  rw [integral_add hInt (integrable_const cost), integral_const, smul_eq_mul, measureReal_def, hMass,
    ← measureReal_def] at hInequality
  have hResult := hInequality.trans (add_le_add hObserved (le_refl (P'.real univ * cost)))
  change (∫ a, |unaryIntensity a - target| ∂μ) ≤ _
  refine hResult.trans_eq ?_
  change _ + P'.real univ / d + P'.real univ * ((cap : ℝ) * ε / d) =
    _ + P'.real univ * (1 + (cap : ℝ) * ε) / d
  ring

end
end BoseEinstein.OpenArmWholePeriodStitch
