import BoseEinstein.WarmTransportReservedHeldRefinement
import BoseEinstein.WarmTransportHeldUnaryObservedDeviation

/-! The ordinary terminal unary intensity on the raw reserved held law. -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

variable {b : Box} {T : Temperature} {k : ℕ}
  (a : WarmTransportClosedBranch b) (i : WarmTransportReservedSelection b T k a)
  (j : (warmTransportClosedStitch b T k a).WarmTransportNonemptyRetainedIndex (warmTransportReservedTag b T k a i))

local notation "X" => Torus b.side
local notation "s" => warmTransportClosedStitch b T k a
local notation "t" => warmTransportReservedTag b T k a i
local notation "order" => (s).warmTransportRefinementOrder t j
local notation "hRoot" => (s).warmTransportRefinementOrder_noRoot t j
local notation "hFrozen" => (s).warmTransportRefinementOrder_disjoint t j
local notation "C" => (s).PhysicalFreezeBranchRecord (t).frozen
local notation "Held" => (s).WarmTransportRefinedHeld t (some j)
local notation "Pos" => Fin (j.val.card - 1 + 1) → X
local notation "E" => (s).warmTransportOrderedClosedRoute t order hRoot
local notation "S[" r "," sites "]" => (s).warmTransportClosedRetainedStratum t r sites j.val
local notation "labels" => (s).warmTransportOrderedHomeLabels t order hRoot hFrozen

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "fill" => (s).canonicalFreezeFill (t).root
local notation "norm" => (s).warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill order hRoot hFrozen
local notation "weight" => (s).warmTransportOrderedEndpointLabelWeight t order hRoot hFrozen v r reg clearance cap visitors fill
local notation "P[" q "]" => warmTransportReservedPhysicalBranch b T k v r reg clearance cap visitors q a i
local notation "fibre" => (s).warmTransportHeldFibreMeasure t r
local notation "w[" q "]" => (s).warmTransportOrderedClosedRouteWeight t order hRoot v r reg clearance cap visitors fill q
local notation "baseMeasure" => (s).warmTransportOrderedHeldMeasure t order hRoot
local notation "coordMeasure" => Measure.pi (fun _ : Fin (j.val.card - 1 + 1) ↦ (volume : Measure X))
local notation "ν[" q "," sites "]" => (deletionExteriorMeasure baseMeasure coordMeasure (w[q])).restrict
  ((s).warmTransportClosedRetainedHeldEvent t order hRoot r sites)

/-- The same total unary weight used by the two route endpoint samplers. -/
def warmTransportReservedHeldFibreUnaryIntensity (α : ℝ) (home U : Set X) (e : Held) : ℝ :=
  deletionLabelWeight (weight α home U) e

local notation "intensity" => warmTransportReservedHeldFibreUnaryIntensity a i j v r reg clearance cap visitors

theorem measurable_warmTransportReservedHeldFibreUnaryIntensity (α : ℝ) {home U : Set X}
    (hHome : MeasurableSet home) : Measurable (intensity α home U) := by
  unfold warmTransportReservedHeldFibreUnaryIntensity deletionLabelWeight
  exact Finset.measurable_fun_sum _ fun l _ ↦
    (s).measurable_warmTransportOrderedEndpointLabelWeight t order hRoot hFrozen v r reg clearance cap visitors fill
      α home U hHome l

theorem warmTransportReservedHeldFibreUnaryIntensity_mem_Icc {α : ℝ} {home U : Set X}
    (hd : 0 < α * (volume : Measure X).real U) (e : Held) :
    intensity α home U e ∈ Icc (0 : ℝ) ((b.particles : ℝ) / (α * (volume : Measure X).real U)) := by
  rw [warmTransportReservedHeldFibreUnaryIntensity,
    (s).deletionLabelWeight_warmTransportOrderedEndpointLabelWeight t order hRoot hFrozen v r reg clearance cap visitors fill,
    deletionEndpointIntensity]
  have hTerm (l : Fin (j.val.card - 1 + 1)) : (∫ x in U, norm l (e, x)) ∈ Icc (0 : ℝ) 1 := by
    let f (x : X) := ((s).warmTransportOrderedClosedRouteUnary t order hRoot v r reg clearance cap visitors fill hFrozen) e l x
    have h₀ (x : X) : 0 ≤ norm l (e, x) :=
      (s).warmTransportOrderedNormalizedUnary_nonneg t order hRoot hFrozen v r reg clearance cap visitors fill l (e, x)
    refine ⟨integral_nonneg h₀, ?_⟩
    by_cases hz : (∫ x, f x) = 0
    · simp [OpenArmWholePeriodStitch.warmTransportOrderedNormalizedUnary, deletionNormalizedDensity, f, hz]
    · have hFi : Integrable f := Integrable.of_integral_ne_zero hz
      have hI : Integrable (fun x ↦ norm l (e, x)) := by
        change Integrable (fun x ↦ f x / (∫ z, f z))
        exact hFi.div_const _
      calc
        _ ≤ ∫ x, norm l (e, x) := setIntegral_le_integral hI (Eventually.of_forall h₀)
        _ = 1 := deletionNormalizedDensity_integral hz
  refine ⟨div_nonneg (Finset.sum_nonneg fun l _ ↦ (hTerm l).1) hd.le,
    div_le_div_of_nonneg_right ?_ hd.le⟩
  calc
    _ ≤ ∑ _l ∈ labels home e, (1 : ℝ) := Finset.sum_le_sum fun l _ ↦ (hTerm l).2
    _ = ((labels home e).card : ℝ) := by simp
    _ ≤ b.particles := by
      have h₁ : (labels home e).card ≤ Fintype.card (Fin (j.val.card - 1 + 1)) := Finset.card_le_univ _
      have h₂ := Fintype.card_le_of_injective (Subtype.val ∘ order) (Subtype.val_injective.comp (order).injective)
      exact_mod_cast h₁.trans (h₂.trans_eq (Fintype.card_fin b.particles))

/-- The normalized physical fibre is exactly the restriction on which the
ordinary unary comparison is proved. -/
theorem warmTransportReservedHeldFibre_normalized_eq {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {sites : Set X} (hSites : MeasurableSet sites) :
    fibre sites (((P[q]) univ)⁻¹ • P[q]) (some j) = ν[q,sites] := by
  let P := ((P[q]) univ)⁻¹ • P[q]
  let μ := ν[q,sites]
  obtain ⟨κ, hκ, _, hSplit⟩ :=
    (s).exists_markov_warmTransportRetainedClosedStratum t order hRoot v r reg clearance cap visitors fill
      hFrozen sites hSites hq hq₁
  let _ : IsMarkovKernel κ := hκ
  have hMap : (P.restrict S[r,sites]).map E = μ ⊗ₘ κ := by
    have hStratum : {z : C | (s).warmTransportRetainedMovingSet t r sites z.1.1 =
      deletionOrderedRouteSupport (order)} = S[r,sites] := by
      unfold OpenArmWholePeriodStitch.warmTransportClosedRetainedStratum
      rw [(s).warmTransportRefinementOrder_support t j]
    change (P.restrict {z : C | (s).warmTransportRetainedMovingSet t r sites z.1.1 =
      deletionOrderedRouteSupport (order)}).map E = μ ⊗ₘ κ at hSplit
    rw [hStratum] at hSplit
    exact hSplit
  rw [(s).warmTransportHeldFibreMeasure_some t r sites P j, hMap]
  let _ : SigmaFinite baseMeasure := IsFiniteMeasure.toSigmaFinite _
  let _ : SigmaFinite (deletionExteriorMeasure baseMeasure coordMeasure (w[q])) := inferInstance
  let _ : SigmaFinite μ := by unfold μ; infer_instance
  exact Measure.fst_compProd μ κ

/-- On the raw physical held fibre, the ordinary unary deviation is paid
by the original observed count, the reserved root, and the excluded volume. -/
theorem integral_warmTransportReservedHeldFibreUnaryIntensity_deviation_le
    {home sites U : Set X} (hHome : MeasurableSet home) (hSites : MeasurableSet sites)
    (hU : MeasurableSet U) (hSubset : home ⊆ sites)
    (hDiam : ∀ x ∈ home, ∀ y ∈ home, torusDistance b.side x y ≤ 50 * r)
    {q α M : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hd : 0 < α * (volume : Measure X).real U)
    (hClear : 0 ≤ clearance) (hClearR : clearance ≤ r) (hM₀ : 0 ≤ M) (target : ℝ) :
    let d := α * (volume : Measure X).real U
    let ε := M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))
    let Q := (P[q]).restrict S[r,sites]
    ε < 1 →
    (∀ᵐ e ∂ν[q,sites], ∀ l ∈ labels home e, ∀ᵐ x ∂(volume : Measure X), norm l (e, x) ≤ M) →
    (∫ e, |intensity α home U e - target| ∂fibre sites (P[q]) (some j)) ≤
      (∫ z, |((s).warmTransportObservedTerminalCount (t).frozen r (t).selection home U z).toReal / d - target| ∂Q) +
        Q.real univ * (1 + (cap : ℝ) * ε) / d := by
  intro d ε Q hSmall hEnvelope
  let P := P[q]
  let m := P univ
  let P' := m⁻¹ • P
  let Q' := P'.restrict S[r,sites]
  let μ := ν[q,sites]
  let g (z : C) := |((s).warmTransportObservedTerminalCount (t).frozen r (t).selection home U z).toReal / d - target|
  change _ ≤ (∫ z, g z ∂Q) + _
  let _ : IsFiniteMeasure P := isFiniteMeasure_warmTransportReservedPhysicalBranch b T k v r reg clearance cap visitors hq hq₁ a i
  by_cases h0 : m = 0
  · have hZero : P = 0 := Measure.measure_univ_eq_zero.mp h0
    change (∫ e, |intensity α home U e - target| ∂fibre sites P (some j)) ≤
      (∫ z, g z ∂P.restrict S[r,sites]) + (P.restrict S[r,sites]).real univ * (1 + (cap : ℝ) * ε) / d
    simp [hZero, OpenArmWholePeriodStitch.warmTransportHeldFibreMeasure, deletionRefinedFibreMeasure, Measure.real_def]
  · have hFibre := (warmTransportReservedHeldFibreMeasure_normalization b T k v r reg clearance cap visitors
      0 hq hq₁ sites a i h0 (some j)).2.1
    have hν : fibre sites P' (some j) = μ :=
      warmTransportReservedHeldFibre_normalized_eq a i j v r reg clearance cap visitors hq hq₁ hSites
    change m • fibre sites P' (some j) = fibre sites P (some j) at hFibre
    rw [hν] at hFibre
    have hRestore : m • P' = P := by
      rw [show P' = m⁻¹ • P from rfl, smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top P univ), one_smul]
    have hQ : m • Q' = Q := by
      rw [show Q' = P'.restrict S[r,sites] from rfl, ← Measure.restrict_smul, hRestore]
    have hLocal := (s).integral_warmTransportHeldUnaryIntensity_deviation_le t order hRoot hFrozen
      v r reg clearance cap visitors fill hHome hSites hU hSubset hDiam hq hq₁ hd hClear hClearR hM₀ target hSmall hEnvelope
    simp only [(s).warmTransportRefinementOrder_support t j,
      ← (s).deletionLabelWeight_warmTransportOrderedEndpointLabelWeight t order hRoot hFrozen v r reg clearance cap visitors fill] at hLocal
    change (∫ e, |intensity α home U e - target| ∂μ) ≤ (∫ z, g z ∂Q') + Q'.real univ * (1 + (cap : ℝ) * ε) / d at hLocal
    calc
      _ = m.toReal * (∫ e, |intensity α home U e - target| ∂μ) := by
        rw [← hFibre, integral_smul_measure, smul_eq_mul]
      _ ≤ m.toReal * ((∫ z, g z ∂Q') + Q'.real univ * (1 + (cap : ℝ) * ε) / d) :=
        mul_le_mul_of_nonneg_left hLocal ENNReal.toReal_nonneg
      _ = _ := by
        rw [← hQ, integral_smul_measure, smul_eq_mul]
        simp only [Measure.real_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul]
        ring

end
end BoseEinstein
