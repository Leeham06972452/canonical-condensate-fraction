import BoseEinstein.WarmTransportCrossedHeldNamedAssembly
import BoseEinstein.WarmTransportHeldUnaryObservedDeviation

/-! The ordinary endpoint deviation on the exact crossed raw held section. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private warmTransportCrossedHeld_support from BoseEinstein.WarmTransportCrossedHeldNamedAssembly

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 210000

variable {b : Box} {T : Temperature} {k : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

local notation "X" => Torus b.side
local notation "D" => WholePeriodCanonicalRawBranch.recorded p
local notation "In" => CanonicalAvailableAnchors D p.1
local notation "Out" => CanonicalAvailableAnchors D p.2.1
local notation "s" => WholePeriodCanonicalRawBranch.stitch p
local notation "t" => WholePeriodCanonicalRawBranch.tag p
local notation "F" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k s t
local notation "reserved" => WholePeriodCanonicalRawBranch.warmTransportCrossedReservedAnchor p
local notation "Index" => WholePeriodCanonicalRawBranch.WarmTransportCrossedHeldIndex p

variable (cross : CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1 ≃
  CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.2.1)
  (j : p.WarmTransportCrossedHeldIndex)

local notation "base" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative p cross
local notation "a" => (base).1
local notation "c" => (base).2
local notation "st" => WholePeriodCanonicalRawBranch.crossedStitch p a c
local notation "active" => WholePeriodCanonicalRawBranch.warmTransportCrossedFreeMark p a c
local notation "tag" => WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag p a c reserved
local notation "order" => WholePeriodCanonicalRawBranch.warmTransportCrossedHeldOrder p j
local notation "marks" => (order).trans active
local notation "hRoot" => p.warmTransportCrossedAuxiliaryTag_notMem a c order reserved
  (p.warmTransportCrossedHeldOrder_noReserve j)
local notation "hFrozen" => (p.warmTransportCrossedRouteSupport a c order).1
local notation "E" => (st).warmTransportOrderedClosedRoute tag marks hRoot
local notation "Held" => (st).WarmTransportOrderedHeld tag marks hRoot
local notation "C" => (st).PhysicalFreezeBranchRecord F
local notation "fill" => (s).canonicalFreezeFill (t).root
local notation "labels" => (st).warmTransportOrderedHomeLabels tag marks hRoot hFrozen

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "P[" q "]" => wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors p a c q
local notation "ν[" q "," sites "]" => p.warmTransportCrossedHeldFibreMeasure cross v r reg clearance cap visitors q sites j
local notation "norm" => (st).warmTransportOrderedNormalizedUnary tag v r reg clearance cap visitors fill marks hRoot hFrozen
local notation "coordVolume" => Measure.pi (fun _ : Fin (j.val.card - 1 + 1) ↦ (volume : Measure X))
local notation "κWeight[" q "]" => (st).warmTransportOrderedClosedRouteWeight tag marks hRoot v r reg clearance cap visitors fill q
local notation "S[" sites "]" => (st).warmTransportClosedRetainedStratum tag r sites (j.val.map active)
local notation "μ[" q "," sites "]" => (deletionExteriorMeasure ((st).warmTransportOrderedHeldMeasure tag marks hRoot)
  coordVolume (κWeight[q])).restrict ((st).warmTransportClosedRetainedHeldEvent tag marks hRoot r sites)

/-- On the crossed retained fibre the actual unary weight has the same
observed-count, reserved-mark and local clearance error as on the original
closed representation. -/
theorem integral_warmTransportCrossedHeldUnaryIntensity_deviation_le
    {home sites U : Set X} (hHome : MeasurableSet home) (hSites : MeasurableSet sites)
    (hU : MeasurableSet U) (hSubset : home ⊆ sites)
    (hDiam : ∀ x ∈ home, ∀ y ∈ home, torusDistance b.side x y ≤ 50 * r)
    {q α M : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hd : 0 < α * (volume : Measure X).real U)
    (hClear : 0 ≤ clearance) (hClearR : clearance ≤ r) (hM₀ : 0 ≤ M) (target : ℝ) :
    let d := α * (volume : Measure X).real U
    let ε := M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))
    let Q := (P[q]).restrict S[sites]
    let intensity := deletionLabelWeight ((st).warmTransportOrderedEndpointLabelWeight tag marks hRoot hFrozen
      v r reg clearance cap visitors fill α home U)
    ε < 1 →
    (∀ᵐ e ∂μ[q,sites], ∀ l ∈ labels home e, ∀ᵐ x ∂(volume : Measure X), norm l (e, x) ≤ M) →
    (∫ e, |intensity e - target| ∂ν[q,sites]) ≤
      (∫ z, |((st).warmTransportObservedTerminalCount F r (tag).selection home U z).toReal / d - target| ∂Q) +
        Q.real univ * (1 + (cap : ℝ) * ε) / d := by
  intro d ε Q intensity hSmall hEnvelope
  let P : Measure C := P[q]
  let R : Measure C := (st).warmTransportPhysicalClosedRecordLaw F v r reg clearance cap visitors fill q (tag).selection
  let m := P univ
  let P' := m⁻¹ • P
  let Q' := P'.restrict S[sites]
  let μ := μ[q,sites]
  let g (z : C) := |((st).warmTransportObservedTerminalCount F r (tag).selection home U z).toReal / d - target|
  let _ : IsFiniteMeasure P := p.isFiniteMeasure_warmTransportCrossedHeldSource cross v r reg clearance cap visitors hq hq₁
  have hRaw : P = R :=
    wholePeriodCanonicalTerminalSelectedRecord_eq_closed v r reg clearance cap visitors p a c q
  have hStratum : {z : C | (st).warmTransportRetainedMovingSet tag r sites z.1.1 = deletionOrderedRouteSupport marks} = S[sites] := by
    unfold OpenArmWholePeriodStitch.warmTransportClosedRetainedStratum
    rw [warmTransportCrossedHeld_support p cross j]
    rfl
  obtain ⟨κ, hκ, _, hSplit⟩ := (st).exists_markov_warmTransportRetainedClosedStratum tag marks hRoot
    v r reg clearance cap visitors fill hFrozen sites hSites hq hq₁
  let _ : IsMarkovKernel κ := hκ
  let S₀ : Set C := {z | (st).warmTransportRetainedMovingSet tag r sites z.1.1 = deletionOrderedRouteSupport marks}
  have hQ' : Q' = ((R univ)⁻¹ • R).restrict S₀ :=
    congrArg₂ (fun (N : Measure C) (S : Set C) ↦ ((N univ)⁻¹ • N).restrict S) hRaw hStratum.symm
  have hSplit' : Q'.map E = μ ⊗ₘ κ := by
    erw [hQ']
    exact hSplit
  have hRestore : m • P' = P := by
    by_cases h0 : m = 0
    · have hZero : P = 0 := Measure.measure_univ_eq_zero.mp h0
      rw [h0, zero_smul, hZero]
    · rw [show P' = m⁻¹ • P from rfl, smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top P univ), one_smul]
  have hQ : m • Q' = Q := by
    change m • P'.restrict S[sites] = Q
    erw [← Measure.restrict_smul, hRestore]
    rfl
  have hFibre : ν[q,sites] = m • μ := by
    let _ : SigmaFinite ((st).warmTransportOrderedHeldMeasure tag marks hRoot) := IsFiniteMeasure.toSigmaFinite _
    let _ : SigmaFinite (deletionExteriorMeasure ((st).warmTransportOrderedHeldMeasure tag marks hRoot)
      coordVolume (κWeight[q])) := inferInstance
    let _ : SigmaFinite μ := by unfold μ; infer_instance
    have hMap : Q.map E = m • (μ ⊗ₘ κ) := calc
      _ = (m • Q').map E := congrArg (fun ν : Measure C ↦ ν.map E) hQ.symm
      _ = m • Q'.map E := Measure.map_smul _ (E).measurable.aemeasurable
      _ = _ := congrArg (m • ·) hSplit'
    change (Q.map E).map Prod.fst = _
    erw [hMap, Measure.map_smul _ measurable_fst.aemeasurable]
    exact congrArg (m • ·) (Measure.fst_compProd μ κ)
  have hLocal := (st).integral_warmTransportHeldUnaryIntensity_deviation_le tag marks hRoot hFrozen v r reg clearance
    cap visitors fill hHome hSites hU hSubset hDiam hq hq₁ hd hClear hClearR hM₀ target hSmall hEnvelope
  simp only [← (st).deletionLabelWeight_warmTransportOrderedEndpointLabelWeight tag marks hRoot hFrozen
    v r reg clearance cap visitors fill] at hLocal
  change (∫ e, |intensity e - target| ∂μ) ≤
    (∫ z, g z ∂((R univ)⁻¹ • R).restrict S₀) + (((R univ)⁻¹ • R).restrict S₀).real univ * (1 + (cap : ℝ) * ε) / d at hLocal
  erw [← hQ'] at hLocal
  change (∫ e, |intensity e - target| ∂μ) ≤ (∫ z, g z ∂Q') + Q'.real univ * (1 + (cap : ℝ) * ε) / d at hLocal
  change (∫ e, |intensity e - target| ∂ν[q,sites]) ≤ (∫ z, g z ∂Q) + _
  calc
    _ = m.toReal * (∫ e, |intensity e - target| ∂μ) := by erw [hFibre, integral_smul_measure, smul_eq_mul]
    _ ≤ m.toReal * ((∫ z, g z ∂Q') + Q'.real univ * (1 + (cap : ℝ) * ε) / d) :=
      mul_le_mul_of_nonneg_left hLocal ENNReal.toReal_nonneg
    _ = _ := by
      erw [← hQ, integral_smul_measure, smul_eq_mul]
      change m.toReal * ((∫ z, g z ∂Q') + Q'.real univ * (1 + (cap : ℝ) * ε) / d) =
        m.toReal * (∫ z, g z ∂Q') + (m * Q' univ).toReal * (1 + (cap : ℝ) * ε) / d
      rw [ENNReal.toReal_mul]
      unfold Measure.real
      ring

end
end BoseEinstein.WholePeriodCanonicalRawBranch
