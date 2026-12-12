import BoseEinstein.WarmTransportRoundedHeldMargin
import BoseEinstein.WarmTransportCrossedHeldDeletion

/-! Canonical naming is the erased held readout in the warm margin estimate. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 170000

private def deletionHeldInsertReadout {I X E Y : Type*} [DecidableEq I]
    [MeasurableSpace X] [MeasurableSpace E] [MeasurableSpace Y]
    (J : Kernel (E × (I → X)) Y) (e : E) (i : I) (z : X) :
    Kernel ({l : I // l ≠ i} → X) Y :=
  J.comap (fun rest ↦ (e, deletionSiteInsert i rest z))
    (measurable_const.prodMk ((@deletionSiteSplit I X _ _ i).symm.measurable.comp
      (measurable_id.prodMk measurable_const)))

private instance isMarkovKernel_deletionHeldInsertReadout {I X E Y : Type*} [DecidableEq I]
    [MeasurableSpace X] [MeasurableSpace E] [MeasurableSpace Y]
    (J : Kernel (E × (I → X)) Y) [IsMarkovKernel J] (e : E) (i : I) (z : X) :
    IsMarkovKernel (deletionHeldInsertReadout J e i z) :=
  Kernel.IsMarkovKernel.comap _ _

/-- Multiplying the exact Gibbs hit sampler by its held intensity
recovers the sum of label-restricted laws on that held fibre. -/
theorem warmTransportHitEndpointSampler_apply_weighted_eq
    {I X E Y : Type*} [Fintype I] [MeasurableSpace X] [MeasurableSpace E] [MeasurableSpace Y]
    (κ : Kernel E X) [IsMarkovKernel κ] (A : I → Set (E × X)) (hA : ∀ i, MeasurableSet (A i))
    (J : I → Kernel (E × X) Y) [∀ i, IsMarkovKernel (J i)]
    (fallback : Kernel E Y) (e : E) {d : ℝ} (hd : 0 < d) :
    ENNReal.ofReal (deletionLabelWeight (warmTransportHitEndpointWeight κ A d) e) •
      warmTransportHitEndpointSampler κ A hA J fallback d e =
      ∑ i, ENNReal.ofReal d⁻¹ •
        ((J i).comap (fun x ↦ (e, x)) (measurable_const.prodMk measurable_id) ∘ₘ
          (κ e).restrict (Prod.mk e ⁻¹' A i)) := by
  let w (a : E) := ENNReal.ofReal (deletionLabelWeight (warmTransportHitEndpointWeight κ A d) a)
  have hw : Measurable w := (Finset.measurable_fun_sum _ fun i _ ↦
    measurable_warmTransportHitEndpointWeight κ A hA d i).ennreal_ofReal
  have hDensity : (Measure.dirac e).withDensity w = w e • Measure.dirac e := by
    ext S hS
    rw [withDensity_apply _ hS, ← lintegral_indicator hS, lintegral_dirac' e (hw.indicator hS),
      Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
    by_cases he : e ∈ S <;> simp [he]
  have hDiracComp : Measure.dirac e ⊗ₘ κ = (κ e).map (Prod.mk e) := by
    ext S hS
    rw [Measure.compProd_apply hS, lintegral_dirac' e (Kernel.measurable_kernel_prodMk_left hS),
      Measure.map_apply measurable_prodMk_left hS]
  have hRead (i : I) :
      J i ∘ₘ (Measure.dirac e ⊗ₘ κ).restrict (A i) =
      (J i).comap (fun x ↦ (e, x)) (measurable_const.prodMk measurable_id) ∘ₘ
        (κ e).restrict (Prod.mk e ⁻¹' A i) := by
    rw [hDiracComp, Measure.restrict_map measurable_prodMk_left (hA i)]
    ext S hS
    rw [Measure.bind_apply hS (J i).aemeasurable, Measure.bind_apply hS (Kernel.aemeasurable _),
      lintegral_map ((J i).measurable_coe hS) measurable_prodMk_left]
    rfl
  have hExact := warmTransportHitEndpointSampler_bind κ A (Measure.dirac e) hA J fallback hd
  change warmTransportHitEndpointSampler κ A hA J fallback d ∘ₘ (Measure.dirac e).withDensity w = _ at hExact
  rw [hDensity, Measure.bind_smul _ _ (Kernel.aemeasurable _), Measure.dirac_bind (Kernel.measurable _)] at hExact
  exact hExact.trans (Finset.sum_congr rfl fun i _ ↦ congrArg (ENNReal.ofReal d⁻¹ • ·) (hRead i))

namespace WholePeriodCanonicalRawBranch

variable {b : Box} {T : Temperature} {k m : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

local notation "X" => Torus b.side
local notation "D" => @WholePeriodCanonicalRawBranch.recorded b T k p
local notation "In" => CanonicalAvailableAnchors D p.1
local notation "Out" => CanonicalAvailableAnchors D p.2.1
local notation "s" => WholePeriodCanonicalRawBranch.stitch p
local notation "t" => WholePeriodCanonicalRawBranch.tag p
local notation "F" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k s t
local notation "Y" => OpenArmWholePeriodStitch.RootRemovedFreezeRecord s F
  (@OpenArmWholePeriodStitch.FreeRootTag.root b k s t)

variable (cross : CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1 ≃
    CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.2.1)

local notation "rep" => @WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative b T k p cross
local notation "a" => (rep).1
local notation "c" => (rep).2
local notation "st" => @WholePeriodCanonicalRawBranch.crossedStitch b T k p a c
local notation "active" => @WholePeriodCanonicalRawBranch.warmTransportCrossedFreeMark b T k p a c

variable (route : Fin (m + 1) ↪ CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1)
  (j : CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1) (hj : j ∉ Set.range route)

include p cross route j hj

local notation "tag" => @WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag b T k p a c j
local notation "mark" => Function.Embedding.trans route active
local notation "hRoot" => @WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag_notMem b T k p a c m route j hj
local notation "hFrozen" => (@WholePeriodCanonicalRawBranch.warmTransportCrossedRouteSupport b T k p a c m route).1
local notation "Held" => @OpenArmWholePeriodStitch.WarmTransportOrderedHeld b k m st tag mark hRoot
local notation "Pos" => Fin (m + 1) → X
local notation "readout" => @WholePeriodCanonicalRawBranch.warmTransportCrossedHeldEndpointReadout b T k m p
  cross route j hj

/-- The exact original-name kernel acts just on the surviving positions,
with the original held environment fixed. -/
def warmTransportCrossedHeldErasedReadout (e : Held) (i : Fin (m + 1)) :
    Kernel ({l : Fin (m + 1) // l ≠ i} → X) Y := by
  let J : Kernel (Held × Pos) Y := readout i
  exact @deletionHeldInsertReadout (Fin (m + 1)) X Held Y _ _ _ _ J e i (0 : X)

instance isMarkovKernel_warmTransportCrossedHeldErasedReadout (e : Held) (i : Fin (m + 1)) :
    IsMarkovKernel (p.warmTransportCrossedHeldErasedReadout cross route j hj e i) := by
  have hJ := @WholePeriodCanonicalRawBranch.isMarkovKernel_warmTransportCrossedHeldEndpointReadout b T k m
    p cross route j hj i
  exact isMarkovKernel_deletionHeldInsertReadout (readout i) e i (0 : X)

theorem warmTransportCrossedHeldErasedReadout_eq (e : Held) (i : Fin (m + 1)) (u : Pos) :
    p.warmTransportCrossedHeldErasedReadout cross route j hj e i (deletionRetainedRemainder i u) =
      readout i (e, u) := by
  have hCoordinates (l : Fin m) :
      deletionSiteInsert i (deletionRetainedRemainder i u) 0 (i.succAbove l) = u (i.succAbove l) :=
    deletionSiteInsert_of_ne i (deletionRetainedRemainder i u) 0 (i.succAbove_ne l)
  change readout i (e, deletionSiteInsert i (deletionRetainedRemainder i u) 0) = readout i (e, u)
  rw [p.warmTransportCrossedHeldEndpointReadout_eq_erased cross route j hj,
    p.warmTransportCrossedHeldEndpointReadout_eq_erased cross route j hj]
  simp only [hCoordinates]

/-- The naming law in the held margin agrees on both the exact hit
restriction and the tilted measure with the original canonical sampler. -/
theorem warmTransportCrossedHeldErasedReadout_bind (e : Held) (i : Fin (m + 1)) (π : Measure Pos) :
    p.warmTransportCrossedHeldErasedReadout cross route j hj e i ∘ₘ π.map (deletionRetainedRemainder i) =
      (readout i).comap (fun u ↦ (e, u)) (measurable_const.prodMk measurable_id) ∘ₘ π := by
  let K := p.warmTransportCrossedHeldErasedReadout cross route j hj e i
  let L := (readout i).comap (fun u ↦ (e, u)) (measurable_const.prodMk measurable_id)
  ext A hA
  rw [Measure.bind_apply hA K.aemeasurable, Measure.bind_apply hA L.aemeasurable,
    lintegral_map (K.measurable_coe hA) (measurable_deletionRetainedRemainder i)]
  exact lintegral_congr fun u ↦ congrArg (fun μ : Measure Y ↦ μ A)
    (p.warmTransportCrossedHeldErasedReadout_eq cross route j hj e i u)

/-- The exact Gibbs terminal margin of the crossed canonical endpoint
sampler is precisely the hit restriction used in the held variation
bound, with the same marking-volume factor and surviving name law. -/
theorem warmTransportCrossedHeldEndpointSampler_apply_weighted_eq (e : Held)
    (κ : Kernel Held Pos) [IsMarkovKernel κ]
    (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U) {d : ℝ} (hd : 0 < d) :
    let labels := (st).warmTransportOrderedHomeLabels tag mark hRoot hFrozen home e
    let hit (i : Fin (m + 1)) := {u : Pos | u i ∈ U}
    let K := p.warmTransportCrossedHeldErasedReadout cross route j hj e
    ENNReal.ofReal ((∑ i ∈ labels, (κ e).real (hit i)) / d) •
      p.warmTransportCrossedHeldEndpointSampler cross route j hj κ home U hHome hU d e =
      ∑ i ∈ labels, ENNReal.ofReal d⁻¹ •
        (K i ∘ₘ ((κ e).restrict (hit i)).map (deletionRetainedRemainder i)) := by
  intro labels hit K
  let A := (st).warmTransportHeldEndpointHit tag mark hRoot hFrozen home U
  have hA := (st).measurableSet_warmTransportHeldEndpointHit tag mark hRoot hFrozen hHome hU
  let fallback := (readout 0).comap (fun e ↦ (e, fun _ ↦ 0))
    (measurable_id.prodMk measurable_const)
  let S := warmTransportHitEndpointSampler κ A hA readout fallback d
  have hS : S = p.warmTransportCrossedHeldEndpointSampler cross route j hj κ home U hHome hU d := rfl
  have hWeight := (st).deletionLabelWeight_warmTransportHeldEndpointHit tag mark hRoot hFrozen κ home U d e
  have hExact := warmTransportHitEndpointSampler_apply_weighted_eq κ A hA readout fallback e hd
  change deletionLabelWeight (warmTransportHitEndpointWeight κ A d) e =
    (∑ i ∈ labels, (κ e).real (hit i)) / d at hWeight
  change ENNReal.ofReal (deletionLabelWeight (warmTransportHitEndpointWeight κ A d) e) • S e = _ at hExact
  rw [hWeight, hS] at hExact
  let measureRead (i : Fin (m + 1)) := ENNReal.ofReal d⁻¹ •
    (K i ∘ₘ ((κ e).restrict (hit i)).map (deletionRetainedRemainder i))
  have hSum : ∑ i ∈ labels, measureRead i = ∑ i, if i ∈ labels then measureRead i else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  change _ = ∑ i ∈ labels, measureRead i
  rw [hExact, hSum]
  apply Finset.sum_congr rfl
  intro i _
  have hSect : Prod.mk e ⁻¹' A i = if i ∈ labels then hit i else ∅ := by
    ext u
    by_cases hi : i ∈ labels <;> simp [A, labels, hit, OpenArmWholePeriodStitch.warmTransportHeldEndpointHit, hi]
  rw [hSect]
  by_cases hi : i ∈ labels
  · rw [ite_eq_left hi, ite_eq_left hi]
    dsimp only [measureRead, K]
    rw [p.warmTransportCrossedHeldErasedReadout_bind cross route j hj e i]
  · rw [ite_eq_right hi, ite_eq_right hi, Measure.restrict_empty, Measure.bind_zero_left, smul_zero]

/-- Read a checked unnormalized held margin bound at the original
terminal intensity and marking volume. -/
theorem warmTransportCrossedHeldEndpointSampler_signedMargin_le (e : Held)
    (κ : Kernel Held Pos) [IsMarkovKernel κ]
    (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U) {d : ℝ} (hd : 0 < d)
    (M : SignedMeasure Y) (ε : ℝ≥0∞) :
    let labels := (st).warmTransportOrderedHomeLabels tag mark hRoot hFrozen home e
    let hit (i : Fin (m + 1)) := {u : Pos | u i ∈ U}
    let K := p.warmTransportCrossedHeldErasedReadout cross route j hj e
    let sampler := p.warmTransportCrossedHeldEndpointSampler cross route j hj κ home U hHome hU d
    let _ : IsMarkovKernel sampler :=
      p.isMarkovKernel_warmTransportCrossedHeldEndpointSampler cross route j hj κ home U hHome hU hd.le
    ((∑ i ∈ labels,
      (K i ∘ₘ ((κ e).restrict (hit i)).map (deletionRetainedRemainder i)).toSignedMeasure) -
      M).totalVariation univ ≤ ε →
    (((∑ i ∈ labels, (κ e).real (hit i)) / d) • (sampler e).toSignedMeasure -
      d⁻¹ • M).totalVariation univ ≤ ENNReal.ofReal d⁻¹ * ε := by
  intro labels hit K sampler hSampler hBound
  let labelLaw (i : Fin (m + 1)) := K i ∘ₘ ((κ e).restrict (hit i)).map (deletionRetainedRemainder i)
  let mass := (∑ i ∈ labels, (κ e).real (hit i)) / d
  have hm : 0 ≤ mass := div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) hd.le
  have hExact := p.warmTransportCrossedHeldEndpointSampler_apply_weighted_eq cross route j hj e
    κ home U hHome hU hd
  change ENNReal.ofReal mass • sampler e = ∑ i ∈ labels, ENNReal.ofReal d⁻¹ • labelLaw i at hExact
  have hSigned : mass • (sampler e).toSignedMeasure = d⁻¹ • ∑ i ∈ labels, (labelLaw i).toSignedMeasure := by
    ext B hB
    have he := congrArg (fun μ : Measure Y ↦ (μ B).toReal) hExact
    change ((ENNReal.ofReal mass • sampler e) B).toReal =
      ((∑ i ∈ labels, ENNReal.ofReal d⁻¹ • labelLaw i) B).toReal at he
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hm,
      Measure.finsetSum_apply,
      ENNReal.toReal_sum (fun i _ ↦ by
        rw [Measure.smul_apply, smul_eq_mul]
        exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (labelLaw i) B)).ne)] at he
    simp_rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hd.le)] at he
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.toSignedMeasure_apply_measurable hB,
      measureReal_def]
    let ev : SignedMeasure Y →+ ℝ :=
      { toFun := fun W ↦ W B, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    -- Evaluation of the signed sum is the sum of the measured fibres.
    change _ = d⁻¹ * ev (∑ i ∈ labels, (labelLaw i).toSignedMeasure)
    rw [map_sum, Finset.mul_sum]
    change _ = ∑ i ∈ labels, d⁻¹ * (labelLaw i).toSignedMeasure B
    simpa only [Measure.toSignedMeasure_apply_measurable hB, measureReal_def] using he
  have hScale := smul_sub d⁻¹ (∑ i ∈ labels, (labelLaw i).toSignedMeasure) M
  rw [show ((∑ i ∈ labels, (κ e).real (hit i)) / d) = mass from rfl, hSigned, ← hScale]
  simp only [SignedMeasure.totalVariation_eq_variation] at hBound ⊢
  rw [VectorMeasure.variation_smul, Measure.coe_nnreal_smul_apply, ← enorm_eq_nnnorm, ← ofReal_norm,
    Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
  exact mul_le_mul' le_rfl hBound

end WholePeriodCanonicalRawBranch
end
end BoseEinstein
