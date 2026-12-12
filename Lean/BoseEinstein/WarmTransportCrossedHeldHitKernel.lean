import BoseEinstein.WarmTransportCrossedHeldFiniteWeights
import BoseEinstein.WarmTransportHitNormalization

/-! # The original Gibbs hit as a finite kernel on a crossed stratum -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1800000

variable {b : Box} {T : Temperature} {k : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

local notation "X" => Torus b.side
local notation "D" => WholePeriodCanonicalRawBranch.recorded p
local notation "In" => CanonicalAvailableAnchors D p.1
local notation "Out" => CanonicalAvailableAnchors D p.2.1
local notation "s" => WholePeriodCanonicalRawBranch.stitch p
local notation "t" => WholePeriodCanonicalRawBranch.tag p
local notation "F" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k s t
local notation "Y" => (s).RootRemovedFreezeRecord F (t).root
local notation "reserve" => WholePeriodCanonicalRawBranch.warmTransportCrossedReservedAnchor p

variable (cross : CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1 ≃
  CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.2.1)
  (j : WholePeriodCanonicalRawBranch.WarmTransportCrossedHeldIndex p)
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)
  {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
  {home sites U : Set (Torus b.side)} (hHome : MeasurableSet home) (hSites : MeasurableSet sites)
  (hU : MeasurableSet U)

local notation "base" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative p cross
local notation "st" => WholePeriodCanonicalRawBranch.crossedStitch p (base).1 (base).2
local notation "tag" => WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag p (base).1 (base).2 reserve
local notation "order" => WholePeriodCanonicalRawBranch.warmTransportCrossedHeldOrder p j
local notation "marks" => (order).trans (WholePeriodCanonicalRawBranch.warmTransportCrossedFreeMark p (base).1 (base).2)
local notation "hj" => WholePeriodCanonicalRawBranch.warmTransportCrossedHeldOrder_noReserve p j
local notation "hRoot" => p.warmTransportCrossedAuxiliaryTag_notMem (base).1 (base).2 order reserve hj
local notation "hFrozen" => (p.warmTransportCrossedRouteSupport (base).1 (base).2 order).1
local notation "Held" => (st).WarmTransportOrderedHeld tag marks hRoot
local notation "ν" => WholePeriodCanonicalRawBranch.warmTransportCrossedHeldFibreMeasure p cross v r reg clearance cap visitors q sites j
local notation "κ" => WholePeriodCanonicalRawBranch.warmTransportCrossedHeldGibbsKernel p cross v r reg clearance cap visitors hq hq₁ hSites j
local notation "labels" => (st).warmTransportOrderedHomeLabels tag marks hRoot hFrozen home
local notation "A" => (st).warmTransportHeldEndpointHit tag marks hRoot hFrozen home U
local notation "hA" => (st).measurableSet_warmTransportHeldEndpointHit tag marks hRoot hFrozen hHome hU
local notation "K[" d "]" => p.warmTransportCrossedHeldEndpointSampler cross order reserve hj κ home U hHome hU d

include v r reg clearance cap visitors hq hq₁ hSites home U in
/-- Unscaled total Gibbs hit weight on the actual retained physical labels. -/
def warmTransportCrossedHeldHitCount : Held → ℝ :=
  deletionLabelWeight (warmTransportHitEndpointWeight κ A 1)

local notation "hits" => p.warmTransportCrossedHeldHitCount cross j v r reg clearance cap visitors hq hq₁ hSites (home := home) (U := U)

include hHome hU in
theorem measurable_warmTransportCrossedHeldHitCount : Measurable hits :=
  measurable_deletionLabelWeight (measurable_warmTransportHitEndpointWeight κ A hA 1)

theorem warmTransportCrossedHeldHitCount_eq (x : Held) :
    hits x = ∑ i ∈ labels x, (κ x).real {u | u i ∈ U} := by
  unfold warmTransportCrossedHeldHitCount
  simpa only [div_one] using (st).deletionLabelWeight_warmTransportHeldEndpointHit
    tag marks hRoot hFrozen κ home U 1 x

theorem warmTransportCrossedHeldHitCount_mem_Icc (x : Held) :
    hits x ∈ Icc (0 : ℝ) ((j.val.card - 1 + 1 : ℕ) : ℝ) := by
  change (∑ i, warmTransportHitEndpointWeight κ A 1 i x) ∈ _
  constructor
  · exact Finset.sum_nonneg fun i _ ↦ warmTransportHitEndpointWeight_nonneg κ A zero_le_one i x
  · calc
      _ ≤ ∑ _ : Fin (j.val.card - 1 + 1), (1 : ℝ) := by
        exact Finset.sum_le_sum fun i _ ↦ by
          simpa only [warmTransportHitEndpointWeight, div_one] using
            (warmTransportRouteAcceptance_mem_Icc κ (A i) x).2
      _ = _ := by simp

include hHome hU v r reg clearance cap visitors hq hq₁ hSites home U in
/-- Actual hit intensity times its canonical conditional remainder law. -/
def warmTransportCrossedHeldHitKernel (d : ℝ) : Kernel Held Y :=
  warmTransportIntensityKernel K[d]
    ((p.measurable_warmTransportCrossedHeldHitCount cross j v r reg clearance cap visitors hq hq₁
      hHome hSites hU).div_const d)

local notation "hitKernel[" d "]" => p.warmTransportCrossedHeldHitKernel cross j v r reg clearance cap visitors
  hq hq₁ hHome hSites hU d

theorem isFiniteKernel_warmTransportCrossedHeldHitKernel {d : ℝ} (hd : 0 < d) :
    IsFiniteKernel hitKernel[d] := by
  let _ : IsMarkovKernel K[d] :=
    p.isMarkovKernel_warmTransportCrossedHeldEndpointSampler cross order reserve hj κ home U hHome hU hd.le
  exact isFiniteKernel_warmTransportIntensityKernel K[d] _
    (fun x ↦ div_le_div_of_nonneg_right
      (p.warmTransportCrossedHeldHitCount_mem_Icc cross j v r reg clearance cap visitors hq hq₁
        hSites (home := home) (U := U) x).2 hd.le)

theorem warmTransportCrossedHeldHitKernel_comp (d : ℝ) (hd : 0 < d) :
    hitKernel[d] ∘ₘ ν =
      ENNReal.ofReal d⁻¹ • (K[1] ∘ₘ (ν).withDensity (fun x ↦ ENNReal.ofReal (hits x))) := by
  have hKernel : K[d] = K[1] :=
    warmTransportHitEndpointSampler_eq_one κ A hA _ _ hd.ne'
  unfold warmTransportCrossedHeldHitKernel
  rw [warmTransportIntensityKernel_div_comp ν K[d]
    (p.measurable_warmTransportCrossedHeldHitCount cross j v r reg clearance cap visitors hq hq₁
      hHome hSites hU) hd, hKernel]

theorem warmTransportCrossedHeldHitKernel_apply (d : ℝ) (x : Held) :
    hitKernel[d] x = ENNReal.ofReal (hits x / d) • K[d] x := rfl

theorem warmTransportCrossedHeldHitKernel_comp_smul_nameCount (d : ℝ) (hd : 0 < d) :
    p.warmTransportCrossedTerminalNameCount reserve • (hitKernel[d] ∘ₘ ν) =
      ENNReal.ofReal d⁻¹ • p.warmTransportCrossedHeldNamedStratum cross v r reg clearance cap visitors
        hq hq₁ hHome hSites hU j := by
  rw [warmTransportCrossedHeldHitKernel_comp p cross j v r reg clearance cap visitors hq hq₁ hHome hSites hU d hd]
  unfold warmTransportCrossedHeldNamedStratum
  simp only [warmTransportCrossedHeldHitCount_eq, smul_smul, mul_comm]

end
end BoseEinstein.WholePeriodCanonicalRawBranch

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000

variable {b : Box} {T : Temperature} {k : ℕ} (v : Interaction)
  (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "Tag" => WholePeriodCanonicalRecordTag b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k
local notation "Index" => WarmTransportCrossedHeldSourceIndex b T k
local notation "Active" => WarmTransportCrossedHeldActiveIndex b T k
local notation "Y" => WholePeriodCanonicalRemainder b T k
local notation "Y[" i "]" => WholePeriodCanonicalRemainderFibre b T k i
local notation "i.mk" i => (Sigma.mk i : Y[i] → Y)
local notation "W" => warmTransportCrossedHeldSourceWeight (T := T) (k := k) v r reg clearance cap visitors
local notation "V" => warmTransportCrossedHeldSourceFibreMeasure (T := T) (k := k) v r reg clearance cap visitors
local notation "M" => warmTransportCrossedHeldSourceMeasure (T := T) (k := k) v r reg clearance cap visitors
local notation "coeff[" α "," U "," i "]" => ((volume : Measure X) U)⁻¹ *
  wholePeriodCanonicalNormalization b v T * wholePeriodCanonicalMarkWeight b α (rep i).2.2.1

/-- The exact finite endpoint kernel on an active crossed held fibre. The
inactive coordinate has zero terminal intensity. -/
def warmTransportCrossedHeldSourceHitKernel {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {home sites U : Set X} (hHome : MeasurableSet home) (hSites : MeasurableSet sites) (hU : MeasurableSet U)
    (d : ℝ) : ∀ z : Index, Kernel (WarmTransportCrossedHeldSourceFibre z) Y
  | .inl _ => 0
  | .inr z => ((rep z.1).warmTransportCrossedHeldHitKernel z.2.1 z.2.2 v r reg clearance cap visitors
      hq hq₁ hHome hSites hU d).map (i.mk z.1)

local notation "H[" hq "," hq₁ "," hHome "," hSites "," hU "," d "]" =>
  warmTransportCrossedHeldSourceHitKernel (T := T) (k := k) v r reg clearance cap visitors hq hq₁ hHome hSites hU d

theorem isFiniteKernel_warmTransportCrossedHeldSourceHitKernel {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {home sites U : Set X} (hHome : MeasurableSet home) (hSites : MeasurableSet sites) (hU : MeasurableSet U)
    {d : ℝ} (hd : 0 < d) (z : Index) : IsFiniteKernel (H[hq,hq₁,hHome,hSites,hU,d] z) := by
  cases z with
  | inl z => exact inferInstanceAs (IsFiniteKernel (0 : Kernel Unit Y))
  | inr z =>
    unfold warmTransportCrossedHeldSourceHitKernel
    let _ := (rep z.1).isFiniteKernel_warmTransportCrossedHeldHitKernel z.2.1 z.2.2
      v r reg clearance cap visitors hq hq₁ hHome hSites hU hd
    infer_instance

theorem isFiniteKernel_deletionSigmaKernel_warmTransportCrossedHeldSourceHitKernel {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {home sites U : Set X} (hHome : MeasurableSet home) (hSites : MeasurableSet sites) (hU : MeasurableSet U)
    {d : ℝ} (hd : 0 < d) : IsFiniteKernel (deletionSigmaKernel H[hq,hq₁,hHome,hSites,hU,d]) := by
  let K := H[hq,hq₁,hHome,hSites,hU,d]
  let _ (z : Index) : IsFiniteKernel (K z) :=
    isFiniteKernel_warmTransportCrossedHeldSourceHitKernel v r reg clearance cap visitors hq hq₁ hHome hSites hU hd z
  refine ⟨∑ z : Index, (K z).bound, ENNReal.sum_lt_top.mpr (fun z _ ↦ (K z).bound_lt_top), ?_⟩
  rintro ⟨z, x⟩
  exact ((K z).measure_le_bound x univ).trans
    (Finset.single_le_sum (f := fun j : Index ↦ (K j).bound) (fun _ _ ↦ bot_le) (Finset.mem_univ z))

set_option maxHeartbeats 4100000 in
/-- Combining the finite kernels with the full normalized source gives
the exact moving terminal law in density-one units. -/
theorem deletionSigmaKernel_warmTransportCrossedHeldSourceHitKernel_comp (α : ℝ) (hα : 0 < α)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) {home sites U : Set X}
    (hHome : MeasurableSet home) (hSites : MeasurableSet sites) (hU : MeasurableSet U)
    (hVol : 0 < (volume : Measure X).real U) :
    let d := α * (volume : Measure X).real U
    deletionSigmaKernel H[hq,hq₁,hHome,hSites,hU,d] ∘ₘ M α q sites =
      warmTransportGlobalCrossedHeldNamedDeletion (T := T) (k := k) v r reg clearance cap visitors α 1
        hq hq₁ hHome hSites hU := by
  intro d
  have hd : 0 < d := mul_pos hα hVol
  let K := H[hq,hq₁,hHome,hSites,hU,d]
  change deletionSigmaKernel K ∘ₘ M α q sites = _
  rw [warmTransportCrossedHeldSourceMeasure, deletionSigmaKernel_comp_environment, Fintype.sum_sum_type]
  have hInactive : K (.inl ()) ∘ₘ V q sites (.inl ()) = 0 := by
    change (V q sites (.inl ())).bind (0 : Unit → Measure Y) = 0
    exact Measure.bind_zero_right _
  simp only [Fintype.sum_unique, hInactive, smul_zero, zero_add]
  unfold warmTransportGlobalCrossedHeldNamedDeletion
  simp only [ENNReal.ofReal_one, inv_one, one_mul, Finset.smul_sum, smul_smul]
  -- First collect the finite sum by its rooted tag and physical crossing.
  simp only [Fintype.sum_sigma]
  refine Finset.sum_congr (by ext i; simp) fun i _ ↦ ?_
  have hI : Measurable (i.mk i) := (measurableEmbedding_deletionSigmaMk i).measurable
  conv_rhs => rw [← Measure.sum_fintype, Measure.map_sum hI.aemeasurable, Measure.sum_fintype, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  conv_rhs => rw [← Measure.sum_fintype, Measure.map_sum hI.aemeasurable, Measure.sum_fintype, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let p := rep i
  let L := p.warmTransportCrossedHeldHitKernel c j v r reg clearance cap visitors hq hq₁ hHome hSites hU d
  let ν := p.warmTransportCrossedHeldFibreMeasure c v r reg clearance cap visitors q sites j
  let C := p.warmTransportCrossedTerminalNameCount p.warmTransportCrossedReservedAnchor
  let S := p.warmTransportCrossedHeldNamedStratum c v r reg clearance cap visitors hq hq₁ hHome hSites hU j
  let R := (p.warmTransportCrossedHeldEndpointSampler c (p.warmTransportCrossedHeldOrder j) p.warmTransportCrossedReservedAnchor
    (p.warmTransportCrossedHeldOrder_noReserve j)
    (p.warmTransportCrossedHeldGibbsKernel c v r reg clearance cap visitors hq hq₁ hSites j) home U hHome hU 1 ∘ₘ
    ν.withDensity (fun x ↦ ENNReal.ofReal (p.warmTransportCrossedHeldHitCount c j v r reg clearance cap visitors
      hq hq₁ hSites (home := home) (U := U) x)))
  have hKernel : L ∘ₘ ν = ENNReal.ofReal d⁻¹ • R :=
    p.warmTransportCrossedHeldHitKernel_comp c j v r reg clearance cap visitors hq hq₁ hHome hSites hU d hd
  have hStratum : S = C • R := by
    unfold S R C WholePeriodCanonicalRawBranch.warmTransportCrossedHeldNamedStratum
    simp only [WholePeriodCanonicalRawBranch.warmTransportCrossedHeldHitCount_eq]
    rfl
  have hWeight : warmTransportCrossedHeldWeight v α i * ENNReal.ofReal d⁻¹ = coeff[α,U,i] * C :=
    warmTransportCrossedHeldWeight_mul_inverseMarkVolume v i hα hVol
  change warmTransportCrossedHeldWeight v α i • ((L.map (i.mk i)) ∘ₘ ν) = coeff[α,U,i] • S.map (i.mk i)
  rw [← Measure.map_comp ν L hI, hKernel, hStratum, Measure.map_smul _ hI.aemeasurable,
    Measure.map_smul _ hI.aemeasurable, smul_smul, smul_smul, hWeight]

/-- The original density-one canonical terminal law is the finite native
Gibbs projection of the full crossed held source plus its reserved mark. -/
theorem warmTransportTerminalDeletionLaw_eq_crossedHeldHitKernel_add_reserved (α : ℝ) (hα : 0 < α)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) {home sites U : Set X}
    (hHome : MeasurableSet home) (hSites : MeasurableSet sites) (hU : MeasurableSet U)
    (hVol : 0 < (volume : Measure X).real U) (hSubset : home ⊆ sites) :
    let d := α * (volume : Measure X).real U
    warmTransportTerminalDeletionLaw b T k v r reg clearance cap visitors α q home U 1 =
      (deletionSigmaKernel H[hq,hq₁,hHome,hSites,hU,d] ∘ₘ M α q sites) +
        warmTransportGlobalReservedNamedDeletion v r reg clearance cap visitors α q 1 home U := by
  intro d
  rw [deletionSigmaKernel_warmTransportCrossedHeldSourceHitKernel_comp v r reg clearance cap visitors
    α hα hq hq₁ hHome hSites hU hVol]
  exact warmTransportTerminalDeletionLaw_eq_crossedHeldNamed_add_reserved v r reg clearance cap visitors
    α 1 hq hq₁ hHome hSites hU hSubset

end
end BoseEinstein
