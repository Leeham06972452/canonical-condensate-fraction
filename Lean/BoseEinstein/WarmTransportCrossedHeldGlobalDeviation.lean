import BoseEinstein.WarmTransportCrossedHeldHitKernel
import BoseEinstein.WarmTransportCrossedHeldIntensityBudget
import BoseEinstein.WarmTransportCrossedHeldStratumAccounting
import BoseEinstein.WarmTransportCrossedHeldCosts
import BoseEinstein.WarmTransportGlobalHeldIntensityBudget

/-! The exact and ordinary terminal errors on the normalized crossed held law. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private warmTransportCrossedHeld_support warmTransportCrossedRetainedAnchors_eq_stratum
  from BoseEinstein.WarmTransportCrossedHeldNamedAssembly

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 90000

variable {b : Box} {T : Temperature} {k : ℕ} (p : WholePeriodCanonicalRawBranch b T k)
  (cross : CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1 ≃
    CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.2.1)

local notation "X" => Torus b.side
local notation "base" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative p cross
local notation "st" => WholePeriodCanonicalRawBranch.crossedStitch p (base).1 (base).2
local notation "F" => p.tag.frozen
local notation "reserve" => WholePeriodCanonicalRawBranch.warmTransportCrossedReservedAnchor p
local notation "tag" => WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag p (base).1 (base).2 reserve
local notation "active" => WholePeriodCanonicalRawBranch.warmTransportCrossedFreeMark p (base).1 (base).2
local notation "C" => (st).PhysicalFreezeBranchRecord F

private theorem warmTransportCrossedHeldEmpty_observed_le_one (r : ℝ) {home sites U : Set X}
    (hSubset : home ⊆ sites) (z : C) (hz : z ∈ p.warmTransportCrossedHeldEmpty cross r sites) :
    (st).warmTransportObservedTerminalCount F r p.tag.selection home U z ≤ 1 := by
  have hEmptySite : (st).warmTransportRetainedMovingSet tag r sites z.1.1 = ∅ := by
    have h := hz
    change z ∈ {z : C | p.warmTransportCrossedRetainedAnchors cross r sites z = ∅} at h
    erw [warmTransportCrossedRetainedAnchors_eq_stratum p cross r sites ∅] at h
    exact h.trans (Finset.map_empty _)
  have hEmptyHome : (st).warmTransportRetainedMovingSet tag r home z.1.1 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hF, hRoot, hSel, hh, hNear⟩ := (Finset.mem_filter.mp hj).2
    have hMem : j ∈ (st).warmTransportRetainedMovingSet tag r sites z.1.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF, hRoot, hSel, hSubset hh, hNear⟩
    exact Finset.notMem_empty _ (hEmptySite ▸ hMem)
  change (st).warmTransportObservedTerminalCount (tag).frozen r (tag).selection home U z ≤ 1
  simpa only [OpenArmWholePeriodStitch.warmTransportMovingObservedTerminalCount, hEmptyHome,
    Finset.sum_empty, zero_add] using ((st).warmTransportObservedTerminalCount_moving_bounds tag r home U z).2

private theorem integrable_warmTransportCrossedObservedDeviation (r : ℝ) {home U : Set X}
    (hHome : MeasurableSet home) (hU : MeasurableSet U) {d : ℝ} (hd : 0 < d) (target : ℝ)
    (Q : Measure C) [IsFiniteMeasure Q] :
    Integrable (fun z ↦ |((st).warmTransportObservedTerminalCount F r p.tag.selection home U z).toReal / d - target|) Q := by
  have hCount := (st).measurable_warmTransportObservedTerminalCount F r p.tag.selection hHome hU
  apply (integrable_const ((Fintype.card p.stitch.Active : ℝ) / d + |target|)).mono'
    (((hCount.ennreal_toReal.div_const d).sub_const target).abs).aestronglyMeasurable
  exact Eventually.of_forall fun z ↦ by
    have hE : (st).warmTransportEligibleTerminalCount U z.1 ≤ (Fintype.card p.stitch.Active : ℝ≥0∞) := by
      unfold OpenArmWholePeriodStitch.warmTransportEligibleTerminalCount
      calc
        _ ≤ ∑ _i : p.stitch.Active, (1 : ℝ≥0∞) := by
          apply Finset.sum_le_sum
          intro l _
          by_cases hl : (st).physicalFreezeEnds z.1 l 0 ∈ U <;> simp [Set.indicator, hl]
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hC := ((st).warmTransportObservedTerminalCount_le_eligible F r p.tag.selection home U z).trans hE
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact (abs_sub _ _).trans (add_le_add ((abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hd.le)).trans_le
      (div_le_div_of_nonneg_right (ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hC) hd.le)) le_rfl)

variable (j : p.WarmTransportCrossedHeldIndex) (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "order" => WholePeriodCanonicalRawBranch.warmTransportCrossedHeldOrder p j
local notation "marks" => (order).trans active
local notation "hRoot" => p.warmTransportCrossedAuxiliaryTag_notMem (base).1 (base).2 order reserve
  (p.warmTransportCrossedHeldOrder_noReserve j)
local notation "hFrozen" => (p.warmTransportCrossedRouteSupport (base).1 (base).2 order).1
local notation "Held" => (st).WarmTransportOrderedHeld tag marks hRoot
local notation "Pos" => Fin (j.val.card - 1 + 1) → X
local notation "E" => (st).warmTransportOrderedClosedRoute tag marks hRoot
local notation "P[" q "]" => wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors p (base).1 (base).2 q
local notation "ν[" q "," sites "]" => p.warmTransportCrossedHeldFibreMeasure cross v r reg clearance cap visitors q sites j
local notation "S[" sites "]" => p.warmTransportCrossedHeldStratum cross r sites j

/-- The actual crossed Gibbs hit intensity inherits the observed count
error on its own retained physical stratum with one reserved mark. -/
theorem integral_warmTransportCrossedHeldHitCount_div_deviation_le
    {home sites U : Set X} (hHome : MeasurableSet home) (hSites : MeasurableSet sites)
    (hU : MeasurableSet U) (hSubset : home ⊆ sites)
    {q d : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hd : 0 < d) (target : ℝ) :
    let Q := (P[q]).restrict S[sites]
    let hit := p.warmTransportCrossedHeldHitCount cross j v r reg clearance cap visitors hq hq₁ hSites
      (home := home) (U := U)
    (∫ e, |hit e / d - target| ∂ν[q,sites]) ≤
      (∫ z, |((st).warmTransportObservedTerminalCount F r p.tag.selection home U z).toReal / d - target| ∂Q) +
        Q.real univ / d := by
  intro Q₀ hit
  let P : Measure C := P[q]
  let Q : Measure C := P.restrict S[sites]
  change (∫ e, |hit e / d - target| ∂ν[q,sites]) ≤
    (∫ z : C, |((st).warmTransportObservedTerminalCount F r p.tag.selection home U z).toReal / d - target| ∂Q) +
      Q.real univ / d
  let _ : IsFiniteMeasure P := p.isFiniteMeasure_warmTransportCrossedHeldSource cross v r reg clearance cap visitors hq hq₁
  let _ : IsFiniteMeasure Q := isFiniteMeasure_of_le P (Measure.restrict_le_self : Q ≤ P)
  let ν := ν[q,sites]
  let κ := p.warmTransportCrossedHeldGibbsKernel cross v r reg clearance cap visitors hq hq₁ hSites j
  let count := (st).warmTransportOrderedTerminalCount tag marks hRoot hFrozen home U
  let f (z : Held × Pos) := count z / d - target
  let _ : IsFiniteMeasure ν := p.isFiniteMeasure_warmTransportCrossedHeldFibreMeasure cross v r reg clearance cap visitors hq hq₁ sites j
  let _ : IsMarkovKernel κ := p.isMarkovKernel_warmTransportCrossedHeldGibbsKernel cross v r reg clearance cap visitors hq hq₁ hSites j
  have hMap : Q.map E = ν ⊗ₘ κ := (p.exists_markov_warmTransportCrossedHeldFibreMeasure
    cross v r reg clearance cap visitors hq hq₁ hSites j).choose_spec.2.2
  have hf : Measurable f := (((st).measurable_warmTransportOrderedTerminalCount tag marks hRoot hFrozen hHome hU).div_const d).sub_const _
  let bound := ((j.val.card - 1 + 1 : ℕ) : ℝ) / d + |target|
  have hfI : Integrable f (ν ⊗ₘ κ) := by
    apply (integrable_const bound).mono' hf.aestronglyMeasurable
    exact Eventually.of_forall fun z ↦ by
      obtain ⟨h₀, h₁⟩ := (st).warmTransportOrderedTerminalCount_mem_Icc tag marks hRoot hFrozen home U z
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add ((abs_of_nonneg (div_nonneg h₀ hd.le)).trans_le
        (div_le_div_of_nonneg_right h₁ hd.le)) le_rfl)
  have hMean (e : Held) : (∫ u, f (e, u) ∂κ e) = hit e / d - target := by
    have hI : Integrable (fun u ↦ count (e,u)) (κ e) := by
      apply (integrable_const ((j.val.card - 1 + 1 : ℕ) : ℝ)).mono'
        (((st).measurable_warmTransportOrderedTerminalCount tag marks hRoot hFrozen hHome hU).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      exact Eventually.of_forall fun u ↦ by
        obtain ⟨h₀, h₁⟩ := (st).warmTransportOrderedTerminalCount_mem_Icc tag marks hRoot hFrozen home U (e,u)
        change ‖count (e,u)‖ ≤ _
        erw [Real.norm_of_nonneg h₀]
        exact h₁
    change (∫ u, count (e,u) / d - target ∂κ e) = _
    rw [integral_sub (hI.div_const d) (integrable_const target), integral_div, integral_const, probReal_univ, one_smul,
      (st).integral_warmTransportOrderedTerminalCount tag marks hRoot hFrozen home hU e (κ e)]
    have hHit := p.warmTransportCrossedHeldHitCount_eq cross j v r reg clearance cap visitors hq hq₁ hSites
      (home := home) (U := U) e
    change hit e = _ at hHit
    erw [hHit]
  have h := integral_abs_kernelMean_le ν κ hf.stronglyMeasurable hfI
  simp_rw [hMean] at h
  erw [← hMap, integral_map (E).measurable.aemeasurable hf.abs.aestronglyMeasurable] at h
  let g (z : C) := |((st).warmTransportObservedTerminalCount F r p.tag.selection home U z).toReal / d - target|
  have hGI : Integrable g Q := p.integrable_warmTransportCrossedObservedDeviation cross r hHome hU hd target Q
  have hfIQ : Integrable (fun z : C ↦ |f (E z)|) Q := by
    apply (integrable_map_measure hf.abs.aestronglyMeasurable (E).measurable.aemeasurable).mp
    erw [hMap]
    exact hfI.abs
  have hLocalCost : Integrable (fun _ : C ↦ 1 / d) Q := integrable_const _
  have hSup : (∫ z, |f (E z)| ∂Q) ≤ ∫ z, g z + 1 / d ∂Q := by
    apply integral_mono_ae hfIQ (hGI.add hLocalCost)
    have hS : MeasurableSet S[sites] := (st).measurableSet_warmTransportClosedRetainedStratum tag r hSites (j.val.map active)
    filter_upwards [ae_restrict_mem (μ := P) hS]
      with z hz
    have hStratum : (st).warmTransportRetainedMovingSet tag r sites z.1.1 = deletionOrderedRouteSupport marks := by
      rw [warmTransportCrossedHeld_support p cross j]
      exact hz
    have hCount := (st).warmTransportMovingObservedTerminalCount_toReal_eq_ordered tag marks hRoot hFrozen r
      (U := U) hSubset z hStratum
    have hObs := (st).warmTransportMovingObservedDeviation_le tag r home U z hd target
    change |count (E z) / d - target| ≤ g z + 1 / d
    calc
      _ = |((st).warmTransportMovingObservedTerminalCount tag r home U z).toReal / d - target| :=
        congrArg (fun n : ℝ ↦ |n / d - target|) hCount.symm
      _ ≤ _ := hObs
  rw [integral_add hGI hLocalCost, integral_const, smul_eq_mul, mul_one_div] at hSup
  exact h.trans hSup

end
end BoseEinstein.WholePeriodCanonicalRawBranch

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private warmTransportReservedObservedTerminalCount_toReal_le from BoseEinstein.WarmTransportGlobalHeldIntensityBudget
open private warmTransportCrossedRetainedAnchors_eq_stratum from BoseEinstein.WarmTransportCrossedHeldNamedAssembly

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 100000

variable {b : Box} {T : Temperature} {k : ℕ} (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "B" => WarmTransportClosedBranch b
local notation "Tag" => WholePeriodCanonicalRecordTag b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k
local notation "Source" => WarmTransportCrossedHeldSource b T k
local notation "Index" => WarmTransportCrossedHeldSourceIndex b T k
local notation "Active" => WarmTransportCrossedHeldActiveIndex b T k
local notation "Reserved" => WarmTransportReservedEnvironment b T k
local notation "Cross[" i "]" => CanonicalAvailableAnchors (rep i).recorded (rep i).1 ≃
  CanonicalAvailableAnchors (rep i).recorded (rep i).2.1
local notation "base[" i "," c "]" => (rep i).warmTransportCrossedOrbitRepresentative c
local notation "st[" i "," c "]" => (rep i).crossedStitch (base[i,c]).1 (base[i,c]).2
local notation "C[" i "," c "]" => (st[i,c]).PhysicalFreezeBranchRecord (rep i).tag.frozen
local notation "P[" q "," i "," c "]" =>
  wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors (rep i) (base[i,c]).1 (base[i,c]).2 q
local notation "Q[" q "," sites "," i "," c "," j "]" => (P[q,i,c]).restrict ((rep i).warmTransportCrossedHeldStratum c r sites j)
local notation "ν[" q "," sites "," i "," c "," j "]" =>
  (rep i).warmTransportCrossedHeldFibreMeasure c v r reg clearance cap visitors q sites j
local notation "count[" i "," c "," home "," U "]" =>
  (st[i,c]).warmTransportObservedTerminalCount (rep i).tag.frozen r (rep i).tag.selection home U
local notation "M[" α "," q "," sites "]" => warmTransportCrossedHeldSourceMeasure (b := b) (T := T) (k := k)
  v r reg clearance cap visitors α q sites
local notation "reserved[" α "," q "]" => warmTransportReservedEnvironmentMeasure b T k v r reg clearance cap visitors α q
local notation "closed[" α "," q "]" => warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q
local notation "Sec[" q "," a "," i "]" => warmTransportReservedSectionMeasure b T k v r reg clearance cap visitors q a i
local notation "w[" α "," m "]" => wholePeriodCanonicalNormalization b v T *
  ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ α) m)
local notation "W[" α "," i "]" => warmTransportCrossedHeldWeight v α i
local notation "empty[" i "," c "," sites "]" => (rep i).warmTransportCrossedHeldEmpty c r sites
local notation "inactive[" α "," q "]" => ∑ a : B, w[α,a.2.2] * (Sec[q,a,.inl ()] univ +
  ∑ i : WarmTransportUnreservedSelection b T k a, Sec[q,a,.inr (.inl i)] univ)

private theorem lintegral_warmTransportReservedDeviation_eq (α q d target cost : ℝ) {home U : Set X}
    (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    let obs (z : Reserved) := (warmTransportReservedObservedTerminalCount b T k r home U z.1 z.2.1 z.2.2).toReal
    (∫⁻ z, ENNReal.ofReal (|obs z / d - target| + cost) ∂reserved[α,q]) =
      inactive[α,q] * ENNReal.ofReal (|0 - target| + cost) +
        ∑ i : Tag, ∑ c : Cross[i], W[α,i] * ∫⁻ z, ENNReal.ofReal (|(count[i,c,home,U] z).toReal / d - target| + cost) ∂P[q,i,c] := by
  intro obs
  let g (x : ℝ≥0∞) := ENNReal.ofReal (|x.toReal / d - target| + cost)
  let G (z : Reserved) := g (warmTransportReservedObservedTerminalCount b T k r home U z.1 z.2.1 z.2.2)
  have hg : Measurable g := (((measurable_id.ennreal_toReal.div_const d).sub_const target).abs.add_const cost).ennreal_ofReal
  have hCount : Measurable (fun z : Reserved ↦ warmTransportReservedObservedTerminalCount b T k r home U z.1 z.2.1 z.2.2) :=
    measurable_deletionSigmaFamily fun a ↦ measurable_deletionSigmaFamily
      (measurable_warmTransportReservedObservedTerminalCount b T k r hHome hU a)
  have hG : Measurable G := hg.comp hCount
  have hTransfer := sum_warmTransportCrossedReservedSource_lintegral_readout (b := b) (T := T) (k := k)
    v r reg clearance cap visitors (base := 4) (depth := 0) (by norm_num) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 α q hHome hU
    (g := fun z ↦ g z.1) (hg.comp measurable_fst)
  have hZero : g 0 = ENNReal.ofReal (|0 - target| + cost) := by simp [g]
  rw [← hZero]
  change (∫⁻ z, G z ∂reserved[α,q]) = inactive[α,q] * g 0 +
    (∑ i : Tag, ∑ c : Cross[i], W[α,i] * ∫⁻ z, g (count[i,c,home,U] z) ∂P[q,i,c])
  rw [hTransfer, warmTransportReservedEnvironmentMeasure, lintegral_deletionSigmaEnvironment _ _ hG, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_assoc (w[α,a.2.2]), ← mul_add]
  congr 1
  let GA (z : WarmTransportReservedBranchRecord b T k a) := G ⟨a, z⟩
  have hGA : Measurable GA := hG.comp (measurableEmbedding_deletionSigmaMk a).measurable
  rw [warmTransportReservedBranchMeasure, lintegral_deletionSigmaEnvironment _ _ hGA]
  simp only [one_mul, Fintype.sum_sum_type, Fintype.sum_unique]
  have hNoMark (z : WarmTransportReservedSectionRecord b T k a (.inl ())) : GA ⟨.inl (), z⟩ = g 0 := rfl
  have hNoFree (i : WarmTransportUnreservedSelection b T k a)
      (z : WarmTransportReservedSectionRecord b T k a (.inr (.inl i))) : GA ⟨.inr (.inl i), z⟩ = g 0 := rfl
  have hFree (i : WarmTransportReservedSelection b T k a)
      (z : WarmTransportReservedSectionRecord b T k a (.inr (.inr i))) :
      GA ⟨.inr (.inr i), z⟩ = g (warmTransportEnvironmentObservedTerminalCount b T k r home U
        (warmTransportFreeRootClosedEnvironment b T k a (warmTransportReservedTag b T k a i) z)) := rfl
  simp only [hNoMark, hNoFree, hFree, lintegral_const, add_assoc, add_mul, Finset.sum_mul, mul_comm (g 0)]
  rfl

private theorem integral_warmTransportCrossedHeldSource_deviation_le_of_strata
    {home sites U : Set X} (hHome : MeasurableSet home) (hSites : MeasurableSet sites)
    (hU : MeasurableSet U) (hSub : home ⊆ sites) (α : ℝ) {q d cost : ℝ}
    (hq : 0 < q) (hq₁ : q ≤ 1) (hd : 0 < d) (hCost : 1 / d ≤ cost) (target : ℝ)
    (hProb : IsProbabilityMeasure (closed[α,q]))
    (L : Source → ℝ) (hL : Measurable L) (hL₀ : L ⟨.inl (), ()⟩ = 0)
    {bound : ℝ} (hBound : ∀ z, ‖L z‖ ≤ bound)
    (hLocal : ∀ (i : Tag) (c : Cross[i]) (j : (rep i).WarmTransportCrossedHeldIndex),
      (∫ e, |L ⟨.inr ⟨i,c,j⟩, e⟩ - target| ∂ν[q,sites,i,c,j]) ≤
        (∫ z, |(count[i,c,home,U] z).toReal / d - target| ∂Q[q,sites,i,c,j]) +
          (Q[q,sites,i,c,j]).real univ * cost) :
    (∫ e, |L e - target| ∂M[α,q,sites]) ≤
      (∫ z, |(warmTransportEnvironmentObservedTerminalCount b T k r home U z).toReal / d - target| ∂closed[α,q]) + cost := by
  let D (e : Source) := |L e - target|
  let g (x : ℝ≥0∞) := ENNReal.ofReal (|x.toReal / d - target| + cost)
  let f (i : Tag) (c : Cross[i]) (z : C[i,c]) := g (count[i,c,home,U] z)
  have hCost₀ : 0 ≤ cost := (div_nonneg zero_le_one hd.le).trans hCost
  have hD : Measurable D := (hL.sub_const _).abs
  have hAbs (e : Source) : ‖D e‖ ≤ bound + |target| := by
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact (abs_sub _ _).trans (add_le_add (by simpa only [Real.norm_eq_abs] using hBound e) le_rfl)
  have hDI {R : Type} [MeasurableSpace R] {μ : Measure R} [IsFiniteMeasure μ] {read : R → Source}
      (hRead : Measurable read) : Integrable (fun e ↦ D (read e)) μ :=
    (integrable_const _).mono' (hD.comp hRead).aestronglyMeasurable (Eventually.of_forall fun e ↦ hAbs (read e))
  have hCross (i : Tag) (c : Cross[i]) :
      P[q,i,c] (empty[i,c,sites]) * ENNReal.ofReal |0 - target| +
        ∑ j : (rep i).WarmTransportCrossedHeldIndex, ∫⁻ e, ENNReal.ofReal (D ⟨.inr ⟨i,c,j⟩, e⟩) ∂ν[q,sites,i,c,j] ≤
      ∫⁻ z, f i c z ∂P[q,i,c] := by
    let p := rep i
    let P : Measure C[i,c] := P[q,i,c]
    let _ : IsFiniteMeasure P := p.isFiniteMeasure_warmTransportCrossedHeldSource c v r reg clearance cap visitors hq hq₁
    have hE : MeasurableSet (empty[i,c,sites]) := by
      change MeasurableSet {z : C[i,c] | p.warmTransportCrossedRetainedAnchors c r sites z = ∅}
      erw [warmTransportCrossedRetainedAnchors_eq_stratum p c r sites ∅]
      exact (st[i,c]).measurableSet_warmTransportClosedRetainedStratum
        (p.warmTransportCrossedAuxiliaryTag (base[i,c]).1 (base[i,c]).2 p.warmTransportCrossedReservedAnchor) r hSites _
    let E₀ : Set C[i,c] := empty[i,c,sites]
    let Qc (j : p.WarmTransportCrossedHeldIndex) : Measure C[i,c] := Q[q,sites,i,c,j]
    have hSplit : (∫⁻ z, f i c z ∂P) = (∫⁻ z in E₀, f i c z ∂P) +
        ∑ j : p.WarmTransportCrossedHeldIndex, ∫⁻ z, f i c z ∂Q[q,sites,i,c,j] := by
      have hP : P = P.restrict E₀ + ∑ j, Qc j :=
        p.warmTransportCrossedHeldStratum_sum_restrict c P r hSites
      nth_rewrite 1 [hP]
      erw [lintegral_add_measure, lintegral_finsetSum_measure]
      rfl
    change P E₀ * ENNReal.ofReal |0 - target| + _ ≤ ∫⁻ z, f i c z ∂P
    rw [hSplit]
    refine add_le_add ?_ (Finset.sum_le_sum fun j _ ↦ ?_)
    · have hMass : P E₀ * ENNReal.ofReal |0 - target| = ∫⁻ _z in E₀, ENNReal.ofReal |0 - target| ∂P := by
        rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
      rw [hMass]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hE] with z hz
      have hC := WholePeriodCanonicalRawBranch.warmTransportCrossedHeldEmpty_observed_le_one p c r (U := U) hSub z hz
      let x : ℝ := (count[i,c,home,U] z).toReal
      have hReal : x ≤ 1 := by
        simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hC
      have hx : 0 ≤ x / d := div_nonneg ENNReal.toReal_nonneg hd.le
      apply ENNReal.ofReal_le_ofReal
      change |0 - target| ≤ |x / d - target| + cost
      calc
        _ ≤ |0 - x / d| + |x / d - target| := abs_sub_le _ _ _
        _ = |x / d - target| + x / d := by rw [zero_sub, abs_neg, abs_of_nonneg hx, add_comm]
        _ ≤ _ := add_le_add le_rfl ((div_le_div_of_nonneg_right hReal hd.le).trans hCost)
    · let Q : Measure C[i,c] := Q[q,sites,i,c,j]
      let ν := ν[q,sites,i,c,j]
      let _ : IsFiniteMeasure ν := p.isFiniteMeasure_warmTransportCrossedHeldFibreMeasure c v r reg clearance cap visitors hq hq₁ sites j
      let _ : IsFiniteMeasure Q := isFiniteMeasure_of_le P (Measure.restrict_le_self : Q ≤ P)
      let G (z : C[i,c]) := |(count[i,c,home,U] z).toReal / d - target|
      have hGI : Integrable G Q := p.integrable_warmTransportCrossedObservedDeviation c r hHome hU hd target Q
      have hGI' : Integrable (fun z ↦ G z + cost) Q := hGI.add (integrable_const cost)
      change (∫⁻ e, ENNReal.ofReal (D ⟨.inr ⟨i,c,j⟩, e⟩) ∂ν) ≤ ∫⁻ z, ENNReal.ofReal (G z + cost) ∂Q
      rw [← ofReal_integral_eq_lintegral_ofReal (hDI (μ := ν) (measurableEmbedding_deletionSigmaMk (.inr ⟨i,c,j⟩ : Index)).measurable)
        (Eventually.of_forall fun _ ↦ abs_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hGI' (Eventually.of_forall fun _ ↦ add_nonneg (abs_nonneg _) hCost₀)]
      apply ENNReal.ofReal_le_ofReal
      rw [integral_add hGI (integrable_const cost), integral_const, smul_eq_mul]
      exact hLocal i c j
  have hInactive : (∫⁻ z, ENNReal.ofReal (D z) ∂M[α,q,sites]) ≤
      inactive[α,q] * ENNReal.ofReal |0 - target| +
        ∑ i : Tag, ∑ c : Cross[i], W[α,i] * ∫⁻ z, f i c z ∂P[q,i,c] := by
    rw [warmTransportCrossedHeldSourceMeasure, lintegral_deletionSigmaEnvironment _ _ hD.ennreal_ofReal, Fintype.sum_sum_type]
    have hOff : (∫⁻ y, ENNReal.ofReal (D ⟨.inl (), y⟩) ∂(Measure.dirac () : Measure Unit)) = ENNReal.ofReal |0 - target| := calc
      _ = ∫⁻ _y, ENNReal.ofReal |0 - target| ∂(Measure.dirac () : Measure Unit) := by
        apply lintegral_congr
        rintro ⟨⟩
        change ENNReal.ofReal |L ⟨.inl (), ()⟩ - target| = _
        rw [hL₀]
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
    simp only [Fintype.sum_unique]
    change warmTransportCrossedHeldSourceWeight v r reg clearance cap visitors α q sites (.inl ()) *
      (∫⁻ y, ENNReal.ofReal (D ⟨.inl (), y⟩) ∂(Measure.dirac () : Measure Unit)) +
        (∑ z : Active, W[α,z.1] * ∫⁻ e, ENNReal.ofReal (D ⟨.inr z,e⟩) ∂ν[q,sites,z.1,z.2.1,z.2.2]) ≤ _
    rw [hOff, warmTransportCrossedHeldSourceWeight_rejected_eq v r reg clearance cap visitors α q hSites hProb]
    have hActive : (∑ z : Active, W[α,z.1] * ∫⁻ e, ENNReal.ofReal (D ⟨.inr z,e⟩) ∂ν[q,sites,z.1,z.2.1,z.2.2]) =
        ∑ i : Tag, ∑ c : Cross[i], W[α,i] * ∑ j : (rep i).WarmTransportCrossedHeldIndex,
          ∫⁻ e, ENNReal.ofReal (D ⟨.inr ⟨i,c,j⟩,e⟩) ∂ν[q,sites,i,c,j] := by
      simp only [Fintype.sum_sigma, Finset.mul_sum]
      exact Finset.sum_congr (by ext i; simp only [Finset.mem_univ]) (fun _ _ ↦ rfl)
    have hEmptySum : (∑ i : Tag, ∑ c : Cross[i], W[α,i] * P[q,i,c] (empty[i,c,sites])) * ENNReal.ofReal |0 - target| =
        ∑ i : Tag, ∑ c : Cross[i], W[α,i] * (P[q,i,c] (empty[i,c,sites]) * ENNReal.ofReal |0 - target|) := by
      simp only [Finset.sum_mul, mul_assoc]
    rw [hActive, add_mul, add_assoc, hEmptySum, ← Finset.sum_add_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun c _ ↦ by rw [← mul_add]; exact mul_le_mul' le_rfl (hCross i c)
  have hCmp := hInactive.trans (add_le_add (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hCost₀))) le_rfl)
  rw [← lintegral_warmTransportReservedDeviation_eq v r reg clearance cap visitors α q d target cost hHome hU] at hCmp
  let _ : IsProbabilityMeasure (M[α,q,sites]) := isProbabilityMeasure_warmTransportCrossedHeldSourceMeasure v r reg clearance cap visitors α q hSites hProb
  let _ : IsProbabilityMeasure (reserved[α,q]) := by
    let _ := hProb
    rw [← map_warmTransportReserveEnvironment b T k v r reg clearance cap visitors α q]
    infer_instance
  let obs (z : Reserved) := |(warmTransportReservedObservedTerminalCount b T k r home U z.1 z.2.1 z.2.2).toReal / d - target|
  have hObsM : Measurable obs := by
    have hCount : Measurable (fun z : Reserved ↦ warmTransportReservedObservedTerminalCount b T k r home U z.1 z.2.1 z.2.2) :=
      measurable_deletionSigmaFamily fun a ↦ measurable_deletionSigmaFamily
        (measurable_warmTransportReservedObservedTerminalCount b T k r hHome hU a)
    exact ((hCount.ennreal_toReal.div_const d).sub_const target).abs
  have hObs : Integrable obs (reserved[α,q]) := by
    apply (integrable_const ((b.particles : ℝ) / d + |target|)).mono' hObsM.aestronglyMeasurable
    exact Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact (abs_sub _ _).trans (add_le_add ((abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hd.le)).trans_le
        (div_le_div_of_nonneg_right (warmTransportReservedObservedTerminalCount_toReal_le r home U z) hd.le)) le_rfl)
  have hG₀ : ∀ z, 0 ≤ obs z + cost := fun _ ↦ add_nonneg (abs_nonneg _) hCost₀
  change (∫⁻ z, ENNReal.ofReal (D z) ∂M[α,q,sites]) ≤ ∫⁻ z, ENNReal.ofReal (obs z + cost) ∂reserved[α,q] at hCmp
  have hDevI : Integrable D (M[α,q,sites]) := hDI (μ := M[α,q,sites]) (read := id) measurable_id
  have hObsI : Integrable (fun z ↦ obs z + cost) (reserved[α,q]) := hObs.add (integrable_const cost)
  rw [← ofReal_integral_eq_lintegral_ofReal hDevI
    (Eventually.of_forall fun _ ↦ abs_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hObsI (Eventually.of_forall hG₀)] at hCmp
  have hLe := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (μ := reserved[α,q]) hG₀)).mp hCmp
  rw [integral_add hObs (integrable_const cost), integral_const, probReal_univ, one_smul] at hLe
  unfold obs at hLe
  rw [integral_warmTransportReservedObservedTerminalDeviation b T k v r reg clearance cap visitors α q d target hHome hU] at hLe
  exact hLe

section Hit

variable {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) {home sites U : Set (Torus b.side)}
  (hHome : MeasurableSet home) (hSites : MeasurableSet sites) (hU : MeasurableSet U)

include hq hq₁ hHome hSites hU

local notation "H[" d "]" => warmTransportCrossedHeldSourceHitKernel (b := b) (T := T) (k := k)
  v r reg clearance cap visitors (q := q) hq hq₁ (home := home) (sites := sites) (U := U) hHome hSites hU d
local notation "K[" d "]" => deletionSigmaKernel (J := Index)
  (E := WarmTransportCrossedHeldSourceFibre (b := b) (T := T) (k := k))
  (Y := WholePeriodCanonicalRemainder b T k) H[d]
local notation "hit[" i "," c "," j "]" => (rep i).warmTransportCrossedHeldHitCount c j v r reg clearance cap visitors
  (q := q) hq hq₁ (sites := sites) hSites (home := home) (U := U)

/-- The actual finite hit kernel carries the exact total Gibbs hit weight. -/
theorem warmTransportCrossedHeldSourceHitKernel_active_real_univ {d : ℝ} (hd : 0 < d)
    (z : Active) (e : WarmTransportCrossedHeldActiveFibre z) :
    (K[d] (⟨.inr z, e⟩ : Source)).real univ = hit[z.1,z.2.1,z.2.2] e / d := by
  let i := z.1
  let c := z.2.1
  let j := z.2.2
  let p := rep i
  let κ := p.warmTransportCrossedHeldGibbsKernel c v r reg clearance cap visitors (q := q) hq hq₁ (sites := sites) hSites j
  let H := p.warmTransportCrossedHeldHitKernel c j v r reg clearance cap visitors (q := q) hq hq₁
    (home := home) (sites := sites) (U := U) hHome hSites hU d
  let L := p.warmTransportCrossedHeldEndpointSampler c (p.warmTransportCrossedHeldOrder j) p.warmTransportCrossedReservedAnchor
    (p.warmTransportCrossedHeldOrder_noReserve j) κ home U hHome hU d
  let incl : WholePeriodCanonicalRemainderFibre b T k i → WholePeriodCanonicalRemainder b T k := Sigma.mk i
  have hIncl : Measurable incl := (measurableEmbedding_deletionSigmaMk i).measurable
  let _ : IsMarkovKernel L := p.isMarkovKernel_warmTransportCrossedHeldEndpointSampler c (p.warmTransportCrossedHeldOrder j)
    p.warmTransportCrossedReservedAnchor (p.warmTransportCrossedHeldOrder_noReserve j) κ home U hHome hU hd.le
  have hHit := p.warmTransportCrossedHeldHitKernel_apply c j v r reg clearance cap visitors (q := q) hq hq₁
    (home := home) (sites := sites) (U := U) hHome hSites hU d e
  change H e = ENNReal.ofReal (hit[i,c,j] e / d) • L e at hHit
  rw [deletionSigmaKernel_apply]
  change ((H.map incl) e).real univ = _
  rw [Kernel.map_apply _ hIncl, Measure.real_def, Measure.map_apply hIncl MeasurableSet.univ, preimage_univ,
    hHit, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one, ENNReal.toReal_ofReal]
  exact div_nonneg (p.warmTransportCrossedHeldHitCount_mem_Icc c j v r reg clearance cap visitors
    (q := q) hq hq₁ (sites := sites) hSites (home := home) (U := U) e).1 hd.le

theorem integrable_warmTransportCrossedHeldSourceHitKernel_real_univ {d : ℝ} (hd : 0 < d)
    (μ : Measure Source) [IsFiniteMeasure μ] : Integrable (fun e ↦ (K[d] e).real univ) μ := by
  let K := K[d]
  let _ : IsFiniteKernel K := isFiniteKernel_deletionSigmaKernel_warmTransportCrossedHeldSourceHitKernel
    (b := b) (T := T) (k := k) v r reg clearance cap visitors (q := q) hq hq₁
    (home := home) (sites := sites) (U := U) hHome hSites hU hd
  change Integrable (fun e ↦ (K e).real univ) μ
  apply (integrable_const K.bound.toReal).mono' (K.measurable_coe MeasurableSet.univ).ennreal_toReal.aestronglyMeasurable
  exact Eventually.of_forall fun e ↦ by
    change ‖(K e univ).toReal‖ ≤ _
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono K.bound_lt_top.ne (K.measure_le_bound e univ)

/-- The mass of the original finite hit kernel converges to the physical
target on the actual normalized crossed held source, including its
inactive coordinate. -/
theorem integral_warmTransportCrossedHeldSourceHitKernel_deviation_le (α : ℝ) {d : ℝ}
    (hd : 0 < d) (hSub : home ⊆ sites) (target : ℝ) (hProb : IsProbabilityMeasure (closed[α,q])) :
    (∫ e, |(K[d] e).real univ - target| ∂M[α,q,sites]) ≤
      (∫ z, |(warmTransportEnvironmentObservedTerminalCount b T k r home U z).toReal / d - target| ∂closed[α,q]) + 1 / d := by
  let f (e : Source) := (K[d] e).real univ
  have hf : Measurable f := ((K[d]).measurable_coe MeasurableSet.univ).ennreal_toReal
  have h₀ : f ⟨.inl (), ()⟩ = 0 := by
    unfold f
    rw [deletionSigmaKernel_apply]
    change (0 : Measure (WholePeriodCanonicalRemainder b T k)).real univ = 0
    simp [Measure.real_def]
  let K := K[d]
  let _ : IsFiniteKernel K := isFiniteKernel_deletionSigmaKernel_warmTransportCrossedHeldSourceHitKernel
    (b := b) (T := T) (k := k) v r reg clearance cap visitors (q := q) hq hq₁
    (home := home) (sites := sites) (U := U) hHome hSites hU hd
  have hBound (e : Source) : ‖f e‖ ≤ K.bound.toReal := by
    change ‖(K e univ).toReal‖ ≤ _
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono K.bound_lt_top.ne (K.measure_le_bound e univ)
  apply integral_warmTransportCrossedHeldSource_deviation_le_of_strata v r reg clearance cap visitors hHome hSites hU hSub
    α hq hq₁ hd le_rfl target hProb f hf h₀ hBound
  intro i c j
  let z : Active := ⟨i,c,j⟩
  have h := (rep i).integral_warmTransportCrossedHeldHitCount_div_deviation_le c j v r reg clearance cap visitors
    hHome hSites hU hSub hq hq₁ hd target
  change (∫ e, |(K[d] ⟨.inr z,e⟩).real univ - target| ∂ν[q,sites,i,c,j]) ≤ _
  simp_rw [warmTransportCrossedHeldSourceHitKernel_active_real_univ (b := b) (T := T) (k := k)
    v r reg clearance cap visitors (q := q) hq hq₁ (home := home) (sites := sites) (U := U) hHome hSites hU hd z]
  simpa only [mul_one_div] using h

end Hit

local notation "p[" z "]" => rep z.1
local notation "reserve[" z "]" => (p[z]).warmTransportCrossedReservedAnchor
local notation "a[" z "]" => (base[z.1,z.2.1]).1
local notation "c[" z "]" => (base[z.1,z.2.1]).2
local notation "st[" z "]" => st[z.1,z.2.1]
local notation "tag[" z "]" => (p[z]).warmTransportCrossedAuxiliaryTag a[z] c[z] reserve[z]
local notation "order[" z "]" => (p[z]).warmTransportCrossedHeldOrder z.2.2
local notation "marks[" z "]" => (order[z]).trans ((p[z]).warmTransportCrossedFreeMark a[z] c[z])
local notation "hRoot[" z "]" => (p[z]).warmTransportCrossedAuxiliaryTag_notMem a[z] c[z] order[z] reserve[z]
  ((p[z]).warmTransportCrossedHeldOrder_noReserve z.2.2)
local notation "hFrozen[" z "]" => ((p[z]).warmTransportCrossedRouteSupport a[z] c[z] order[z]).1
local notation "fill[" z "]" => (p[z]).stitch.canonicalFreezeFill (p[z]).tag.root
local notation "weight[" z "]" => (st[z]).warmTransportOrderedEndpointLabelWeight tag[z] marks[z] hRoot[z] hFrozen[z]
  v r reg clearance cap visitors fill[z]

/-- The ordinary endpoint intensity on the same normalized crossed
source, with zero mass on the inactive coordinate. -/
def warmTransportCrossedHeldSourceUnaryIntensity (α : ℝ) (home U : Set X) : Source → ℝ
  | ⟨.inl _, _⟩ => 0
  | ⟨.inr z, e⟩ => deletionLabelWeight (weight[z] α home U) e

local notation "L" => warmTransportCrossedHeldSourceUnaryIntensity (b := b) (T := T) (k := k) v r reg clearance cap visitors

theorem measurable_warmTransportCrossedHeldSourceUnaryIntensity (α : ℝ) {home U : Set X}
    (hHome : MeasurableSet home) : Measurable (L α home U) := by
  apply measurable_deletionSigmaFamily
  intro z
  cases z with
  | inl _ => exact measurable_const
  | inr z => exact measurable_deletionLabelWeight (fun l ↦
      (st[z]).measurable_warmTransportOrderedEndpointLabelWeight tag[z] marks[z] hRoot[z] hFrozen[z]
        v r reg clearance cap visitors fill[z] α home U hHome l)

theorem warmTransportCrossedHeldSourceUnaryIntensity_mem_Icc {α : ℝ} {home U : Set X}
    (hd : 0 < α * (volume : Measure X).real U) (y : Source) :
    L α home U y ∈ Icc (0 : ℝ) ((b.particles : ℝ) / (α * (volume : Measure X).real U)) := by
  obtain ⟨z, y⟩ := y
  cases z with
  | inl _ => exact ⟨le_rfl, div_nonneg (Nat.cast_nonneg _) hd.le⟩
  | inr z =>
    let st := st[z]
    let t := tag[z]
    let mark := marks[z]
    let norm := st.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill[z] mark hRoot[z] hFrozen[z]
    let labels := st.warmTransportOrderedHomeLabels t mark hRoot[z] hFrozen[z] home y
    change deletionLabelWeight (weight[z] α home U) y ∈ _
    rw [st.deletionLabelWeight_warmTransportOrderedEndpointLabelWeight t mark hRoot[z] hFrozen[z]
      v r reg clearance cap visitors fill[z], deletionEndpointIntensity]
    have hTerm (l : Fin (z.2.2.val.card - 1 + 1)) : (∫ x in U, norm l (y,x)) ∈ Icc (0 : ℝ) 1 := by
      let f (x : X) := st.warmTransportOrderedClosedRouteUnary t mark hRoot[z] v r reg clearance cap visitors fill[z] hFrozen[z] y l x
      have h₀ (x : X) : 0 ≤ norm l (y,x) :=
        st.warmTransportOrderedNormalizedUnary_nonneg t mark hRoot[z] hFrozen[z] v r reg clearance cap visitors fill[z] l (y,x)
      refine ⟨integral_nonneg h₀, ?_⟩
      by_cases hz : (∫ x, f x) = 0
      · simp [norm, OpenArmWholePeriodStitch.warmTransportOrderedNormalizedUnary, deletionNormalizedDensity, f, hz]
      · have hI : Integrable (fun x ↦ norm l (y,x)) := by
          change Integrable (fun x ↦ f x / (∫ z, f z))
          exact (Integrable.of_integral_ne_zero hz).div_const _
        exact (setIntegral_le_integral hI (Eventually.of_forall h₀)).trans_eq (deletionNormalizedDensity_integral hz)
    refine ⟨div_nonneg (Finset.sum_nonneg fun l _ ↦ (hTerm l).1) hd.le, div_le_div_of_nonneg_right ?_ hd.le⟩
    calc
      _ ≤ ∑ _l ∈ labels, (1 : ℝ) := Finset.sum_le_sum fun l _ ↦ (hTerm l).2
      _ = (labels.card : ℝ) := by simp
      _ ≤ b.particles := by
        have h := Fintype.card_le_of_injective (Subtype.val ∘ mark) (Subtype.val_injective.comp mark.injective)
        exact_mod_cast (Finset.card_le_univ labels).trans (h.trans_eq (Fintype.card_fin b.particles))

theorem integrable_warmTransportCrossedHeldSourceUnaryIntensity (μ : Measure Source) [IsFiniteMeasure μ]
    {α : ℝ} {home U : Set X} (hHome : MeasurableSet home)
    (hd : 0 < α * (volume : Measure X).real U) : Integrable (L α home U) μ := by
  apply (integrable_const ((b.particles : ℝ) / (α * (volume : Measure X).real U))).mono'
    (measurable_warmTransportCrossedHeldSourceUnaryIntensity v r reg clearance cap visitors α hHome).aestronglyMeasurable
  exact Eventually.of_forall fun e ↦ by
    obtain ⟨h₀, h₁⟩ := warmTransportCrossedHeldSourceUnaryIntensity_mem_Icc v r reg clearance cap visitors hd e
    rwa [Real.norm_of_nonneg h₀]

/-- The ordinary unary endpoint error on the full crossed held source.
The observed count is integrated on the original selected physical law. -/
theorem integral_warmTransportCrossedHeldSourceUnaryIntensity_deviation_le
    {home sites U : Set X} (hHome : MeasurableSet home) (hSites : MeasurableSet sites)
    (hU : MeasurableSet U) (hSub : home ⊆ sites)
    (hDiam : ∀ x ∈ home, ∀ y ∈ home, torusDistance b.side x y ≤ 50 * r)
    {q α M : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hd : 0 < α * (volume : Measure X).real U)
    (hClear : 0 ≤ clearance) (hClearR : clearance ≤ r) (hM₀ : 0 ≤ M) (target : ℝ)
    (hProb : IsProbabilityMeasure (closed[α,q])) :
    let d := α * (volume : Measure X).real U
    let ε := M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))
    ε < 1 →
    (∀ z : Active,
      let coord := Measure.pi (fun _ : Fin (z.2.2.val.card - 1 + 1) ↦ (volume : Measure X))
      let prior := (st[z]).warmTransportOrderedHeldMeasure tag[z] marks[z] hRoot[z]
      let w := (st[z]).warmTransportOrderedClosedRouteWeight tag[z] marks[z] hRoot[z]
        v r reg clearance cap visitors fill[z] q
      let μ := (deletionExteriorMeasure prior coord w).restrict
        ((st[z]).warmTransportClosedRetainedHeldEvent tag[z] marks[z] hRoot[z] r sites)
      let labels := (st[z]).warmTransportOrderedHomeLabels tag[z] marks[z] hRoot[z] hFrozen[z] home
      let norm := (st[z]).warmTransportOrderedNormalizedUnary tag[z] v r reg clearance cap visitors fill[z] marks[z] hRoot[z] hFrozen[z]
      ∀ᵐ e ∂μ, ∀ l ∈ labels e, ∀ᵐ x ∂(volume : Measure X), norm l (e,x) ≤ M) →
    (∫ e, |L α home U e - target| ∂M[α,q,sites]) ≤
      (∫ z, |(warmTransportEnvironmentObservedTerminalCount b T k r home U z).toReal / d - target| ∂closed[α,q]) +
        (1 + (cap : ℝ) * ε) / d := by
  intro d ε hSmall hEnvelope
  let cost := (1 + (cap : ℝ) * ε) / d
  have hCost : 1 / d ≤ cost := div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by dsimp only [ε]; positivity))) hd.le
  apply integral_warmTransportCrossedHeldSource_deviation_le_of_strata v r reg clearance cap visitors hHome hSites hU hSub
    α hq hq₁ hd hCost target hProb (L α home U) (measurable_warmTransportCrossedHeldSourceUnaryIntensity
      v r reg clearance cap visitors α hHome) rfl
  · intro y
    obtain ⟨h₀, h₁⟩ := warmTransportCrossedHeldSourceUnaryIntensity_mem_Icc v r reg clearance cap visitors hd y
    rwa [Real.norm_of_nonneg h₀]
  · intro i c j
    let z : Active := ⟨i,c,j⟩
    have h := (rep i).integral_warmTransportCrossedHeldUnaryIntensity_deviation_le c j v r reg clearance cap visitors
      hHome hSites hU hSub hDiam hq hq₁ hd hClear hClearR hM₀ target hSmall (hEnvelope z)
    change (∫ e, |deletionLabelWeight (weight[z] α home U) e - target| ∂ν[q,sites,i,c,j]) ≤
      (∫ x, |(count[i,c,home,U] x).toReal / d - target| ∂Q[q,sites,i,c,j]) +
        (Q[q,sites,i,c,j]).real univ * (1 + (cap : ℝ) * ε) / d at h
    rw [mul_div_assoc] at h
    exact h

end
end BoseEinstein
