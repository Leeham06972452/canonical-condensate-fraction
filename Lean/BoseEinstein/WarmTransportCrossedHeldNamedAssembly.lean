import BoseEinstein.WarmTransportCrossedReservedNamedDeletion

/-! The full crossed terminal law on its measured physical retained strata. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000

variable {b : Box} {T : Temperature} {k : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

local notation "X" => Torus b.side
local notation "D" => WholePeriodCanonicalRawBranch.recorded p
local notation "In" => CanonicalAvailableAnchors D p.1
local notation "Out" => CanonicalAvailableAnchors D p.2.1
local notation "s" => WholePeriodCanonicalRawBranch.stitch p
local notation "t" => WholePeriodCanonicalRawBranch.tag p
local notation "F" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k s t
local notation "Y" => (s).RootRemovedFreezeRecord F (t).root
local notation "reserved" => WholePeriodCanonicalRawBranch.warmTransportCrossedReservedAnchor p

/-- Physical moving supports with at least one label and the original
reserved physical label held out. -/
abbrev WarmTransportCrossedHeldIndex := {J : Finset In // J.Nonempty ∧ reserved ∉ J}

local notation "Index" => WholePeriodCanonicalRawBranch.WarmTransportCrossedHeldIndex p

private def warmTransportCrossedHeldOrderEquiv (j : Index) : Fin (j.val.card - 1 + 1) ≃ j.val := by
  have hCard : Fintype.card (↑j.val : Type) = j.val.card - 1 + 1 := by
    rw [Fintype.card_coe]
    have := Finset.card_pos.mpr j.property.1
    omega
  exact (Fintype.equivFinOfCardEq hCard).symm

/-- Choose one order of the free physical labels of each retained stratum. -/
def warmTransportCrossedHeldOrder (j : Index) : Fin (j.val.card - 1 + 1) ↪ In :=
  (p.warmTransportCrossedHeldOrderEquiv j).toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩

local notation "order[" j "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedHeldOrder p j

theorem warmTransportCrossedHeldOrder_support (j : Index) : deletionOrderedRouteSupport order[j] = j.val := by
  let e := p.warmTransportCrossedHeldOrderEquiv j
  ext i
  constructor
  · intro hi
    obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hi
    exact (e l).property
  · intro hi
    exact Finset.mem_map.mpr ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩

theorem warmTransportCrossedHeldOrder_noReserve (j : Index) : reserved ∉ Set.range order[j] := by
  rintro ⟨l, hl⟩
  have hm : reserved ∈ deletionOrderedRouteSupport order[j] := Finset.mem_map.mpr ⟨l, Finset.mem_univ _, hl⟩
  exact j.property.2 ((p.warmTransportCrossedHeldOrder_support j) ▸ hm)

variable (cross : CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1 ≃
  CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.2.1)

local notation "base" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative p cross
local notation "a" => (base).1
local notation "c" => (base).2
local notation "st" => WholePeriodCanonicalRawBranch.crossedStitch p a c
local notation "t'" => WholePeriodCanonicalRawBranch.crossedTag p a c
local notation "active" => WholePeriodCanonicalRawBranch.warmTransportCrossedFreeMark p a c
local notation "tag" => WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag p a c reserved
local notation "C" => (st).PhysicalFreezeBranchRecord F
local notation "κName" => WholePeriodCanonicalRawBranch.warmTransportCrossedEndpointNameKernel p cross
local notation "Hit[" r "," home "," U "," i "]" =>
  WholePeriodCanonicalRawBranch.warmTransportCrossedPhysicalTerminalEvent p a c i r home U
local notation "retain" => (st).warmTransportRetainedMovingSet tag
local notation "mark[" j "]" => (order[j]).trans active
local notation "hRoot[" j "]" => p.warmTransportCrossedAuxiliaryTag_notMem a c order[j] reserved
  (p.warmTransportCrossedHeldOrder_noReserve j)
local notation "E[" j "]" => (st).warmTransportOrderedClosedRoute tag mark[j] hRoot[j]
local notation "H[" j "]" => (st).WarmTransportOrderedHeld tag mark[j] hRoot[j]
local notation "Pos[" j "]" => (Fin ((j).val.card - 1 + 1) → X)
local notation "S[" r "," sites "," J "]" => (st).warmTransportClosedRetainedStratum tag r sites ((J).map active)

private theorem warmTransportCrossedHeld_support (j : Index) : deletionOrderedRouteSupport mark[j] = j.val.map active := by
  change (Finset.univ : Finset (Fin (j.val.card - 1 + 1))).map ((order[j]).trans active) = j.val.map active
  rw [← Finset.map_map]
  exact congrArg (Finset.map active) (p.warmTransportCrossedHeldOrder_support j)

/-- The physical retained support read from the selected crossed closed record. -/
def warmTransportCrossedRetainedAnchors (r : ℝ) (sites : Set X) (z : C) : Finset In :=
  Finset.univ.filter fun i ↦ active i ∈ retain r sites z.1.1

local notation "ret[" r "," sites "," z "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedRetainedAnchors p cross r sites z

private theorem warmTransportCrossedRetainedAnchors_map (r : ℝ) (sites : Set X) (z : C) :
    (ret[r,sites,z]).map active = retain r sites z.1.1 := by
  ext i
  constructor
  · rintro hi
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hi
    exact (Finset.mem_filter.mp hl).2
  · intro hi
    obtain ⟨hF, _, hSel, _⟩ := (Finset.mem_filter.mp hi).2
    have hf : p.1 i.val ∉ D := by
      change (s).first i.val ∉ (s).recordedNames t
      rw [(s).mem_recordedNames_iff t, Equiv.symm_apply_apply]
      simp only [OpenArmWholePeriodStitch.recordedLegs, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
        true_and, not_or]
      refine ⟨⟨not_not_intro i.property, ?_⟩, ?_⟩
      · intro h
        obtain ⟨l, hl, he⟩ := Finset.mem_image.mp h
        exact hF ((Subtype.ext he : l = i) ▸ hl)
      · intro h
        obtain ⟨l, hl, he⟩ := Finset.mem_image.mp h
        have he' : l = ⟨(i, l.val.2), hF⟩ := Subtype.ext (Prod.ext (Subtype.ext he) rfl)
        have hTrue := (Finset.mem_filter.mp hl).2
        rw [he'] at hTrue
        exact Bool.noConfusion ((hSel l.val.2).symm.trans hTrue)
    let l : In := ⟨i.val, hf⟩
    have he : active l = i := Subtype.ext rfl
    exact Finset.mem_map.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm ▸ hi⟩, he⟩

private theorem warmTransportCrossedRetainedAnchors_eq_stratum (r : ℝ) (sites : Set X) (J : Finset In) :
    {z : C | ret[r,sites,z] = J} = S[r,sites,J] := by
  ext z
  rw [OpenArmWholePeriodStitch.warmTransportClosedRetainedStratum]
  change ret[r,sites,z] = J ↔ retain r sites z.1.1 = J.map active
  rw [← p.warmTransportCrossedRetainedAnchors_map cross r sites z]
  exact (Finset.map_injective active).eq_iff.symm

private theorem warmTransportCrossedRetainedAnchors_no_reserve (r : ℝ) (sites : Set X) (z : C) :
    reserved ∉ ret[r,sites,z] := fun hz ↦
  (st).warmTransportRetainedMovingSet_root_notMem tag r sites z.1.1 (Finset.mem_filter.mp hz).2

private theorem warmTransportCrossedTerminal_mem_retainedAnchors (r : ℝ) {home sites U : Set X}
    (hSubset : home ⊆ sites) (i : In) (hi : i ≠ reserved) (z : C) (hz : z ∈ Hit[r,home,U,i]) :
    i ∈ ret[r,sites,z] := by
  let f := p.warmTransportCrossedFreeMark_unfrozen a c i
  let u (d : Fin 2) : RemainingArm F := ⟨(active i, d), f⟩
  have hs (d : Fin 2) : (tag).selection (u d) = false := by
    cases h : (tag).selection (u d)
    · rfl
    · exact (p.warmTransportCrossedFreeMark_not_selected a c i (u d) h rfl).elim
  have hr : active i ≠ (tag).root := fun h ↦ hi ((active).injective h)
  have hMem : active i ∈ retain r sites z.1.1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hr, hs, hSubset hz.2.1, hz.2.2⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMem⟩

private theorem warmTransportCrossedTerminal_restrict_eq_sum_strata (P : Measure C) (r : ℝ)
    {home sites U : Set X} (hHome : MeasurableSet home) (hSites : MeasurableSet sites)
    (hU : MeasurableSet U) (hSubset : home ⊆ sites) (i : In) (hi : i ≠ reserved) :
    P.restrict Hit[r,home,U,i] = ∑ j : Index, (P.restrict S[r,sites,j.val]).restrict Hit[r,home,U,i] := by
  let Q := Hit[r,home,U,i]
  let cell (j : Index) : Set C := S[r,sites,j.val]
  have hMeas (j : Index) : MeasurableSet (cell j) :=
    (st).measurableSet_warmTransportClosedRetainedStratum tag r hSites _
  have hQ : MeasurableSet Q := p.measurableSet_warmTransportCrossedPhysicalTerminalEvent a c i r home U hHome hU
  have hCover : Q ⊆ ⋃ j, cell j := by
    intro z hz
    have hm := p.warmTransportCrossedTerminal_mem_retainedAnchors cross r hSubset i hi z hz
    let j : Index := ⟨ret[r,sites,z], ⟨⟨i, hm⟩, p.warmTransportCrossedRetainedAnchors_no_reserve cross r sites z⟩⟩
    refine mem_iUnion.mpr ⟨j, ?_⟩
    exact p.warmTransportCrossedRetainedAnchors_map cross r sites z |>.symm
  have hDisj : Pairwise (fun j j' ↦ Disjoint (cell j) (cell j')) := by
    intro j j' hn
    refine Set.disjoint_left.mpr fun z hz hz' ↦ hn (Subtype.ext ?_)
    change z ∈ S[r,sites,j.val] at hz
    change z ∈ S[r,sites,j'.val] at hz'
    rw [← p.warmTransportCrossedRetainedAnchors_eq_stratum cross r sites j.val] at hz
    rw [← p.warmTransportCrossedRetainedAnchors_eq_stratum cross r sites j'.val] at hz'
    exact hz.symm.trans hz'
  change P.restrict Q = ∑ j : Index, (P.restrict (cell j)).restrict Q
  calc
    _ = (P.restrict Q).restrict (⋃ j, cell j) := by
      erw [Measure.restrict_restrict (MeasurableSet.iUnion hMeas), inter_eq_right.mpr hCover]
    _ = ∑ j : Index, (P.restrict Q).restrict (cell j) := by
      erw [← Measure.sum_fintype, Measure.restrict_iUnion hDisj hMeas]
    _ = _ := Finset.sum_congr rfl fun j _ ↦ by
      erw [Measure.restrict_restrict (hMeas j), Measure.restrict_restrict hQ, inter_comm]

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "P[" q "]" => wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors p a c q
local notation "fill" => (s).canonicalFreezeFill (t).root

set_option maxHeartbeats 1500000 in
/-- The actual selected crossed source has finite raw mass. -/
theorem isFiniteMeasure_warmTransportCrossedHeldSource {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    IsFiniteMeasure (P[q]) := by
  rw [wholePeriodCanonicalTerminalSelectedRecord_eq_closed]
  let ν := (st).warmTransportClosedSelectionReference (t').frozen
  let W := (st).warmTransportClosedSelectionWeight (t').frozen v r reg clearance cap visitors fill q (t').selection
  let _ : IsFiniteMeasure ν := by unfold ν; infer_instance
  obtain ⟨M, hM, hBound⟩ := (st).exists_warm_openRootPositiveBranchWeight_bound t' v r reg clearance cap visitors fill hq hq₁
  refine ⟨?_⟩
  change (ν.withDensity W) univ < ∞
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ _z, M ∂ν := by
      apply lintegral_mono
      intro z
      change (st).warmTransportClosedSelectionWeight (t').frozen v r reg clearance cap visitors fill q (t').selection z ≤ M
      rw [← (st).openRootPositiveBranchWeight_splitRootFreezeRecord_eq_closed v r reg clearance cap visitors fill t' z q]
      exact hBound _ _ _
    _ < ∞ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hM) (measure_lt_top _ _)

/-- The raw, measured held marginal of the selected crossed physical
record on one retained stratum. -/
def warmTransportCrossedHeldFibreMeasure (q : ℝ) (sites : Set X) (j : Index) : Measure H[j] :=
  (((P[q]).restrict S[r,sites,j.val]).map E[j]).fst

local notation "ν[" q "," sites "," j "]" =>
  WholePeriodCanonicalRawBranch.warmTransportCrossedHeldFibreMeasure p cross v r reg clearance cap visitors q sites j

theorem isFiniteMeasure_warmTransportCrossedHeldFibreMeasure {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (sites : Set X) (j : Index) : IsFiniteMeasure (ν[q,sites,j]) := by
  let P : Measure ((st).PhysicalFreezeBranchRecord (tag).frozen) := P[q]
  let _ : IsFiniteMeasure P := p.isFiniteMeasure_warmTransportCrossedHeldSource cross v r reg clearance cap visitors hq hq₁
  change IsFiniteMeasure (((P.restrict S[r,sites,j.val]).map E[j]).map Prod.fst)
  infer_instance

set_option maxHeartbeats 4100000 in
/-- The normalized selected Gibbs section also disintegrates the raw
crossed measure against its actual held marginal, including zero masses. -/
theorem exists_markov_warmTransportCrossedHeldFibreMeasure {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {sites : Set X} (hSites : MeasurableSet sites) (j : Index) :
    let coordVolume := Measure.pi (fun _ : Fin (j.val.card - 1 + 1) ↦ (volume : Measure X))
    let weight := (st).warmTransportOrderedClosedRouteWeight tag mark[j] hRoot[j] v r reg clearance cap visitors fill q
    ∃ κ : Kernel H[j] Pos[j], IsMarkovKernel κ ∧
      κ =ᵐ[ν[q,sites,j]] deletionExteriorConditional coordVolume weight ∧
      ((P[q]).restrict S[r,sites,j.val]).map E[j] = ν[q,sites,j] ⊗ₘ κ := by
  intro coordVolume weight
  let P : Measure ((st).PhysicalFreezeBranchRecord (tag).frozen) := P[q]
  let m := P univ
  let Q := m⁻¹ • P
  let G := (st).warmTransportOrderedHeldMeasure tag mark[j] hRoot[j]
  let ν₀ := deletionExteriorMeasure G coordVolume weight
  let μ := ν₀.restrict ((st).warmTransportClosedRetainedHeldEvent tag mark[j] hRoot[j] r sites)
  let _ : IsFiniteMeasure P := p.isFiniteMeasure_warmTransportCrossedHeldSource cross v r reg clearance cap visitors hq hq₁
  let _ : SigmaFinite G := IsFiniteMeasure.toSigmaFinite _
  let _ : SigmaFinite ν₀ := by unfold ν₀; infer_instance
  let _ : SigmaFinite μ := by unfold μ; infer_instance
  have hRaw : P = (st).warmTransportPhysicalClosedRecordLaw (tag).frozen v r reg clearance cap visitors fill q (tag).selection :=
    wholePeriodCanonicalTerminalSelectedRecord_eq_closed v r reg clearance cap visitors p a c q
  obtain ⟨κ, hκ, hVersion, hMap⟩ := (st).exists_markov_warmTransportRetainedClosedStratum tag mark[j] hRoot[j]
    v r reg clearance cap visitors fill (p.warmTransportCrossedRouteSupport a c order[j]).1 sites hSites hq hq₁
  let _ : IsMarkovKernel κ := hκ
  have hSplit : (Q.restrict S[r,sites,j.val]).map E[j] = μ ⊗ₘ κ := by
    unfold Q m
    rw [hRaw]
    have hStrata : S[r,sites,j.val] = {z : (st).PhysicalFreezeBranchRecord (tag).frozen |
        retain r sites z.1.1 = deletionOrderedRouteSupport mark[j]} := by
      rw [p.warmTransportCrossedHeld_support cross j]
      rfl
    rw [hStrata]
    exact hMap
  have hMass : m • Q = P := by
    by_cases h0 : m = 0
    · have hZero : P = 0 := Measure.measure_univ_eq_zero.mp h0
      rw [h0, zero_smul, hZero]
    · rw [show Q = m⁻¹ • P from rfl, smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top P univ), one_smul]
  have hScaled := congrArg (fun Q₀ : Measure (H[j] × Pos[j]) ↦ m • Q₀) hSplit
  change m • (Q.restrict S[r,sites,j.val]).map E[j] = m • (μ ⊗ₘ κ) at hScaled
  rw [← Measure.map_smul _ (E[j]).measurable.aemeasurable, ← Measure.restrict_smul, hMass,
    ← Measure.compProd_smul_left] at hScaled
  have hFibre : ν[q,sites,j] = m • μ := by
    have hMap := congrArg Measure.fst (congrArg (fun M : Measure (H[j] × Pos[j]) ↦ m • M) hSplit)
    change ((m • (Q.restrict S[r,sites,j.val]).map E[j]).map Prod.fst) =
      ((m • (μ ⊗ₘ κ)).map Prod.fst) at hMap
    rw [← Measure.map_smul _ (E[j]).measurable.aemeasurable, ← Measure.restrict_smul, hMass,
      Measure.map_smul _ measurable_fst.aemeasurable] at hMap
    exact hMap.trans (congrArg (m • ·) (Measure.fst_compProd μ κ))
  refine ⟨κ, hκ, ?_, hFibre.symm ▸ hScaled⟩
  rw [hFibre]
  exact Measure.ae_smul_measure hVersion _

/-- Markov version of the Gibbs section chosen once for each physical
retained stratum, independently of the terminal endpoint. -/
def warmTransportCrossedHeldGibbsKernel {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {sites : Set X} (hSites : MeasurableSet sites) (j : Index) : Kernel H[j] Pos[j] :=
  (p.exists_markov_warmTransportCrossedHeldFibreMeasure cross v r reg clearance cap visitors hq hq₁ hSites j).choose

local notation "κ[" hq "," hq₁ "," hSites "," j "]" =>
  WholePeriodCanonicalRawBranch.warmTransportCrossedHeldGibbsKernel p cross v r reg clearance cap visitors hq hq₁ hSites j

instance isMarkovKernel_warmTransportCrossedHeldGibbsKernel {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {sites : Set X} (hSites : MeasurableSet sites) (j : Index) : IsMarkovKernel (κ[hq,hq₁,hSites,j]) :=
  (p.exists_markov_warmTransportCrossedHeldFibreMeasure cross v r reg clearance cap visitors hq hq₁ hSites j).choose_spec.1

local notation "count" => WholePeriodCanonicalRawBranch.warmTransportCrossedTerminalNameCount p
local notation "hFrozen[" j "]" => (p.warmTransportCrossedRouteSupport a c order[j]).1
local notation "label[" home "," j "]" => (st).warmTransportOrderedHomeLabels tag mark[j] hRoot[j] hFrozen[j] home

/-- Exact named deletion on one held Gibbs stratum, in units of an
unscaled terminal count. -/
def warmTransportCrossedHeldNamedStratum {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {home sites U : Set X} (hHome : MeasurableSet home) (hSites : MeasurableSet sites) (hU : MeasurableSet U)
    (j : Index) : Measure Y :=
  let κ := κ[hq,hq₁,hSites,j]
  count reserved •
    (p.warmTransportCrossedHeldEndpointSampler cross order[j] reserved (p.warmTransportCrossedHeldOrder_noReserve j)
      κ home U hHome hU 1 ∘ₘ
      (ν[q,sites,j]).withDensity (fun e ↦ ENNReal.ofReal (∑ l ∈ label[home,j] e, (κ e).real {u | u l ∈ U})))

set_option maxHeartbeats 4300000 in
private theorem warmTransportCrossedHeldNamedStratum_eq_sum {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {home sites U : Set X} (hHome : MeasurableSet home) (hSites : MeasurableSet sites) (hU : MeasurableSet U)
    (hSubset : home ⊆ sites) (j : Index) :
    p.warmTransportCrossedHeldNamedStratum cross v r reg clearance cap visitors hq hq₁ hHome hSites hU j =
      ∑ i ∈ (Finset.univ : Finset In).erase reserved,
        count i • (κName i ∘ₘ ((P[q]).restrict S[r,sites,j.val]).restrict Hit[r,home,U,i]) := by
  let ν := ν[q,sites,j]
  let κ := κ[hq,hq₁,hSites,j]
  let _ : IsFiniteMeasure ν := p.isFiniteMeasure_warmTransportCrossedHeldFibreMeasure cross v r reg clearance cap visitors hq hq₁ sites j
  have hMap := (p.exists_markov_warmTransportCrossedHeldFibreMeasure cross v r reg clearance cap visitors hq hq₁ hSites j).choose_spec.2.2
  change ((P[q]).restrict S[r,sites,j.val]).map E[j] = ν ⊗ₘ κ at hMap
  have hStrat : S[r,sites,j.val] = {z : C | retain r sites z.1.1 = deletionOrderedRouteSupport mark[j]} := by
    rw [p.warmTransportCrossedHeld_support cross j]
    rfl
  have hBind := p.warmTransportCrossedHeldEndpointSampler_bind cross order[j] reserved
    (p.warmTransportCrossedHeldOrder_noReserve j) (P[q]) ν κ r home sites U hHome hSites hU (hStrat ▸ hMap)
    (d := 1) zero_lt_one
  simp only [div_one, inv_one, ENNReal.ofReal_one, one_smul, ← hStrat] at hBind
  unfold warmTransportCrossedHeldNamedStratum
  change count reserved •
    (p.warmTransportCrossedHeldEndpointSampler cross order[j] reserved (p.warmTransportCrossedHeldOrder_noReserve j)
      κ home U hHome hU 1 ∘ₘ
      ν.withDensity (fun e ↦ ENNReal.ofReal (∑ l ∈ label[home,j] e, (κ e).real {u | u l ∈ U}))) = _
  rw [hBind, Finset.smul_sum]
  let f (i : In) := count i • (κName i ∘ₘ ((P[q]).restrict S[r,sites,j.val]).restrict Hit[r,home,U,i])
  have hSub : j.val ⊆ (Finset.univ : Finset In).erase reserved :=
    fun i hi ↦ Finset.mem_erase.mpr ⟨by rintro rfl; exact j.property.2 hi, Finset.mem_univ _⟩
  have hZero (i : In) (hi : i ∈ (Finset.univ : Finset In).erase reserved) (hni : i ∉ j.val) : f i = 0 := by
    have hEmpty : Hit[r,home,U,i] ∩ S[r,sites,j.val] = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hz, hJ⟩
      have hm := p.warmTransportCrossedTerminal_mem_retainedAnchors cross r hSubset i (Finset.ne_of_mem_erase hi) z hz
      rw [← p.warmTransportCrossedRetainedAnchors_eq_stratum cross r sites j.val] at hJ
      exact hni (hJ ▸ hm)
    have hHit := p.measurableSet_warmTransportCrossedPhysicalTerminalEvent a c i r home U hHome hU
    unfold f
    erw [Measure.restrict_restrict hHit, hEmpty, Measure.restrict_empty, Measure.bind_zero_left, smul_zero]
  change _ = ∑ i ∈ (Finset.univ : Finset In).erase reserved, f i
  have hSum : (∑ i ∈ j.val, f i) = ∑ l, f (order[j] l) := by
    calc
      _ = ∑ i ∈ deletionOrderedRouteSupport order[j], f i :=
        congrArg (fun J : Finset In ↦ ∑ i ∈ J, f i) (p.warmTransportCrossedHeldOrder_support j).symm
      _ = _ := Finset.sum_map _ _ _
  rw [← Finset.sum_subset hSub hZero, hSum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  change count reserved • _ = count (order[j] l) • _
  rw [p.warmTransportCrossedTerminalNameCount_eq reserved (order[j] l)]
  rfl

set_option maxHeartbeats 4000000 in
/-- Every moving terminal contribution is in precisely one nonempty
measured crossed stratum, and its conditional sampler recovers its
original physical hit and original-name multiplicity. -/
theorem warmTransportCrossedMovingNamedMeasure_eq_sum_heldNamed {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {home sites U : Set X} (hHome : MeasurableSet home) (hSites : MeasurableSet sites) (hU : MeasurableSet U)
    (hSubset : home ⊆ sites) :
    p.warmTransportCrossedMovingNamedMeasure v r reg clearance cap visitors q home U cross =
      ∑ j : Index, p.warmTransportCrossedHeldNamedStratum cross v r reg clearance cap visitors hq hq₁ hHome hSites hU j := by
  simp_rw [p.warmTransportCrossedHeldNamedStratum_eq_sum cross v r reg clearance cap visitors hq hq₁ hHome hSites hU hSubset]
  rw [Finset.sum_comm]
  unfold warmTransportCrossedMovingNamedMeasure
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.smul_sum]
  have h := p.warmTransportCrossedTerminal_restrict_eq_sum_strata cross (P[q]) r hHome hSites hU
    hSubset i (Finset.ne_of_mem_erase hi)
  erw [h, ← Measure.sum_fintype, Measure.bind_sum _ _ (Kernel.aemeasurable _), Measure.sum_fintype]
  rfl

end
end BoseEinstein.WholePeriodCanonicalRawBranch

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {T : Temperature} {k : ℕ} (v : Interaction)
  (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "Tag" => WholePeriodCanonicalRecordTag b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k

/-- Sum the physical retained Gibbs samplers with the original tagged
weights and terminal normalization. -/
def warmTransportGlobalCrossedHeldNamedDeletion (α ρ : ℝ) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {home sites U : Set X} (hHome : MeasurableSet home) (hSites : MeasurableSet sites) (hU : MeasurableSet U) :
    Measure (WholePeriodCanonicalRemainder b T k) :=
  ((ENNReal.ofReal ρ)⁻¹ * ((volume : Measure X) U)⁻¹ * wholePeriodCanonicalNormalization b v T) •
    ∑ i : Tag, wholePeriodCanonicalMarkWeight b α (rep i).2.2.1 •
      (∑ cross, ∑ j : (rep i).WarmTransportCrossedHeldIndex,
        (rep i).warmTransportCrossedHeldNamedStratum cross v r reg clearance cap visitors hq hq₁ hHome hSites hU j).map
        (Sigma.mk i)

/-- At either endpoint, the original full terminal law is exactly the
weighted Gibbs sampler over all crossed physical held strata plus the
one-reserved-mark law under the original probability. -/
theorem warmTransportTerminalDeletionLaw_eq_crossedHeldNamed_add_reserved (α ρ : ℝ) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {home sites U : Set X} (hHome : MeasurableSet home) (hSites : MeasurableSet sites) (hU : MeasurableSet U)
    (hSubset : home ⊆ sites) :
    warmTransportTerminalDeletionLaw b T k v r reg clearance cap visitors α q home U ρ =
      warmTransportGlobalCrossedHeldNamedDeletion (T := T) (k := k) v r reg clearance cap visitors α ρ hq hq₁ hHome hSites hU +
        warmTransportGlobalReservedNamedDeletion v r reg clearance cap visitors α q ρ home U := by
  rw [warmTransportTerminalDeletionLaw_eq_crossedMoving_add_reserved v r reg clearance cap visitors α q ρ hHome hU]
  unfold warmTransportGlobalCrossedMovingNamedDeletion warmTransportGlobalCrossedHeldNamedDeletion
  simp_rw [WholePeriodCanonicalRawBranch.warmTransportCrossedMovingNamedMeasure_eq_sum_heldNamed _ _
    v r reg clearance cap visitors hq hq₁ hHome hSites hU hSubset]

end
end BoseEinstein
