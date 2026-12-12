import BoseEinstein.WarmTransportCrossedLabelledReadout
import BoseEinstein.WarmTransportRoundedHeldMargin
import BoseEinstein.WarmTransportIntensityKernel

/-! Pointwise normalized margins for the actual crossed named endpoint laws. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open Filter GoodSiteRouting MarkedSegment MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 160000

variable {b : Box} {T : Temperature} {k n base level : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

local notation "D" => @WholePeriodCanonicalRawBranch.recorded b T k p
local notation "orig" => WholePeriodCanonicalRawBranch.stitch p
local notation "origTag" => WholePeriodCanonicalRawBranch.tag p
local notation "F" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k orig origTag
local notation "root" => @OpenArmWholePeriodStitch.FreeRootTag.root b k orig origTag
local notation "Y" => (orig).RootRemovedFreezeRecord F root

variable (cross : CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1 ≃
    CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.2.1)
  (all : Fin (n + 1) ↪ CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1)
  (j : CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1) (hj : j ∉ Set.range all)

local notation "rep" => @WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative b T k p cross
local notation "st" => @WholePeriodCanonicalRawBranch.crossedStitch b T k p (rep).1 (rep).2
local notation "active" => @WholePeriodCanonicalRawBranch.warmTransportCrossedFreeMark b T k p (rep).1 (rep).2
local notation "tag" => @WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag b T k p (rep).1 (rep).2 j
local notation "markAll" => all.trans (active)
local notation "hAll" => WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag_notMem p (rep).1 (rep).2 all j hj
local notation "Held" => (st).WarmTransportOrderedHeld tag markAll hAll
local notation "X" => Torus b.side
local notation "I" => Fin (n + 1)

variable (hFrozen : Disjoint (deletionOrderedRouteSupport (all.trans
      (p.warmTransportCrossedFreeMark (p.warmTransportCrossedOrbitRepresentative cross).1
        (p.warmTransportCrossedOrbitRepresentative cross).2)))
    (p.warmTransportCrossedAuxiliaryTag (p.warmTransportCrossedOrbitRepresentative cross).1
      (p.warmTransportCrossedOrbitRepresentative cross).2 j).frozen)
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : (WholePeriodCanonicalRawBranch.crossedStitch p
    (p.warmTransportCrossedOrbitRepresentative cross).1 (p.warmTransportCrossedOrbitRepresentative cross).2).FreezeArm)
  {x y : ℕ → Child base}

local notation "Pos" => I → X
local notation "ρ" => Measure.pi (fun _ : I ↦ (volume : Measure X))
local notation "raw" => (st).warmTransportOrderedClosedRouteUnary tag markAll hAll v r reg clearance cap visitors fill hFrozen
local notation "norm" => (st).warmTransportOrderedNormalizedUnary tag v r reg clearance cap visitors fill markAll hAll hFrozen
local notation "bad" => fun x y ↦ torusDistance b.side x y ≤ clearance
local notation "anchor" => (st).warmTransportOrderedIncomingAnchor tag markAll hAll hFrozen
local notation "domain" => (st).warmTransportCommonEdgeAllowed tag markAll hAll hFrozen v r reg clearance cap visitors fill
local notation "leaf[" quota "]" => @OpenArmWholePeriodStitch.warmTransportHeldPhysicalLeaf b k n st tag markAll hAll r quota base (level + 1)
local notation "good[" quota "," a "]" => recursivelyGood (level + 1)
  (routePatternLeaf (routeLeafPattern (leaf[quota] a) (level + 1)))
local notation "child[" quota "," a "]" => fun l (_ : l < level + 1) ↦ routeObstacle_safe_child
  (recursivelyGood_near (depth := level + 1) (routePatternLeaf (routeLeafPattern (leaf[quota] a) (level + 1)))) l

/-- A finite endpoint kernel with nonnegative intensity has the same
signed readout as the conditional law weighted by its real intensity. -/
theorem warmTransportNamedIntensity_toSignedMeasure {Z : Type*} [MeasurableSpace Z]
    (ν μ : Measure Z) [IsFiniteMeasure ν] [IsFiniteMeasure μ] {w : ℝ}
    (hw : 0 ≤ w) (h : ν = ENNReal.ofReal w • μ) : ν.toSignedMeasure = w • μ.toSignedMeasure := by
  let _ : IsFiniteMeasure (ENNReal.ofReal w • μ) := h ▸ ‹IsFiniteMeasure ν›
  rw [Measure.toSignedMeasure_congr h,
    show (ENNReal.ofReal w • μ).toSignedMeasure = (w.toNNReal • μ).toSignedMeasure from rfl,
    Measure.toSignedMeasure_smul, NNReal.smul_def, Real.coe_toNNReal _ hw]

set_option maxHeartbeats 4600000 in
/-- The exact named endpoint and the actual accepted labelled readout have
the rounded physical margin, divided by the positive marking volume.
The endpoint orientation is the same in the two kernels. -/
theorem warmTransportCrossedLabelledEndpoint_signedMargin_le
    (κ : Kernel Held Pos) (fallback : Kernel Held Y)
    [IsMarkovKernel κ] [IsMarkovKernel fallback]
    (hb : 4 ≤ base) (hb30 : 30 < base) (quota : ℕ)
    (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    (a : Held) (second : Bool)
    (hWidth : r = torusMeshWidth b.side (base ^ (level + 1))) (hs₀ : 0 ≤ clearance) (hs : clearance ≤ r)
    {upper lower : ℝ} (hLower : 0 < lower)
    (hPart : 0 < ∫ u, deletionCompleteGibbsWeight bad (raw a) u ∂ρ)
    (hUnary : ∀ i z, norm i (a, z) ≤ upper / r ^ 3)
    {nominal η β βMin t₀ unmarked δ γ : ℝ} (hNominal : 0 < nominal) (hr : nominal ≤ r)
    (hη : 0 < η) (hβMin : 0 < βMin) (hβ : βMin ≤ β) (ht₀ : 0 < t₀) (hTime : β ≤ t₀ * r ^ 2)
    (hUnmarked : 0 < unmarked) (hδ : 0 < δ) (hγ : 0 < γ)
    (region : Child (base ^ (level + 1)) → Set X) (sites : Set X)
    (hSites : ∀ j : Child (base ^ (level + 1)), torusMeshCell b.side j ⊆ sites)
    (ha : a ∈ (st).warmTransportClosedRetainedHeldEvent tag markAll hAll r sites)
    (hAccept : Accepted (level + 1) (good[quota,a]) (routeObstacle (good[quota,a])) x y) :
    let start := ancestor x (level + 1)
    let finish := ancestor y (level + 1)
    let first := if second then finish else start
    let cell := torusMeshCell b.side (m := base ^ (level + 1))
    let α := η / (halfPieces ⌊t₀ * r ^ 2 / β⌋₊ : ℝ)
    let hα : 0 ≤ α := div_nonneg hη.le (Nat.cast_nonneg _)
    let home := fun i ↦ torusRouteHome b.side (pow_pos (by omega : 0 < base) (level + 1)) (anchor a i)
    let eligible := (st).warmTransportOrderedHomeLabels tag markAll hAll hFrozen (cell first) a
    let π := (ρ).withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ
      (deletionCompleteGibbsWeight bad (raw a)) u))
    let low := lower / r ^ 3
    let M := max upper 2 / r ^ 3
    let G := max 1 (2 / lower)
    let B := 4 * Real.pi * clearance ^ 3
    let c := η * βMin / (3 * t₀)
    let q := max (2 / ((unmarked / 160) * c)) (2 / (δ * (γ * c))) / nominal
    let interaction := 56 * M * B + q * (2 * G - 1)
    let rate := Real.sqrt (Real.exp
      ((54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1) *
        (interaction * (379 * (base : ℝ) * 61 ^ 3))) - 1)
    let d := α * (volume : Measure X).real (region first)
    (hU : MeasurableSet (region first)) →
    κ a = π →
    quota = warmRoundedMarkQuota unmarked α r →
    1 < quota →
    (∀ j, j = start ∨ j = finish → γ * r ^ 3 ≤ (volume : Measure X).real (region j)) →
    (∀ j, j = start ∨ j = finish → δ / 2 ≤ deletionLabelWeight
      ((st).warmTransportOrderedEndpointLabelWeight tag markAll hAll hFrozen v r reg clearance cap visitors fill
        α (cell j) (region j)) a) →
    (∀ i j, (periodicGrid (base ^ (level + 1))).Adj (home i) (home j) →
      r ^ 3 / 2 ≤ (volume : Measure X).real (domain (home i) i j low a)) →
    M * (((cap + 1 : ℕ) : ℝ) * B) ≤ 1 / 8 →
    interaction * (379 * (base : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (base : ℝ)))⁻¹ →
    let R := (st).warmTransportHeldLabelledRoute (depth := level + 1) tag markAll hAll hFrozen
      v r reg clearance cap visitors quota fill hb x y α region hα
    let L := p.warmTransportCrossedLabelledReadout cross all j hj hFrozen v r reg clearance
      cap visitors fill κ fallback low second
    let A := {z : Held × (WarmRouteOutput base (level + 1) x y × (Child (base ^ (level + 1)) → I)) |
      z.2.1 ≠ WarmRouteOutput.rejected}
    let hA : MeasurableSet A := (measurable_fst.comp measurable_snd)
      (measurableSet_singleton (WarmRouteOutput.rejected : WarmRouteOutput base (level + 1) x y)).compl
    let C := warmTransportAcceptedReadout R A L
    let _ : IsMarkovKernel C := isMarkovKernel_warmTransportAcceptedReadout R A hA L
    let sampler := p.warmTransportCrossedHeldEndpointSampler cross all j hj κ
      (cell first) (region first) (measurableSet_torusMeshCell b.side first) hU d
    let d₀ : 0 ≤ d := mul_nonneg hα measureReal_nonneg
    let _ : IsMarkovKernel sampler := p.isMarkovKernel_warmTransportCrossedHeldEndpointSampler cross all j hj
      κ (cell first) (region first) (measurableSet_torusMeshCell b.side first) hU d₀
    let hit := (∑ i ∈ eligible, (κ a).real {u | u i ∈ region first}) / d
    let unary := deletionLabelWeight
      ((st).warmTransportOrderedEndpointLabelWeight tag markAll hAll hFrozen v r reg clearance cap visitors fill
        α (cell first) (region first)) a
    (hit • (sampler a).toSignedMeasure - unary • (C a).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal (((eligible.card : ℝ) * (M * (((2 * cap : ℕ) : ℝ) * B))) / d + rate * unary) := by
  intro start finish first cell α hα home eligible π low M G B c q interaction rate d
    hU hκ hRound hQuota hVolume hTerminal hEdges hBudget hInteraction
    R L A hA C hC sampler d₀ hSampler hit unary
  let w (i : I) := ∫ z in region first, norm i (a, z)
  have hr₀ := hNominal.trans_le hr
  have hFirst : first = start ∨ first = finish := by cases second <;> simp [first]
  have hα₀ : 0 < α := by dsimp [α]; unfold halfPieces; positivity
  have hd : 0 < d := mul_pos hα₀ ((show 0 < γ * r ^ 3 by positivity).trans_le (hVolume first hFirst))
  have hEnd (t : Child (base ^ (level + 1))) (ht : t = start ∨ t = finish) :
      0 < deletionLabelWeight ((st).warmTransportOrderedEndpointLabelWeight tag markAll hAll hFrozen
        v r reg clearance cap visitors fill α (cell t) (region t)) a := (half_pos hδ).trans_le (hTerminal t ht)
  have hTargetUpper : 2 / r ^ 3 ≤ M := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  have hM₀ : 0 ≤ M := (show 0 ≤ 2 / r ^ 3 by positivity).trans hTargetUpper
  have hM (i : I) : ∀ᵐ z ∂(volume : Measure X), norm i (a, z) ≤ M :=
    Eventually.of_forall fun z ↦ (hUnary i z).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hCap : M * ((cap : ℝ) * B) ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ cap) hB) hM₀).trans hBudget
  have hMB : M * B ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hB (by exact_mod_cast Nat.succ_pos cap)) hM₀).trans hBudget
  have hCap' : M * (((2 * cap : ℕ) : ℝ) * B) ≤ 1 / 4 := by push_cast; linarith only [hCap]
  have hSmall : 0 < 1 - M * (((2 * cap : ℕ) : ℝ) * B) := by linarith only [hCap']
  have hLoss : M * B / (1 - M * (((2 * cap : ℕ) : ℝ) * B)) ≤ 1 / 2 := by
    apply (div_le_iff₀ hSmall).mpr
    linarith only [hMB, hCap']
  have hLower' : 0 < low := by dsimp [low]; positivity
  let P := GoodRoutePath (good[quota,a]) x y (level + 1)
  let site := (st).warmTransportOrderedSitePMF (base := base) (depth := level + 1) tag markAll hAll hFrozen
    v r reg clearance cap visitors fill α cell region (measurableSet_torusMeshCell b.side) start finish hα a
  let fibre (i : I) (q : P) (l : Child (base ^ (level + 1)) → I) :=
    (st).warmTransportCommonAcceptedLikelihood tag markAll hAll hFrozen v r reg clearance cap visitors fill a q l home second i low
  let mass := acceptedRouteMass hb hAccept (child[quota,a]) (level + 1)
  let draw (i : I) := deletionConditionedSitePMF site first i
  let nested (i : I) := averagedDeletionLikelihood Finset.univ mass
    (fun q ↦ deletionSampledLabelLikelihood (fun u ↦ (draw i u).toMeasure) (fibre i q))
  let flat (i : I) := averagedDeletionLikelihood Finset.univ
    (fun d : P × (Child (base ^ (level + 1)) → I) ↦ mass d.1 *
      deletionLabelAssignmentMass (fun u ↦ (draw i u).toMeasure) d.2)
    (fun d ↦ fibre i d.1 d.2)
  have hFlat (i : I) : flat i = nested i := by
    funext u
    simp only [flat, nested, averagedDeletionLikelihood, Fintype.sum_prod_type, deletionSampledLabelLikelihood,
      Finset.mul_sum, ← mul_assoc]
    rfl
  let Q (i : I) := π.withDensity (fun u ↦ ENNReal.ofReal (nested i u))
  have hQ (i : I) : IsFiniteMeasure (Q i) :=
    letI : IsProbabilityMeasure (Q i) :=
      (st).isProbabilityMeasure_warmTransportCommonAcceptedLikelihoodMixture tag markAll hAll hFrozen v r reg
        clearance cap visitors fill hb (le_refl (level + 1)) hAccept (child[quota,a]) a home second i (draw i)
        hLower' hWidth hTargetUpper hs₀ hs hM hPart hEdges hSmall hLoss (by norm_num)
    inferInstance
  let _ (i : I) : IsFiniteMeasure (Q i) := hQ i
  let K := p.warmTransportCrossedHeldErasedReadout cross all j hj a
  have hCeq : (C a).toSignedMeasure =
      ∑ i, (site first).toMeasure.real {i} • (K i ∘ₘ (Q i).map (deletionRetainedRemainder i)).toSignedMeasure := by
    have hSupport (z : P) (l : Child (base ^ (level + 1)) → I)
        (hp : 0 < mass z * deletionLabelAssignmentMass (fun u ↦ (site u).toMeasure) l) :
        ∀ u ∈ z.val.val.support.toFinset, home (l u) = u :=
      (st).warmTransportHeldLabelledRoute_emit_home tag markAll hAll hFrozen v r reg clearance cap visitors quota
        fill hb x y α region hα a hAccept hQuota sites hSites ha z l hEnd hp
    have hQflat (i : I) : IsFiniteMeasure (π.withDensity (fun u ↦ ENNReal.ofReal (flat i u))) := by
      rw [hFlat]
      exact hQ i
    have he := p.warmTransportCrossedLabelledAcceptedReadout_signed_eq_fixedHinge cross all j hj hFrozen
      v r reg clearance cap visitors fill κ fallback low hb quota α hα region a second hLower' hWidth
      hTargetUpper hs₀ hs hAccept hM hPart hEdges hSmall hLoss (by norm_num) hκ hSupport hQflat
    change (C a).toSignedMeasure = ∑ i, (site first).toMeasure.real {i} •
      (K i ∘ₘ (π.withDensity fun u ↦ ENNReal.ofReal (flat i u)).map (deletionRetainedRemainder i)).toSignedMeasure at he
    simp_rw [hFlat] at he
    exact he
  let Q' (i : I) := π.withDensity (fun u ↦ ENNReal.ofReal
    ((if 0 < (site first).toMeasure.real {i} then nested i else fun _ ↦ 1) u))
  have hSupply (z : P) (l : Child (base ^ (level + 1))) (hl : l ∈ z.val.val.support.toFinset)
      (_ : l ≠ start) (_ : l ≠ finish) :
      (unmarked / 160) * α * r ^ 3 / 2 ≤
        (((st).warmTransportOrderedHomeLabels tag markAll hAll hFrozen (cell l) a).card : ℝ) :=
    (st).warmTransportHeldPhysicalPattern_homeLabelSupply tag markAll hAll r quota hFrozen unmarked α hRound
      hQuota hSites a ha z l (List.mem_toFinset.mp hl)
  obtain ⟨hπ, hQ', hTV⟩ := (st).warmTransportRoundedHeldMargin_totalVariation_le tag markAll hAll hFrozen
    v r reg clearance cap visitors fill hb (Nat.lt_succ_self level) hb30 hAccept (child[quota,a]) hContract
    a second K hWidth hs₀ hs hLower hPart hUnary hNominal hr hη hβMin hβ ht₀ hTime
    (by positivity : 0 < unmarked / 160) hδ hγ region hU hVolume hTerminal hSupply hEdges hBudget hInteraction
  let _ : IsProbabilityMeasure π := hπ
  let _ (i : I) : IsFiniteMeasure (Q' i) := hQ' i
  let S (i : I) := (K i ∘ₘ (Q i).map (deletionRetainedRemainder i)).toSignedMeasure
  let S' (i : I) := (K i ∘ₘ (Q' i).map (deletionRetainedRemainder i)).toSignedMeasure
  have hMsum : (∑ i ∈ eligible, w i • S' i) = ∑ i ∈ eligible, w i • S i := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : 0 < (site first).toMeasure.real {i}
    · have hEq : Q' i = Q i := by simp [Q', Q, h]
      simp only [S, S', hEq]
    · have hzero := le_antisymm (le_of_not_gt h) measureReal_nonneg
      have hAtom := (st).warmTransportOrderedSitePMF_terminal_mul_mass tag markAll hAll hFrozen
        v r reg clearance cap visitors fill a α hα cell region (measurableSet_torusMeshCell b.side)
        start finish first hFirst hd (hEnd first hFirst) i
      change (∑ l ∈ eligible, w l) * (site first).toMeasure.real {i} = (if i ∈ eligible then w i else 0) at hAtom
      rw [hzero, mul_zero, ite_eq_left hi] at hAtom
      simp [← hAtom]
  have hWeighted := (st).warmTransportHeldLabelledReadout_terminalIntensity_smul tag markAll hAll hFrozen
    v r reg clearance cap visitors fill x y α region hα a first hFirst hd (hEnd first hFirst) S
  change unary • (∑ i, (site first).toMeasure.real {i} • S i) = d⁻¹ • ∑ i ∈ eligible, w i • S i at hWeighted
  let clear := ((eligible.card : ℝ) * (M * (((2 * cap : ℕ) : ℝ) * B)))
  let total := ∑ i ∈ eligible, w i
  have hRaw :
      ((∑ i ∈ eligible, (K i ∘ₘ ((κ a).restrict {u | u i ∈ region first}).map
        (deletionRetainedRemainder i)).toSignedMeasure) -
        ∑ i ∈ eligible, w i • S i).totalVariation univ ≤
        ENNReal.ofReal clear + ENNReal.ofReal total * ENNReal.ofReal rate := by
    have hHit (i : I) : (K i ∘ₘ ((κ a).restrict {u | u i ∈ region first}).map
        (deletionRetainedRemainder i)).toSignedMeasure =
        (K i ∘ₘ (π.restrict {u | u i ∈ region first}).map (deletionRetainedRemainder i)).toSignedMeasure :=
      Measure.toSignedMeasure_congr (by rw [hκ])
    have hHitSum := Finset.sum_congr (rfl : eligible = eligible) (fun i _ ↦ hHit i)
    rw [← hMsum, hHitSum]
    exact hTV
  have hSigned := p.warmTransportCrossedHeldEndpointSampler_signedMargin_le cross all j hj a κ
    (cell first) (region first) (measurableSet_torusMeshCell b.side first) hU hd
    (∑ i ∈ eligible, w i • S i) _ hRaw
  change (hit • (sampler a).toSignedMeasure -
    d⁻¹ • (∑ i ∈ eligible, w i • S i)).totalVariation univ ≤
    ENNReal.ofReal d⁻¹ * (ENNReal.ofReal clear + ENNReal.ofReal total * ENNReal.ofReal rate) at hSigned
  have hAcceptedWeighted : unary • (C a).toSignedMeasure = d⁻¹ • ∑ i ∈ eligible, w i • S i :=
    (congrArg (unary • ·) hCeq).trans hWeighted
  have hUnaryEq : unary = total / d := by
    unfold unary
    rw [(st).deletionLabelWeight_warmTransportOrderedEndpointLabelWeight tag markAll hAll hFrozen
      v r reg clearance cap visitors fill, deletionEndpointIntensity]
  have hTotal : 0 ≤ total := by
    exact Finset.sum_nonneg fun i _ ↦ integral_nonneg fun z ↦
      (st).warmTransportOrderedNormalizedUnary_nonneg tag markAll hAll hFrozen
        v r reg clearance cap visitors fill i (a, z)
  have hClear : 0 ≤ clear := mul_nonneg (Nat.cast_nonneg eligible.card)
    (mul_nonneg hM₀ (mul_nonneg (Nat.cast_nonneg (2 * cap)) hB))
  have hRate : 0 ≤ rate := Real.sqrt_nonneg _
  have hCost : ENNReal.ofReal d⁻¹ * (ENNReal.ofReal clear + ENNReal.ofReal total * ENNReal.ofReal rate) =
      ENNReal.ofReal (clear / d + rate * unary) := by
    rw [← ENNReal.ofReal_mul hTotal, ← ENNReal.ofReal_add hClear (mul_nonneg hTotal hRate),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le)]
    have hScale : d⁻¹ * total = unary := (div_eq_inv_mul total d).symm.trans hUnaryEq.symm
    exact congrArg ENNReal.ofReal (calc
      d⁻¹ * (clear + total * rate) = (d⁻¹ * clear) + (d⁻¹ * total) * rate := by rw [mul_add, mul_assoc]
      _ = clear / d + rate * unary := by rw [hScale, div_eq_inv_mul, mul_comm unary rate])
  have hEq := congrArg (fun N : SignedMeasure Y ↦
    (hit • (sampler a).toSignedMeasure - N).totalVariation univ) hAcceptedWeighted
  exact hEq.le.trans (hSigned.trans_eq hCost)

end
end BoseEinstein.WholePeriodCanonicalRawBranch
