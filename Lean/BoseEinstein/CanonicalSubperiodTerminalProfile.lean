import BoseEinstein.CanonicalSubperiodTerminalRectangle
import BoseEinstein.DeletionTransportPhysicalTerminalPair

/-! # The profile of the actual retained diagonal assignment sum -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

open private subperiodSplitRootArmEquiv from BoseEinstein.OpenArmSplitSubperiodArmProduct
open private splitVariableReference splitVariableArmWeight measurable_splitVariableArmWeight
  splitWeightedArmMass_eq_tested from BoseEinstein.OpenArmSplitSubperiodEndpointModel
open private weightedArmMass from BoseEinstein.OpenArmCanonicalSubperiodAcceptedArm
open private measurable_subperiodRemainder_of_fibres from BoseEinstein.OpenArmCanonicalSubperiodRemainderMeasure

noncomputable section

variable (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (fill : SubperiodSplitArm b)

local notation "X" => Torus b.side

variable {b} (tag : SubperiodRemainderTag b)

local notation "F" => SubperiodRemainderTag.frozen tag
local notation "root" => Sigma.fst tag
local notation "Z" => SubperiodSplitFrozenArray b root F

/-- The two free assignments extending the two recorded anchor lists. -/
abbrev SubperiodTerminalAssignment :=
  CanonicalAssignmentFibre tag.recorded tag.leftAssignment × CanonicalAssignmentFibre tag.recorded tag.rightAssignment

/-- Reassemble the actual split record carried by this fibre. -/
def subperiodTerminalSplitRecord (p : SubperiodRemainderFibre b tag) : Z :=
  (splitSubperiodSplitFrozenMarks b root F tag.root_not_mem_frozen).symm p

local notation "zOf" => subperiodTerminalSplitRecord tag

/-- The original anchors of the distinguished pair under a free assignment. -/
def subperiodTerminalPairAnchor (p : SubperiodRemainderFibre b tag) (a : SubperiodTerminalAssignment tag)
    (d : Fin 2) : X :=
  (subperiodHalfAt (zOf p).1.2 d).1 ((subperiodCanonicalAssignment a.1.val a.2.val d).symm root)

/-- Every other observed phase-zero mark, including the frozen marks. -/
def subperiodTerminalBathCenter (p : SubperiodRemainderFibre b tag)
    (j : {i : Fin b.particles // i ≠ root}) : X := (zOf p).1.1.2 j

/-- The home of a compact pair is the mesh cell of its first anchor. -/
def subperiodTerminalAssignmentAtSite {m : ℕ} (site : Fin 3 → Fin m) (p : SubperiodRemainderFibre b tag)
    (a : SubperiodTerminalAssignment tag) : Prop :=
  subperiodTerminalPairAnchor tag p a 0 ∈ torusMeshCell b.side site ∧
    torusDistance b.side (subperiodTerminalPairAnchor tag p a 0) (subperiodTerminalPairAnchor tag p a 1) ≤
      torusMeshWidth b.side m

variable (p : SubperiodRemainderFibre b tag) (a : SubperiodTerminalAssignment tag)

local notation "arm" => subperiodSplitObservedArmFactor b root v hr (Subtype.val (Prod.fst a)) (Subtype.val (Prod.snd a)) F
  radius regularity clearance anchorCap visitorCap baseline fill

/-- The exact tested root kernel for this arm and free assignment. -/
def subperiodTerminalPairKernel (d : Fin 2) (x : X) : ℝ≥0∞ :=
  arm x x (zOf p) (subperiodSplitRootArm tag.root_not_mem_frozen d)

local notation "K" => subperiodTerminalPairKernel v hr radius regularity clearance anchorCap visitorCap baseline fill tag p a
local notation "anchor" => subperiodTerminalPairAnchor tag p a
local notation "center" => subperiodTerminalBathCenter tag p
local notation "Allowed" => deletionRetainedFixedAllowed b.side Finset.univ center clearance

theorem subperiodTerminalPairKernel_le_free (d : Fin 2) (x : X) :
    K d x ≤ freeTorusHeatKernel b.side r (anchor d) x := by
  unfold subperiodTerminalPairKernel subperiodSplitObservedArmFactor
  have hMass := subperiodSplitTestedArmMeasure_univ_le_one b root v a.1.val a.2.val F hr x x radius regularity
    clearance anchorCap visitorCap baseline Finset.univ fill (zOf p) (subperiodSplitRootArm tag.root_not_mem_frozen d)
  refine (mul_le_mul' le_rfl hMass).trans_eq ?_
  rw [mul_one]
  have hHalf : subperiodHalfAt (x, x) d = x := by fin_cases d <;> rfl
  simp only [subperiodSplitRootArm, subperiodSplitMarkPosition_root, hHalf, subperiodSplitArmFreeHeat,
    subperiodTerminalPairAnchor]

set_option maxHeartbeats 900000 in
theorem measurable_subperiodTerminalPairKernel (d : Fin 2) : Measurable (K d) := by
  let j := subperiodSplitRootArm tag.root_not_mem_frozen d
  let z := zOf p
  let ref := splitVariableReference b root hr a.1.val a.2.val F j
  let w := splitVariableArmWeight b root v (r := r) a.1.val a.2.val Finset.univ F radius regularity clearance
    anchorCap visitorCap baseline fill j
  have hw : Measurable w := measurable_splitVariableArmWeight b root v (r := r) a.1.val a.2.val Finset.univ F
    radius regularity clearance anchorCap visitorCap baseline fill j
  have hRead : Measurable (fun x : X ↦ ((x, x), z)) := (measurable_id.prodMk measurable_id).prodMk measurable_const
  have hTest : Measurable (fun x : X ↦ weightedArmMass ref w ((x, x), z)) := by
    change Measurable (weightedArmMass ref w ∘ (fun x : X ↦ ((x, x), z)))
    exact (hw.lintegral_kernel_prod_right' (κ := ref)).comp hRead
  have hHeat : Measurable (fun x : X ↦ freeTorusHeatKernel b.side r (anchor d) x) := by
    change Measurable ((fun p : X × X ↦ freeTorusHeatKernel b.side r p.1 p.2) ∘ Prod.mk (anchor d))
    exact (measurable_freeTorusHeatKernel b.side r).comp measurable_prodMk_left
  have he (x : X) : K d x = freeTorusHeatKernel b.side r (anchor d) x * weightedArmMass ref w ((x, x), z) := by
    unfold subperiodTerminalPairKernel subperiodSplitObservedArmFactor
    rw [show weightedArmMass ref w ((x, x), z) = _ from
      splitWeightedArmMass_eq_tested b root v hr a.1.val a.2.val Finset.univ F radius regularity clearance
        anchorCap visitorCap baseline fill j x x z]
    have hHalf : subperiodHalfAt (x, x) d = x := by fin_cases d <;> rfl
    simp only [subperiodSplitRootArm, subperiodSplitMarkPosition_root, hHalf, subperiodSplitArmFreeHeat,
      subperiodTerminalPairAnchor]
    rfl
  rw [funext he]
  exact hHeat.mul hTest

theorem subperiodTerminalRootMask_eq (x : X) :
    subperiodSplitRootMask b root clearance (zOf p).1 x = (Allowed).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
  have h : subperiodSplitRootClearance b root Finset.univ clearance (zOf p).1 x ↔ x ∈ Allowed := by
    simp only [subperiodSplitRootClearance, deletionRetainedFixedAllowed, mem_compl_iff, mem_iUnion,
      Finset.mem_univ, true_implies, not_exists, deletionTorusExclusionBall, mem_ofPred_eq, not_le]
    constructor
    · intro h i
      have hi := Finset.mem_erase.mpr ⟨i.property, Finset.mem_univ i.val⟩
      rw [torusDistance_comm]
      simpa only [subperiodSplitBathPosition, dite_eq_left i.property, subperiodTerminalBathCenter] using h i.val hi
    · intro h i hi
      have hne := (Finset.mem_erase.mp hi).1
      rw [torusDistance_comm]
      simpa only [subperiodSplitBathPosition, dite_eq_left hne, subperiodTerminalBathCenter] using
        h ⟨i, hne⟩
  simp only [subperiodSplitRootMask, h, Set.indicator]

/-- The exact contribution of one term of the canonical free fibre sum. -/
def subperiodTerminalAssignmentWeight (q : ℝ) (x : X) : ℝ≥0∞ :=
  subperiodSplitPositiveBranchWeight b root v l hr a.1.val a.2.val F radius regularity clearance
    anchorCap visitorCap baseline fill tag.root_not_mem_frozen q tag.selection x x (zOf p)

local notation "W" => subperiodTerminalAssignmentWeight v l hr radius regularity clearance
  anchorCap visitorCap baseline fill tag p a

/-- All factors away from the distinguished endpoint, including the
actual recorded selection coefficient. -/
def subperiodTerminalAssignmentCoefficient (q : ℝ) : ℝ≥0∞ :=
  subperiodSplitRecordedCoefficient b root v l hr a.1.val a.2.val F tag.root_not_mem_frozen radius regularity clearance
    anchorCap visitorCap baseline fill q tag.selection (zOf p) *
      ∏ j : SubperiodSplitBathArm root F, arm 0 0 (zOf p) j.val

local notation "C" => subperiodTerminalAssignmentCoefficient v l hr radius regularity clearance
  anchorCap visitorCap baseline fill tag p a

/-- Moving the diagonal root does not move the retained fibre record.
Exactly the two root kernels and the root clearance mask vary. -/
theorem subperiodTerminalAssignmentWeight_eq_pair (q : ℝ) (x : X) :
    W q x = C q * ((Allowed).indicator (fun x ↦ ∏ d, K d x) x) := by
  let z := zOf p
  let M := subperiodSplitCutoffModel b root v hr a.1.val a.2.val F radius regularity clearance
    anchorCap visitorCap baseline fill z
  have hRoot : root ∉ tag.recorded := (Finset.mem_filter.mp tag.2.2.1.property).2
  have hSelected (j : RemainingArm F) (hj : tag.selection j = true) : j.val.1 ≠ root := fun h ↦
    hRoot (h ▸ mem_subperiodSplitRecordedMarkSet_of_selected b F tag.selection j hj)
  have hSelection : M.selectionWeight q tag.selection (subperiodSplitObservedEndpoints b root F x x z) =
      M.selectionWeight q tag.selection (subperiodSplitObservedEndpoints b root F 0 0 z) :=
    M.selectionWeight_eq_of_recorded q tag.selection fun j hj ↦ by
      change subperiodSplitObservedEndpoints b root F x x z (subperiodSplitEndpointIndex b root F j) =
        subperiodSplitObservedEndpoints b root F 0 0 z (subperiodSplitEndpointIndex b root F j)
      simp only [subperiodSplitEndpointIndex, dite_eq_right (hSelected j hj), subperiodSplitObservedEndpoints]
  have hBath (j : SubperiodSplitBathArm root F) : arm x x z j.val = arm 0 0 z j.val :=
    subperiodSplitObservedArmFactor_eq_of_ownSide b root v hr a.1.val a.2.val a.1.val a.2.val F
      tag.root_not_mem_frozen radius regularity clearance anchorCap visitorCap baseline fill z j.val x x 0 0 rfl
      (subperiodSplitMarkPosition_eq_of_ne_root b root x x 0 0 z.1 j.property j.val.val.2)
  have hProd : (∏ j : RemainingArm F, arm x x z j) =
      (∏ j : SubperiodSplitBathArm root F, arm 0 0 z j.val) * ∏ d : Fin 2, K d x := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun j : RemainingArm F ↦ j.val.1 ≠ root),
      ← (subperiodSplitRootArmEquiv tag.root_not_mem_frozen).prod_comp]
    exact congrArg (fun t ↦ t * ∏ d : Fin 2, K d x) (Finset.prod_congr rfl fun j _ ↦ hBath j)
  unfold subperiodTerminalAssignmentWeight subperiodSplitPositiveBranchWeight subperiodSplitPositiveBranchBase subperiodTerminalAssignmentCoefficient
    subperiodSplitRecordedCoefficient
  rw [hSelection, hProd, subperiodTerminalRootMask_eq]
  by_cases hx : x ∈ Allowed
  · rw [indicator_of_mem hx, indicator_of_mem hx, one_mul, mul_one]
    ac_rfl
  · simp only [indicator_of_notMem hx, zero_mul, mul_zero]

/-- On one fibre, the real summand is the constant coefficient times the
exact physical paired summand with all other marks excluded. -/
theorem subperiodTerminalAssignmentWeight_toReal_eq_pair (q : ℝ) (x : X) :
    (W q x).toReal = (C q).toReal * deletionTerminalPairedSummand b.side Allowed K x := by
  rw [subperiodTerminalAssignmentWeight_eq_pair, ENNReal.toReal_mul]
  congr 1
  unfold deletionTerminalPairedSummand
  by_cases hx : x ∈ Allowed
  · simp only [indicator_of_mem hx, Fin.prod_univ_two, ENNReal.toReal_mul]
  · simp only [indicator_of_notMem hx, ENNReal.toReal_zero]

omit tag p a in
/-- A fixed, endpoint-independent subset of actual free assignment pairs.
The caller can use the home/compactness test alone or further restrict the
observed record by the required bath and buffer conditions. -/
abbrev SubperiodTerminalRetention (b : Box) :=
  ∀ t : SubperiodRemainderTag b, SubperiodRemainderFibre b t → Finset (SubperiodTerminalAssignment t)

omit tag p a in
/-- The diagonal density restricted to the retained assignments. -/
def canonicalSubperiodTerminalRetainedDensity (keep : SubperiodTerminalRetention b) (q : ℝ)
    (ω : SubperiodRemainder b) (x : X) : ℝ :=
  ∑ a ∈ keep ω.1 ω.2,
    (subperiodTerminalAssignmentWeight v l hr radius regularity clearance anchorCap visitorCap baseline fill
      ω.1 ω.2 a q x).toReal

local notation "retained" => canonicalSubperiodTerminalRetainedDensity v l hr radius regularity clearance
  anchorCap visitorCap baseline fill

omit tag p a in
theorem canonicalSubperiodTerminalRetainedDensity_nonneg (keep : SubperiodTerminalRetention b) (q : ℝ)
    (ω : SubperiodRemainder b) (x : X) :
    0 ≤ retained keep q ω x :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

omit tag p a in
/-- Restricting assignments gives a physical subdensity of the actual
grouped diagonal on the same canonical remainder. -/
theorem ofReal_canonicalSubperiodTerminalRetainedDensity_le_grouped (keep : SubperiodTerminalRetention b)
    (q : ℝ) (ω : SubperiodRemainder b) (x : X) :
    ENNReal.ofReal (retained keep q ω x) ≤
      canonicalSubperiodGroupedDensity b l hr v radius regularity clearance anchorCap visitorCap baseline fill q x x ω := by
  unfold canonicalSubperiodTerminalRetainedDensity
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
  let w (a : SubperiodTerminalAssignment ω.1) :=
    subperiodTerminalAssignmentWeight v l hr radius regularity clearance anchorCap visitorCap baseline fill ω.1 ω.2 a q x
  change (∑ a ∈ keep ω.1 ω.2, ENNReal.ofReal (w a).toReal) ≤ _
  calc
    _ ≤ ∑ a ∈ keep ω.1 ω.2, w a := Finset.sum_le_sum fun a _ ↦ ENNReal.ofReal_toReal_le
    _ ≤ ∑ a, w a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ bot_le)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      rfl

omit tag p a in
/-- The actual retained sum has a uniform endpoint profile when all kept
pairs are at the site and obey the stated local chart and exclusion bounds.
All constants are the one-pair constants, independent of the number of
assignments in the fibre. -/
theorem canonicalSubperiodTerminalRetainedDensity_le_mean
    (keep : SubperiodTerminalRetention b) (q : ℝ) (ω : SubperiodRemainder b)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n)
    {w : ℝ} (hw₀ : 0 ≤ w) (hw : w < 1 / 2) (hs : 0 ≤ clearance) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {d : ℕ} (fraction : Fin 2 → ℝ) (hFraction : ∀ i, 0 < fraction i) :
    let R := torusMeshWidth b.side m
    let U := torusTerminalCube b.side site w sub
    let μ := terminalEndpointMeasure volume U
    let δ := (d : ℝ) * (4 * Real.pi * clearance ^ 3) / (volume : Measure X).real U
    let D := deletionTerminalPairFactor t₀ (fun _ ↦ deletionTerminalWindingRemainder b.side r) fraction δ
    let allowed := deletionRetainedFixedAllowed b.side Finset.univ (subperiodTerminalBathCenter ω.1 ω.2) clearance
    clearance ≤ R → t₀ * R ^ 2 ≤ r → 4 * R ≤ b.side.val / 4 →
    2 * torusTerminalCubeWidth b.side m n w ≤ t₀ ^ 2 * R → δ < 1 →
    (∀ a ∈ keep ω.1 ω.2, subperiodTerminalAssignmentAtSite ω.1 site ω.2 a) →
    (∀ a ∈ keep ω.1 ω.2, (Finset.univ.filter fun j ↦ torusDistance b.side
      (subperiodTerminalPairAnchor ω.1 ω.2 a 0) (subperiodTerminalBathCenter ω.1 ω.2 j) ≤ 7 * R).card ≤ d) →
    (∀ a ∈ keep ω.1 ω.2, ∀ i x, x ∈ U → x ∈ allowed →
      ENNReal.ofReal (fraction i) * deletionArmDirectGaussian r
        (torusLocalPosition b.side (subperiodTerminalPairAnchor ω.1 ω.2 a i) x) ≤
      subperiodTerminalPairKernel v hr radius regularity clearance anchorCap visitorCap baseline fill ω.1 ω.2 a i x) →
    Integrable (retained keep q ω) μ ∧
      (∀ x ∈ U, retained keep q ω x ≤ D * ∫ y, retained keep q ω y ∂μ) ∧
      Real.sqrt ((∫ x, retained keep q ω x ∂μ) / D) ≤ ∫ x, Real.sqrt (retained keep q ω x) ∂μ := by
  intro R U μ δ D allowed hsr hTime hSide hWidth hδ hKeep hCount hLower
  let A := keep ω.1 ω.2
  let k (a : SubperiodTerminalAssignment ω.1) :=
    subperiodTerminalPairKernel v hr radius regularity clearance anchorCap visitorCap baseline fill ω.1 ω.2 a
  let c (a : SubperiodTerminalAssignment ω.1) :=
    (subperiodTerminalAssignmentCoefficient v l hr radius regularity clearance anchorCap visitorCap baseline fill ω.1 ω.2 a q).toReal
  let f (a : SubperiodTerminalAssignment ω.1) := deletionTerminalPairedSummand b.side allowed (k a)
  have hPair (a : SubperiodTerminalAssignment ω.1) (ha : a ∈ A) :
      Integrable (f a) μ ∧ ∀ x ∈ U, f a x ≤ D * ∫ y, f a y ∂μ := by
    let a₀ := subperiodTerminalPairAnchor ω.1 ω.2 a
    have hNear := terminalCube_retainedAnchors_distance_le b.side hm hn site sub hw₀ hw.le a₀
      (hKeep a ha).1 (hKeep a ha).2
    have h := deletionTerminalPairedSummand_le_mean b.side hm hn site sub hw₀ hw (fun _ ↦ r) a₀ (k a)
      (measurable_subperiodTerminalPairKernel v hr radius regularity clearance anchorCap visitorCap baseline fill ω.1 ω.2 a)
      Finset.univ (subperiodTerminalBathCenter ω.1 ω.2) hs ht₀ fraction hFraction
      hsr (fun _ ↦ hTime) hSide hWidth hδ (hCount a ha) hNear
      (fun i x _ ↦ subperiodTerminalPairKernel_le_free v hr radius regularity clearance anchorCap visitorCap baseline fill
        ω.1 ω.2 a i x) (hLower a ha)
    exact ⟨h.1, h.2.1⟩
  have hEq : retained keep q ω = fun x ↦ ∑ a ∈ A, c a * f a x := by
    funext x
    unfold canonicalSubperiodTerminalRetainedDensity
    exact Finset.sum_congr rfl fun a _ ↦
      subperiodTerminalAssignmentWeight_toReal_eq_pair v l hr radius regularity clearance anchorCap visitorCap baseline
        fill ω.1 ω.2 a q x
  have hProfile := terminalEndpointSum_le_mean (μ := μ) (U := U) A c f
    (fun _ _ ↦ ENNReal.toReal_nonneg) (fun a ha ↦ (hPair a ha).1) (fun a ha ↦ (hPair a ha).2)
  rw [← hEq] at hProfile
  have hU : MeasurableSet U := measurableSet_torusTerminalCube b.side site w sub
  have hU₀ : (volume : Measure X) U ≠ 0 := by
    change volume (torusTerminalCube b.side site w sub) ≠ 0
    rw [volume_torusTerminalCube b.side hm hn site sub hw₀ hw.le]
    exact (ENNReal.ofReal_pos.mpr (pow_pos (torusTerminalCubeWidth_pos b.side hm hn hw) 3)).ne'
  have : IsProbabilityMeasure μ := isProbabilityMeasure_terminalEndpointMeasure volume hU₀
  have hAE : ∀ᵐ x ∂μ, x ∈ U := by
    change μ Uᶜ = 0
    simp [μ, terminalEndpointMeasure, Measure.restrict_apply hU.compl]
  have hD : 0 < D := by
    apply div_pos (div_pos (mul_pos (Finset.prod_pos (fun i _ ↦ ?_)) (Real.exp_pos _))
      (Finset.prod_pos (fun i _ ↦ hFraction i))) (sub_pos.mpr hδ)
    exact pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (deletionTerminalWindingRemainder_nonneg b.side hr)) _
  have hPoint (x : X) (hx : x ∈ U) : retained keep q ω x ≤ D * ∫ y, retained keep q ω y ∂μ := by
    rw [congrFun hEq x]
    exact hProfile.2 x hx
  exact ⟨hProfile.1, hPoint, sqrt_mean_div_le_mean_sqrt hProfile.1
    (Filter.Eventually.of_forall (canonicalSubperiodTerminalRetainedDensity_nonneg v l hr radius regularity clearance
      anchorCap visitorCap baseline fill keep q ω)) hD (hAE.mono hPoint)⟩

end
end BoseEinstein
