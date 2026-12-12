import BoseEinstein.CanonicalSubperiodTerminalBranchShortage

/-! # The joint shortage bound summed over the normalized selected law -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal Classical

open private selectedTag measurable_selectedTag sum_restrict_terminal_eq from BoseEinstein.CanonicalSubperiodPathSelectionLaw
open private recordedFibreEquiv recordedFibreEquiv_val from BoseEinstein.CanonicalSubperiodTerminalGlobalPairMeasure

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Selected" => (Σ j : CanonicalSubperiodSelectedStratum b, CanonicalSubperiodSelectedFibre b j)
local notation "J" => CanonicalSubperiodFrozenStratum b
local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "branch" j => Measure.restrict
  (canonicalSubperiodLiftedBranchMeasure b v l hr (Prod.fst (Prod.fst j)) (Prod.snd (Prod.fst j)))
  (Set.ofPred (fun p ↦ OpenArmDynamicFreezeGeometry.terminalSet (OpenArmSubperiodFreezeData.dynamicGeometry D baseline)
    Finset.univ (OpenArmSubperiodFreezeData.markPosition D) p = Subtype.val (Prod.snd j)))
local notation "model" j => canonicalSubperiodCutoffEndpointModel b v hr (Prod.fst (Prod.fst j)) (Prod.snd (Prod.fst j))
  (Subtype.val (Prod.snd j)) radius regularity clearance anchorCap visitorCap baseline fill
local notation "base" j => canonicalSubperiodPhysicalEndpointBase b v l hr (Prod.fst (Prod.fst j))
  (Prod.snd (Prod.fst j)) Finset.univ (Subtype.val (Prod.snd j)) radius regularity clearance anchorCap visitorCap baseline fill
local notation "prior" j => Measure.prod (canonicalSubperiodFrozenMarkPrior b l hr (Prod.fst (Prod.fst j))
  (Prod.snd (Prod.fst j)) (Subtype.val (Prod.snd j))) volume
local notation "N" => canonicalSubperiodLiftedNormalization b v T
local notation "ν[" q "]" => canonicalSubperiodSelectedLaw b v T l hr radius regularity clearance
  anchorCap visitorCap baseline fill q

/-- The number of endpoint-short candidates before recording, on the
actual selected exterior with its original names. -/
def canonicalSubperiodSelectedEndpointShortCount {m : ℕ} (site : Child m) (p : Selected) : ℝ :=
  (canonicalSubperiodEndpointShortCandidates b p.1.1.1 p.1.1.2 p.1.2.1.val site p.2).card

/-- The actual postselection compact home count in the original names. -/
def canonicalSubperiodSelectedRetainedSiteCount {m : ℕ} (site : Child m) (p : Selected) : ℝ :=
  let F := p.1.2.1.val
  let z := p.2.1
  let a := canonicalSubperiodRouteArmAnchor b p.1.1.1 p.1.1.2 F z
  let cutoffModel := canonicalSubperiodCutoffEndpointModel b v hr p.1.1.1 p.1.1.2 F radius regularity clearance
    anchorCap visitorCap baseline fill z
  (deletionRetainedSiteLabels b.side site (cutoffModel.freePairs p.1.2.2) (Equiv.refl {i : Fin b.particles // i ∉ F})
    (a · 0) (a · 1) (torusMeshWidth b.side m)).card

local notation "before" => canonicalSubperiodSelectedEndpointShortCount b
local notation "after" => canonicalSubperiodSelectedRetainedSiteCount b v hr radius regularity clearance
  anchorCap visitorCap baseline fill

theorem measurable_canonicalSubperiodSelectedEndpointShortCount {m : ℕ} (site : Child m) :
    Measurable (before site) :=
  measurable_deletionSigmaFamily fun j ↦
    measurable_canonicalSubperiodEndpointShortCandidateCount b j.1.1 j.1.2 j.2.1.val site

set_option maxHeartbeats 700000 in
theorem measurable_canonicalSubperiodSelectedRetainedSiteCount {m : ℕ} (site : Child m) :
    Measurable (after site) := by
  apply measurable_deletionSigmaFamily
  intro j
  let F := j.2.1.val
  let cut := canonicalSubperiodCutoffEndpointModel b v hr j.1.1 j.1.2 F radius regularity clearance
    anchorCap visitorCap baseline fill
  let anchor (p : CanonicalSubperiodSelectedFibre b j) (i : {i : Fin b.particles // i ∉ F}) (d : Fin 2) :=
    canonicalSubperiodRouteArmAnchor b j.1.1 j.1.2 F p.1 i d
  have hFree (p : CanonicalSubperiodSelectedFibre b j) (i : {i : Fin b.particles // i ∉ F}) :
      i ∈ (cut p.1).freePairs j.2.2 ↔ i.val ∉ subperiodSplitRecordedMarkSet b F j.2.2 :=
    mem_canonicalSubperiodCutoffFreePairs_iff b v hr j.1.1 j.1.2 F radius regularity clearance
      anchorCap visitorCap baseline fill p.1 j.2.2 i
  change Measurable (fun p : CanonicalSubperiodSelectedFibre b j ↦
    ((deletionRetainedSiteLabels b.side site ((cut p.1).freePairs j.2.2)
      (Equiv.refl _) (anchor p · 0) (anchor p · 1) (torusMeshWidth b.side m)).card : ℝ))
  exact measurable_deletionRetainedSiteCount (Ω := CanonicalSubperiodSelectedFibre b j)
    (I := {i : Fin b.particles // i ∉ F}) (O := {i : Fin b.particles // i ∉ F}) b.side (fun p ↦ (cut p.1).freePairs j.2.2)
    (fun _ ↦ Equiv.refl _) (fun p i ↦ anchor p i 0) (fun p i ↦ anchor p i 1) site _
    (fun i ↦ by simp_rw [hFree]; exact MeasurableSet.const _)
    (fun i ↦ (measurable_canonicalSubperiodRouteArmAnchor b j.1.1 j.1.2 F i 0).comp measurable_fst)
    (fun i ↦ (measurable_canonicalSubperiodRouteArmAnchor b j.1.1 j.1.2 F i 1).comp measurable_fst)

set_option maxHeartbeats 2400000 in
/-- Uniform exponential selection cost on the whole normalized physical
selected law, summed over the actual frozen strata. -/
theorem measure_canonicalSubperiodSelectedEndpointShortage_le
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2) (hZ : 0 < interactionPartitionFunction b v T)
    (hRadius : 0 ≤ radius) (hRange : confinementRange v ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : ∀ (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles)),
      ∀ᵐ p ∂(canonicalSubperiodFrozenMarkPrior b l hr τ σ F).prod volume,
        CanonicalSubperiodClosedDeficitAt b v l hr τ σ F radius regularity clearance
          anchorCap visitorCap baseline fill ε p)
    {m : ℕ} (hm : 0 < m) (S : Finset (Child m)) (quota : ℝ) :
    ν[q] {p | ∀ site ∈ S, quota ≤ before site p ∧ after site p < quota} ≤
      ENNReal.ofReal ((3 * (⌈quota⌉₊ : ℕ) * 2 * q) ^ S.card) := by
  let E : Set Selected := {p | ∀ site ∈ S, quota ≤ before site p ∧ after site p < quota}
  let A (j : J) := OpenArmEndpointModel.augmentedExteriorMeasure (model j) (prior j) q (base j)
  let loss := ENNReal.ofReal ((3 * (⌈quota⌉₊ : ℕ) * 2 * q) ^ S.card)
  have hE : MeasurableSet E := by
    simp only [E, Set.ofPred_forall]
    exact MeasurableSet.iInter fun site ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_le measurable_const (measurable_canonicalSubperiodSelectedEndpointShortCount b site)).inter
      (measurableSet_lt (measurable_canonicalSubperiodSelectedRetainedSiteCount b v hr radius regularity
        clearance anchorCap visitorCap baseline fill site) measurable_const)
  have hSelected : ν[q] = ∑ j : J, N • (A j).map (selectedTag b j) := by
    unfold canonicalSubperiodSelectedLaw deletionSigmaEnvironment
    simp only [Fintype.sum_prod_type, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro F _
    unfold A OpenArmEndpointModel.augmentedExteriorMeasure
    rw [Measure.map_finset_sum' (measurable_selectedTag b ((τ, σ), F)).aemeasurable, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro s _
    have hTag : Measurable (fun p : SubperiodFrozenMarkExterior b F.val × UnfrozenMarkPositions b F.val ↦
        (p.1, s, p.2)) := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
    rw [Measure.map_map (measurable_selectedTag b ((τ, σ), F)) hTag]
    rfl
  have hSum : (∑ j : J, N • branch j) = canonicalSubperiodLiftedMeasure b v T l hr := by
    rw [← Finset.smul_sum, canonicalSubperiodLiftedMeasure]
    congr 1
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.sum_congr rfl
    intro σ _
    exact sum_restrict_terminal_eq b v l hr radius regularity clearance anchorCap visitorCap baseline fill τ σ
  have hMass : ∑ j : J, N * (branch j) univ = 1 := by
    have hProb := isProbabilityMeasure_canonicalSubperiodLiftedMeasure b v T hl hr ht hZ
    have h := congrArg (fun (μ : Measure (CanonicalSubperiodArmArray b)) ↦ μ univ) hSum
    simpa only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, hProb.measure_univ] using h
  have hBound (j : J) : (A j).map (selectedTag b j) E ≤ loss * (branch j) univ := by
    rw [Measure.map_apply (measurable_selectedTag b j) hE]
    exact canonicalSubperiod_augmentedEndpointShortage_le b j.1.1 j.1.2 j.2.val v l hr radius regularity clearance
      anchorCap visitorCap baseline fill hl hRadius hRange hε hq hq₁ hScale hqSmall (hMean j.1.1 j.1.2 j.2.val) hm S quota
  change ν[q] E ≤ loss
  rw [hSelected, Measure.finsetSum_apply]
  calc
    _ ≤ ∑ j : J, loss * (N * (branch j) univ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm loss N, mul_assoc]
      exact mul_le_mul' le_rfl (hBound j)
    _ = _ := by rw [← Finset.mul_sum, hMass, mul_one]

end
end BoseEinstein



