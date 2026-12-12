import BoseEinstein.WarmTransportCanonicalQuotaLoss
import BoseEinstein.GoodSiteUniformScales
import BoseEinstein.CanonicalDeletionEndpointAffinity

/-! Rejection and encounter budgets on the selected canonical warm law. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable (b : Box) (T : Temperature) (k : ℕ)

local notation "Ω" => WarmTransportClosedEnvironment b T k
local notation "X" => Torus b.side

/-- A fine witness position encodes a compact-pair shortage on the
actual torus mesh. -/
def warmTransportFineHomeShortage {m : ℕ} (count : Child m → Ω → ℝ≥0∞)
    (quota : ℕ) (z : Ω) (w : GoodSiteWitness.Position) : Prop :=
  ∃ hw : ∀ i, w i < m, count (fun i ↦ ⟨w i, hw i⟩) z < (quota : ℝ≥0∞)

theorem measurableSet_warmTransportFineHomeShortage {m : ℕ} (count : Child m → Ω → ℝ≥0∞)
    (hCount : ∀ c, Measurable (count c)) (quota : ℕ) (w : GoodSiteWitness.Position) :
    MeasurableSet {z | warmTransportFineHomeShortage b T k count quota z w} := by
  by_cases hw : ∀ i, w i < m
  · have hEvent : {z | warmTransportFineHomeShortage b T k count quota z w} =
        {z | count (fun i ↦ ⟨w i, hw i⟩) z < (quota : ℝ≥0∞)} := by
      ext z
      exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hw, hz⟩⟩
    rw [hEvent]
    exact measurableSet_lt (hCount _) measurable_const
  · simp [warmTransportFineHomeShortage, hw]

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "μ" => warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors
local notation "supported" => WholePeriodCanonicalSupportedMean b T k v r reg clearance cap visitors
local notation "before" => fun site ↦ warmTransportEnvironmentCandidateHomeCount b T k r (torusMeshCell b.side site)
local notation "after" => fun site ↦ warmTransportEnvironmentObservedTerminalCount b T k r (torusMeshCell b.side site) univ
local notation "short[" m "]" => @warmTransportFineHomeShortage b T k m

set_option maxHeartbeats 2000000 in
/-- Preselection shortage and auxiliary selection are the two events
that can exhaust the actual compact home supply. -/
theorem measure_warmTransportRetainedBad_le_of_candidateTail {n L m : ℕ} (hm : 0 < m) (hMesh : m = n * L)
    {R ζ : ℝ} (hZ : 0 < interactionPartitionFunction b v T) (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {α ε q : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ x : X, supported ε x x) (quota : ℕ) (p : ℝ≥0∞) (hp : p ≤ 1)
    (hqLoss : ENNReal.ofReal (6 * (quota : ℝ) * q) ≤ p)
    (hCandidate : ∀ S : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L R ζ S →
      μ α q {z | ∀ w ∈ S, short[m] (before) quota z w} ≤ p ^ S.card)
    (S : Finset GoodSiteWitness.Position) (hS : BalancedPeriodicSites n L R ζ S) :
    μ α q {z | ∀ w ∈ S, short[m] (after) quota z w} ≤
      goodSiteJointFailureBase 2 p ^ S.card := by
  subst m
  let ν := μ α q
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_warmTransportClosedEnvironmentMeasure
    b T k v r reg clearance cap visitors hZ hRange hr hα hα₁ hε hq hq₁ hScale hSmall hMean
  let fail (_ : Unit) := short[n * L] (before) quota
  let bad := short[n * L] (after) quota
  have hTest : ∀ S : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L R ζ S → ∀ j : Unit,
      ν {z | ∀ w ∈ S, fail j z w} ≤ p ^ S.card := fun S hS _ ↦ hCandidate S hS
  have hLoss (U : Finset GoodSiteWitness.Position) (hU : BalancedPeriodicSites n L R ζ U) :
      ν {z | ∀ w ∈ U, (∀ j, ¬ fail j z w) ∧ bad z w} ≤ p ^ U.card := by
    let _ : Nonempty U := hU.1.to_subtype
    let cell (w : U) : Child (n * L) := fun i ↦ ⟨w.val i, hU.2.1 w.val w.property i⟩
    have hInj : Function.Injective cell := by
      intro w w' h
      exact Subtype.ext (funext fun i ↦ congrArg (fun f : Child (n * L) ↦ (f i).val) h)
    have hLoss := measure_warmTransportClosedEnvironment_quotaLoss_le b T k v r reg clearance cap visitors
      hZ hRange hr hα hα₁ hε hq hq₁ hScale hSmall hMean (fun w ↦ torusMeshCell b.side (cell w))
      (fun _ ↦ measurableSet_torusMeshCell _ _)
      (fun _ _ hne ↦ pairwise_disjoint_torusMeshCell b.side hm (hInj.ne hne)) quota
    rw [Fintype.card_coe] at hLoss
    refine (measure_mono ?_).trans (hLoss.trans (pow_le_pow_left' hqLoss _))
    intro z hz w
    have hw := hz w.val w.property
    exact ⟨le_of_not_gt (fun h ↦ hw.1 () ⟨hU.2.1 w.val w.property, h⟩), hw.2.choose_spec⟩
  simpa only [Function.id_def, Fintype.card_unit, Nat.reduceAdd] using
    measure_all_bad_le_of_test_family_and_selection ν ν (MeasurePreserving.id ν) S hS fail
      (fun _ w ↦ measurableSet_warmTransportFineHomeShortage b T k (before)
        (fun _ ↦ measurable_warmTransportEnvironmentCandidateHomeCount b T k r (measurableSet_torusMeshCell _ _))
          quota w) bad hp hTest hLoss

set_option maxHeartbeats 2500000 in
/-- The actual selected canonical law supplies an endpoint-uniform
rejection budget and a common-intensity weighted encounter bound. The
analytic input concerns compact pairs before auxiliary selection. -/
theorem warmTransportPhysicalRetainedRouteBudget_of_candidates {base : ℕ} (hb : 30 < base)
    (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1) (H J : ℕ) (hDepth : 0 < H + J)
    (hZ : 0 < interactionPartitionFunction b v T) (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {α ε q : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ x : X, supported ε x x) (quota : ℕ) (p : ℝ≥0∞) (hp : p ≤ 1)
    (hqLoss : ENNReal.ofReal (6 * (quota : ℝ) * q) ≤ p)
    {R ζ : ℝ} (hR : R ≤ (base : ℝ) ^ J) (hζ : 0 ≤ ζ) (hζb : (base : ℝ) ^ ζ = 2)
    (hCandidate : ∀ S : Finset GoodSiteWitness.Position, BalancedPeriodicSites (base ^ H) (base ^ J) R ζ S →
      μ α q {z | ∀ w ∈ S, short[base ^ (H + J)] (before) quota z w} ≤ p ^ S.card)
    (x y : ℕ → Child base) {e δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e) (he : e ≤ 1)
    (a c : Ω → ℝ) (ha : Measurable a) (hc : Measurable c) :
    let ν := μ α q
    let p' := (base : ℝ≥0∞) ^ 6 * goodSiteJointFailureBase 2 p
    let leaf (z : Ω) (l : ℕ) (v : Child (base ^ l)) :=
      short[base ^ (H + J)] (after) quota z (fun i ↦ (v i).val)
    let Good (z : Ω) := recursivelyGood (H + J) (leaf z)
    let A := {z | Accepted (H + J) (Good z) (routeObstacle (Good z)) x y}
    let w (z : Ω) := commonDeletionWeight e δ (a z) (c z)
    p' < 1 → (base : ℝ≥0∞) ^ 6 * p' ^ (1 / (61 ^ 3 : ℝ)) < 1 →
      ν.real Aᶜ ≤ rejectionBound base p'.toReal ∧
      (∫ z in Aᶜ, w z ∂ν) ≤ e * rejectionBound base p'.toReal ∧
      (∫ z, w z * routePatternMoment (by omega : 4 ≤ base) x y (routeLeafPattern (leaf z) (H + J))
        30 (routeEncounterExponent base) ∂ν) ≤ routeEncounterMomentBound base := by
  intro ν p' leaf Good A w hp' hq'
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_warmTransportClosedEnvironmentMeasure
    b T k v r reg clearance cap visitors hZ hRange hr hα hα₁ hε hq hq₁ hScale hSmall hMean
  let B := short[base ^ (H + J)] (after) quota
  have hMeas (v : GoodSiteWitness.Position) : MeasurableSet {z | B z v} :=
    measurableSet_warmTransportFineHomeShortage b T k (after)
      (fun _ ↦ measurable_warmTransportEnvironmentObservedTerminalCount b T k r (measurableSet_torusMeshCell _ _)
        MeasurableSet.univ) quota v
  have hJoint (S : Finset GoodSiteWitness.Position) (hS : BalancedPeriodicSites (base ^ H) (base ^ J) R ζ S) :
      ν {z | ∀ w ∈ S, B z w} ≤ goodSiteJointFailureBase 2 p ^ S.card := by
    exact measure_warmTransportRetainedBad_le_of_candidateTail b T k v r reg clearance cap visitors
      (pow_pos (by omega : 0 < base) _) (pow_add base H J) hZ hRange hr hα hα₁ hε hq hq₁
        hScale hSmall hMean quota p hp hqLoss hCandidate S hS
  have hAccept := routeEnvironmentAcceptance_mass_ge_of_balanced (by omega : 4 ≤ base) ν H J B hMeas x y
    (goodSiteJointFailureBase 2 p) hR hζ hζb hJoint hp' hq'
  have hA : MeasurableSet A := measurableSet_routeObstacle_accepted leaf (fun _ _ ↦ hMeas _) (H + J) x y
  have hRej : ν.real Aᶜ ≤ rejectionBound base p'.toReal := by
    rw [measureReal_compl hA, probReal_univ]
    exact sub_le_comm.mp hAccept
  have hw (z : Ω) : w z ∈ Icc 0 e := commonDeletionWeight_mem_Icc hδ₀ hδ (a z) (c z)
  have hwM : Measurable w := measurable_commonDeletionWeight ha hc
  have hwI : Integrable w ν := (integrable_const e).mono' hwM.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ (Real.norm_of_nonneg (hw z).1).trans_le (hw z).2)
  have hWeighted : (∫ z in Aᶜ, w z ∂ν) ≤ e * rejectionBound base p'.toReal := by
    calc
      _ ≤ ∫ _z in Aᶜ, e ∂ν := setIntegral_mono hwI.integrableOn (integrable_const e).integrableOn
        (fun z ↦ (hw z).2)
      _ = e * ν.real Aᶜ := by simp [smul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hRej (hδ₀.trans hδ)
  have hZ' : routeEncounterExponent base * (379 * (base : ℝ) * 61 ^ 3) =
      (319 * (10233 * (base : ℝ)))⁻¹ := div_mul_cancel₀ _ (by positivity)
  refine ⟨hRej, hWeighted, ?_⟩
  exact (integral_routeEnvironmentWeightedMoment_le (by omega : 4 ≤ base) x y ν leaf
    (fun v ↦ hMeas _) w hwM.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ⟨(hw z).1, (hw z).2.trans he⟩) hDepth hb hContract
    (routeEncounterExponent_pos (by omega)).le hZ'.le).2

end
end BoseEinstein
