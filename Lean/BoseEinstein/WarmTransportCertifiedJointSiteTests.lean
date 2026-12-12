import BoseEinstein.WarmTransportCanonicalCandidateTail
import BoseEinstein.WarmTransportCanonicalSiteHalfPaths
import BoseEinstein.GoodSiteJointFailure

/-! Separate canonical joint tests for the certified warm mark count. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

noncomputable section

variable (b : Box) (T : Temperature) (k : ℕ)

local notation "X" => Torus b.side
local notation "Y" => CanonicalMarkedLoopSample b

private theorem warmTransportHalfAnchorFail_imp_visitorFail (r : ℝ) (cap : ℕ) (x : X)
    (p : CanonicalLoopSample b) (hAnchor : WarmTransportHalfAnchorFail b T r cap x p) :
    WarmTransportHalfVisitorFail b T r cap x p := by
  let ω := canonicalLoopHalfPath b T false p
  have hSub : canonicalHalfTestedLabels b {u | u 0 0 ∈ warmTransportOpenSiteBall b r x} ω ⊆
      canonicalHalfTestedLabels b {u | pathVisitsBall b.side (200 * r) x 0 u} ω := by
    intro i hi
    obtain ⟨_, h⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, ?_⟩
    change BoseEinstein.torusDistance b.side (singleSegment ω i 0 0) x ≤ 200 * r
    rw [torusDistance_comm]
    exact le_of_lt h
  exact hAnchor.trans_le ((Finset.card_le_card hSub).trans (Nat.le_add_right _ _))

private theorem shortEligible_card_le_warmTransportCanonicalCertifiedCount
    (r reg clearance : ℝ) (cap : ℕ) (x : X) (U : Set X) (R : ℝ) (Q : ℕ) (p : Y)
    (hPass : WarmTransportCanonicalLoopSitePass b T k r reg clearance cap cap x p.1) :
    ((canonicalTerminalShortDiameterEligibleLabels b T U Q k R p).card : ℝ≥0∞) ≤
      warmTransportCanonicalCertifiedCount b T k r reg clearance cap cap x U R p := by
  unfold warmTransportCanonicalCertifiedCount
  rw [show canonicalTerminalShortDiameterEligibleLabels b T U Q k R p = Finset.univ.filter (fun i ↦
    i ∈ canonicalTerminalShortDiameterEligibleLabels b T U Q k R p) from by ext i; simp,
    Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ canonicalTerminalShortDiameterEligibleLabels b T U Q k R p
  · have hi' := Finset.mem_filter.mp hi
    obtain ⟨hLong, hEligible⟩ := mem_eligibleCenters.mp hi'.1
    have hHit : p.1 ∈ warmTransportCanonicalTerminalEvent b T k r reg clearance cap cap x U R i :=
      ⟨(Finset.mem_filter.mp hLong).2.1, hPass, hi'.2⟩
    simp only [hi, ite_true, Nat.cast_one, hEligible, indicator_of_mem hHit, Pi.one_apply, le_rfl]
  · simp only [hi, ite_false, Nat.cast_zero, zero_le]

variable (v : Interaction) (r reg clearance : ℝ) (cap : ℕ) (α : Icc (0 : ℝ) 1)

local notation "μ" => canonicalMarkedLoopMeasure b v T α
local notation "Witness" => GoodSiteWitness.Position

/-- Test the actual visitor, regularity, two phase separation, and short
eligible supply events on one balanced witness set. The equal anchor cap
follows from the visitor cap. -/
def warmTransportCanonicalSiteFailureColor (Q quota : ℕ) (R : ℝ)
    (center : Witness → X) (region : Witness → Set X) (c : Fin 3 ⊕ Bool) (w : Witness) : Set Y :=
  match c with
  | .inl j => ![{p | WarmTransportHalfVisitorFail b T r cap (center w) p.1},
      {p | WarmTransportHalfRegularFail b T r reg (center w) p.1},
      {p | ((canonicalTerminalShortDiameterEligibleLabels b T (region w) Q k R p).card : ℝ≥0∞) < quota}] j
  | .inr phase => {p | canonicalPhaseClosePair b (if phase then 1 else 0)
      (warmTransportOpenSiteBall b r (center w)) clearance (canonicalLoopHalfPath b T false p.1)}

set_option maxHeartbeats 2100000 in
/-- Joint certified shortages have an exponential base obtained by
thinning the five original canonical physical failure events. -/
theorem measure_warmTransportCanonicalCertifiedShortage_le_of_tests
    (hZ : 0 < interactionPartitionFunction b v T) {n L : ℕ} {R ζ : ℝ}
    (Q quota : ℕ) (diameter : ℝ) (center : Witness → X) (region : Witness → Set X)
    {p : ℝ≥0∞} (hp : p ≤ 1)
    (hTests : ∀ S : Finset Witness, BalancedPeriodicSites n L R ζ S → ∀ c,
      μ {z | ∀ w ∈ S, z ∈ warmTransportCanonicalSiteFailureColor b T k r reg clearance cap Q quota diameter
        center region c w} ≤ p ^ S.card)
    (S : Finset Witness) (hS : BalancedPeriodicSites n L R ζ S) :
    μ {z | ∀ w ∈ S, warmTransportCanonicalCertifiedCount b T k r reg clearance cap cap (center w) (region w)
      diameter z < (quota : ℝ≥0∞)} ≤ goodSiteJointFailureBase 5 p ^ S.card := by
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b v T) := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure (markLaw α : Measure (Fin b.particles → Bool)) := by unfold markLaw; infer_instance
  have hPres : MeasurePreserving (Prod.fst : Y → CanonicalLoopSample b) μ (canonicalLoopMeasure b v T) :=
    measurePreserving_fst
  let failure := warmTransportCanonicalSiteFailureColor b T k r reg clearance cap Q quota diameter center region
  let τ := p ^ (1 / (100 : ℝ))
  have hτ : τ ≤ 1 := (ENNReal.rpow_le_rpow hp (by positivity)).trans_eq (ENNReal.one_rpow _)
  have hPa (w : S) := hPres.quasiMeasurePreserving.ae
    (ae_warmTransportCanonicalLoopSiteFailure_iff_halfPaths b v T k r reg clearance cap cap (center w.val))
  have hSub : ∀ᵐ z ∂μ, (∀ w ∈ S, warmTransportCanonicalCertifiedCount b T k r reg clearance cap cap
      (center w) (region w) diameter z < (quota : ℝ≥0∞)) → ∀ w ∈ S, ∃ c, z ∈ failure c w := by
    filter_upwards [ae_all_iff.2 hPa] with z hz hShort w hw
    by_cases hPass : WarmTransportCanonicalLoopSitePass b T k r reg clearance cap cap (center w) z.1
    · refine ⟨.inl 2, ?_⟩
      exact (shortEligible_card_le_warmTransportCanonicalCertifiedCount b T k r reg clearance cap (center w)
        (region w) diameter Q z hPass).trans_lt (hShort w hw)
    · rcases (hz ⟨w, hw⟩).mp hPass with hAnchor | hVisitor | hRegular | hClose
      · exact ⟨.inl 0, warmTransportHalfAnchorFail_imp_visitorFail b T r cap (center w) z.1 hAnchor⟩
      · exact ⟨.inl 0, hVisitor⟩
      · exact ⟨.inl 1, hRegular⟩
      · exact hClose.elim (fun h ↦ ⟨.inr false, h⟩) fun h ↦ ⟨.inr true, h⟩
  have hTypes (A : Finset Witness) (hAS : A ⊆ S) (hBal : OpenArmBalanced A (blockAt L)) (c : Fin 3 ⊕ Bool) :
      μ {z | ∀ w ∈ A, z ∈ failure c w} ≤ τ ^ ((4 * (Fintype.card (Fin 3 ⊕ Bool)) ^ 2) * A.card) := by
    have hPow : τ ^ ((4 * (Fintype.card (Fin 3 ⊕ Bool)) ^ 2) * A.card) = p ^ A.card := by
      rw [show 4 * (Fintype.card (Fin 3 ⊕ Bool)) ^ 2 = 100 by simp, pow_mul]
      congr 1
      change (p ^ (1 / (100 : ℝ))) ^ (100 : ℕ) = p
      rw [← ENNReal.rpow_mul_natCast]
      norm_num
    rw [hPow]
    by_cases hA : A.Nonempty
    · exact hTests A (hS.mono_balanced hAS hA hBal) c
    · let _ : IsProbabilityMeasure μ := by unfold canonicalMarkedLoopMeasure; infer_instance
      rw [Finset.not_nonempty_iff_eq_empty.mp hA]
      simp
  calc
    _ ≤ μ {z | ∀ w ∈ S, ∃ c, z ∈ failure c w} := measure_mono_ae hSub
    _ ≤ 5 * (2 * τ) ^ S.card := by
      simpa only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Nat.reduceAdd, Nat.cast_ofNat] using
        measure_openArm_allBad_le μ S (blockAt L) hS.2.2.1 failure (by simp) hτ hTypes
    _ ≤ (5 : ℝ≥0∞) ^ S.card * (2 * τ) ^ S.card :=
      mul_le_mul' (by simpa only [pow_one] using
        pow_le_pow_right' (by norm_num : (1 : ℝ≥0∞) ≤ 5) (Finset.one_le_card.mpr hS.1)) le_rfl
    _ = _ := by
      rw [← mul_pow]
      change (5 * (2 * τ)) ^ S.card = (2 * 5 * τ) ^ S.card
      rw [← mul_assoc, mul_comm (5 : ℝ≥0∞) 2]

end
end BoseEinstein
