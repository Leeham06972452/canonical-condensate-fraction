import BoseEinstein.DeletionTransportRetainedConditional
import BoseEinstein.GoodSiteRouteAcceptanceFromWitnesses
import BoseEinstein.VacancySiteCounting

/-! # The retained Gibbs labels as the routing environment -/

namespace BoseEinstein

open GoodSiteRouting GoodSiteWitness MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {I O : Type*} [Fintype I] [DecidableEq I]

/-- At a fine site, count exactly the free, retained pairs whose incoming
anchors are in the site's half-open torus mesh cell. -/
def deletionRetainedSiteLabels (L : SideLength) {m : ℕ} (site : Child m)
    (free : Finset I) (pairing : I ≃ O) (incoming : I → Torus L) (outgoing : O → Torus L) (r : ℝ) : Finset I := by
  classical
  exact (free ∩ openArmRetainedLabels L pairing incoming outgoing r).filter
    fun i ↦ incoming i ∈ torusMeshCell L site

theorem mem_deletionRetainedSiteLabels (L : SideLength) {m : ℕ} (site : Child m)
    (free : Finset I) (pairing : I ≃ O) (incoming : I → Torus L) (outgoing : O → Torus L) (r : ℝ) (i : I) :
    i ∈ deletionRetainedSiteLabels L site free pairing incoming outgoing r ↔
      i ∈ free ∧ torusDistance L (incoming i) (outgoing (pairing i)) ≤ r ∧
        incoming i ∈ torusMeshCell L site := by
  simp [deletionRetainedSiteLabels, openArmRetainedLabels, and_assoc]

/-- The joint witness estimates use ordinary natural coordinates. On the
fine torus mesh this predicate is exactly the retained-count bad-site test. -/
def deletionRetainedFineBad (L : SideLength) (m : ℕ)
    (free : Finset I) (pairing : I ≃ O) (incoming : I → Torus L) (outgoing : O → Torus L)
    (r a α : ℝ) (v : GoodSiteWitness.Position) : Prop :=
  ∃ hv : ∀ k, v k < m,
    ((deletionRetainedSiteLabels L (fun k ↦ ⟨v k, hv k⟩) free pairing incoming outgoing r).card : ℝ) <
      a * α * r ^ 3 / 2

theorem deletionRetainedFineBad_of_site (L : SideLength) {m : ℕ} (site : Child m)
    (free : Finset I) (pairing : I ≃ O) (incoming : I → Torus L) (outgoing : O → Torus L) (r a α : ℝ) :
    deletionRetainedFineBad L m free pairing incoming outgoing r a α (fun k ↦ (site k).val) ↔
      ((deletionRetainedSiteLabels L site free pairing incoming outgoing r).card : ℝ) < a * α * r ^ 3 / 2 := by
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun k ↦ (site k).isLt, h⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω] (L : SideLength)
  (free : Ω → Finset I) (pairing : Ω → I ≃ O)
  (incoming : Ω → I → Torus L) (outgoing : Ω → O → Torus L)

/-- The retained count is measurable on the data with the pairing and
free set exposed. No retained position enters the count. -/
theorem measurable_deletionRetainedSiteCount {m : ℕ} (site : Child m) (r : ℝ)
    (hFree : ∀ i, MeasurableSet {ω | i ∈ free ω}) (hIn : ∀ i, Measurable (fun ω ↦ incoming ω i))
    (hOut : ∀ i, Measurable (fun ω ↦ outgoing ω (pairing ω i))) :
    Measurable (fun ω ↦ ((deletionRetainedSiteLabels L site (free ω) (pairing ω)
      (incoming ω) (outgoing ω) r).card : ℝ)) := by
  let C (i : I) := {ω | i ∈ free ω} ∩
    {ω | torusDistance L (incoming ω i) (outgoing ω (pairing ω i)) ≤ r} ∩
      {ω | incoming ω i ∈ torusMeshCell L site}
  have hC (i : I) : MeasurableSet (C i) :=
    ((hFree i).inter (measurableSet_le ((continuous_torusDistance L).measurable.comp
      ((hIn i).prodMk (hOut i))) measurable_const)).inter
        ((hIn i) (measurableSet_torusMeshCell L site))
  have hEq (ω : Ω) : deletionRetainedSiteLabels L site (free ω) (pairing ω) (incoming ω) (outgoing ω) r =
      failedSites C ω := by
    ext i
    simp only [mem_deletionRetainedSiteLabels, mem_failedSites_iff, C, mem_inter_iff, mem_ofPred_eq, and_assoc]
  simp only [hEq]
  exact measurable_card_failedSites C hC

theorem measurableSet_deletionRetainedFineBad (m : ℕ) (r a α : ℝ) (v : GoodSiteWitness.Position)
    (hFree : ∀ i, MeasurableSet {ω | i ∈ free ω}) (hIn : ∀ i, Measurable (fun ω ↦ incoming ω i))
    (hOut : ∀ i, Measurable (fun ω ↦ outgoing ω (pairing ω i))) :
    MeasurableSet {ω | deletionRetainedFineBad L m (free ω) (pairing ω) (incoming ω) (outgoing ω) r a α v} := by
  by_cases hv : ∀ k, v k < m
  · let site : Child m := fun k ↦ ⟨v k, hv k⟩
    have hEvent : {ω | deletionRetainedFineBad L m (free ω) (pairing ω) (incoming ω) (outgoing ω) r a α v} =
        {ω | ((deletionRetainedSiteLabels L site (free ω) (pairing ω) (incoming ω) (outgoing ω) r).card : ℝ) <
          a * α * r ^ 3 / 2} := by
      ext ω
      exact deletionRetainedFineBad_of_site L site _ _ _ _ _ _ _
    rw [hEvent]
    exact measurableSet_lt (measurable_deletionRetainedSiteCount L free pairing incoming outgoing site r
      hFree hIn hOut) measurable_const
  · simp [deletionRetainedFineBad, hv]

/-- The physical retained-count environment feeds the accepted-route law.
The only badness input is the fine-site estimate on balanced lists. -/
theorem deletionRetainedRouteAcceptance_mass_ge {b : ℕ} (hb : 4 ≤ b)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H J : ℕ) (x y : ℕ → Child b)
    (r a α : ℝ) {R ν : ℝ} (hR : R ≤ (b : ℝ) ^ J) (hν : 0 ≤ ν) (hνb : (b : ℝ) ^ ν = 2)
    (hFree : ∀ i, MeasurableSet {ω | i ∈ free ω}) (hIn : ∀ i, Measurable (fun ω ↦ incoming ω i))
    (hOut : ∀ i, Measurable (fun ω ↦ outgoing ω (pairing ω i))) (p : ℝ≥0∞) :
    let bad (ω : Ω) := deletionRetainedFineBad L (b ^ (H + J)) (free ω) (pairing ω) (incoming ω) (outgoing ω) r a α
    let p' := (b : ℝ≥0∞) ^ 6 * p
    let leaf (ω : Ω) (l : ℕ) (v : Child (b ^ l)) := bad ω (fun i ↦ (v i).val)
    (∀ S : Finset GoodSiteWitness.Position, BalancedPeriodicSites (b ^ H) (b ^ J) R ν S →
      μ {ω | ∀ v ∈ S, bad ω v} ≤ p ^ S.card) →
    p' < 1 → (b : ℝ≥0∞) ^ 6 * p' ^ (1 / (61 ^ 3 : ℝ)) < 1 →
    1 - rejectionBound b p'.toReal ≤
      μ.real {ω | Accepted (H + J) (recursivelyGood (H + J) (leaf ω))
        (routeObstacle (recursivelyGood (H + J) (leaf ω))) x y} := by
  intro bad p' leaf hBad
  exact routeEnvironmentAcceptance_mass_ge_of_balanced hb μ H J bad
    (fun v ↦ measurableSet_deletionRetainedFineBad L free pairing incoming outgoing _ r a α v hFree hIn hOut)
    x y p hR hν hνb hBad

end
end BoseEinstein
