import BoseEinstein.SparseProbeOccupation
import BoseEinstein.SparseProbeSurvivingProposals
import BoseEinstein.SparseProbeQuarterGainBudget
import BoseEinstein.LongProbeAnchorGaussian

/-! The physical old-root reach gate and its conditional Gaussian loss. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped Classical ENNReal

open private measurable_staticProbeRootAnchor from BoseEinstein.SparseProbeSurvivingProposals

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "Frozen" root => (Finset.univ.erase root)

/-- The two recorded physical anchors are within `reach` of the old root. -/
def quarterSubperiodAnchorReach (b : Box) (τ σ : Equiv.Perm (Fin b.particles))
    (root : Fin b.particles) (reach : ℝ) : Set (SubperiodFrozenMarkSample b (Frozen root)) :=
  {p | ∀ d, torusDistance b.side (p.1.2 ⟨root, by simp⟩)
    (staticProbeRootAnchor b τ σ root p.1.1.1.1 d) ≤ reach}

set_option maxHeartbeats 800000 in
theorem measurableSet_quarterSubperiodAnchorReach (b : Box) (τ σ : Equiv.Perm (Fin b.particles))
    (root : Fin b.particles) (reach : ℝ) : MeasurableSet (quarterSubperiodAnchorReach b τ σ root reach) := by
  let X (p : SubperiodFrozenMarkSample b (Frozen root)) := p.1.2 ⟨root, by simp⟩
  let Y (d : Fin 2) (p : SubperiodFrozenMarkSample b (Frozen root)) :=
    staticProbeRootAnchor b τ σ root p.1.1.1.1 d
  have hX : Measurable X := (measurable_pi_apply _).comp measurable_fst.snd
  have hY (d : Fin 2) : Measurable (Y d) :=
    (measurable_staticProbeRootAnchor b τ σ root d).comp measurable_fst.fst
  have hEq : quarterSubperiodAnchorReach b τ σ root reach =
      ⋂ d : Fin 2, {p | torusDistance b.side (X p) (Y d p) ≤ reach} := by
    ext p
    simp only [quarterSubperiodAnchorReach, mem_ofPred_eq, mem_iInter, X, Y]
  rw [hEq]
  refine MeasurableSet.iInter fun d ↦ ?_
  let pair (p : SubperiodFrozenMarkSample b (Frozen root)) : Torus b.side × Torus b.side := (X p, Y d p)
  have hPair : Measurable pair := hX.prodMk (hY d)
  let metric (q : Torus b.side × Torus b.side) := torusDistance b.side q.1 q.2
  have hMetric : Measurable metric := (continuous_torusDistance b.side).measurable
  have hDist : Measurable (metric ∘ pair) := hMetric.comp hPair
  change MeasurableSet {p : SubperiodFrozenMarkSample b (Frozen root) | (metric ∘ pair) p ≤ reach}
  exact measurableSet_le hDist measurable_const

/-- A coarse source of reach `3 * R` from the new target satisfies the
replanting geometry after keeping only anchors within `R` of the old root. -/
theorem quarterSubperiodAnchorReach_le_target
    (b : Box) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    {reach R : ℝ} (hReach : reach ≤ R) {x : Torus b.side}
    {p : SubperiodFrozenMarkSample b (Frozen root)}
    (hp : p ∈ quarterSubperiodAnchorReach b τ σ root reach)
    (hx : torusDistance b.side (p.1.2 ⟨root, by simp⟩) x ≤ 3 * R) (d : Fin 2) :
    torusDistance b.side (staticProbeRootAnchor b τ σ root p.1.1.1.1 d) x ≤ 4 * R := by
  have hAnchor := hp d
  have hTriangle := torusDistance_triangle b.side (staticProbeRootAnchor b τ σ root p.1.1.1.1 d)
    (p.1.2 ⟨root, by simp⟩) x
  have hAnchor' : torusDistance b.side (staticProbeRootAnchor b τ σ root p.1.1.1.1 d)
      (p.1.2 ⟨root, by simp⟩) ≤ reach := by
    rwa [torusDistance_comm]
  linarith only [hAnchor', hx, hReach, hTriangle]

set_option maxHeartbeats 1900000 in
/-- Discarding a root when either physical anchor is far costs a Gaussian
tail factor against the two broadened heat kernels. The frozen-path weight
can be retained in the next averaging step. -/
theorem staticProbeRootLiveMass_quarterAnchorReach_compl_le
    (b : Box) (v : Interaction) {t cutoff : ℝ} (ht : 0 < t) (hCutoff : 0 ≤ cutoff)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    {w : Torus b.side → ℝ} (hw₀ : ∀ x, 0 ≤ w x) (D : Set (Torus b.side)) (hD : MeasurableSet D)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) :
    let y := staticProbeRootAnchor b τ σ root e.1.1 0
    let z := staticProbeRootAnchor b τ σ root e.1.1 1
    staticProbeRootLiveMass b v ht τ σ root w
      ((quarterSubperiodAnchorReach b τ σ root (cutoff * Real.sqrt t))ᶜ.indicator
        (staticProbeRootProbeIndicator b root D)) e ≤
      ENNReal.ofReal (8 * Real.exp (-cutoff ^ 2 / 8)) *
        ∫⁻ x in D, freeTorusHeatKernel b.side (2 * t) y x * freeTorusHeatKernel b.side (2 * t) x z := by
  intro y z
  let J := staticProbeRemainingArmKernel b ht τ σ (Frozen root)
  let f (x : Torus b.side) := freeTorusHeatKernel b.side (2 * t) y x * freeTorusHeatKernel b.side (2 * t) x z
  let c := ENNReal.ofReal (8 * Real.exp (-cutoff ^ 2 / 8))
  have hLeft : Measurable (fun x : Torus b.side ↦ freeTorusHeatKernel b.side (2 * t) x z) := by
    simp_rw [freeTorusHeatKernel_symm b.side (2 * t) _ z]
    exact measurable_freeTorusHeatKernel_right b.side (2 * t) z
  have hf : Measurable f := (measurable_freeTorusHeatKernel_right b.side (2 * t) y).mul hLeft
  rw [← lintegral_const_mul _ hf, ← lintegral_indicator hD]
  unfold staticProbeRootLiveMass
  apply lintegral_mono
  intro x
  let Q (a : RemainingArm (Frozen root) → CanonicalSubperiodLift b) :=
    ((quarterSubperiodAnchorReach b τ σ root (cutoff * Real.sqrt t))ᶜ.indicator
      (staticProbeRootProbeIndicator b root D)) ((e, fun _ ↦ x), a)
  have hPoint (a : RemainingArm (Frozen root) → CanonicalSubperiodLift b) :
      (freeTorusHeatKernel b.side t y x * freeTorusHeatKernel b.side t z x) *
          staticProbeLivePathWeight b v t τ σ (Frozen root) w e.2 a * Q a ≤
        D.indicator (fun x ↦ c * f x) x := by
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
      by_cases hFar : cutoff * Real.sqrt t < torusDistance b.side x y ∨
          cutoff * Real.sqrt t < torusDistance b.side x z
      · have hRej : ((e, fun _ ↦ x), a) ∉ quarterSubperiodAnchorReach b τ σ root (cutoff * Real.sqrt t) := by
          intro h
          exact hFar.elim (fun hy ↦ (not_lt_of_ge (h 0)) hy) (fun hz ↦ (not_lt_of_ge (h 1)) hz)
        have hQ : Q a = 1 := (indicator_of_mem hRej _).trans (indicator_of_mem hx _)
        rw [hQ, mul_one]
        refine (mul_le_of_le_one_right zero_le (staticProbeLivePathWeight_le_one b v ht.le τ σ _ hw₀ e.2 a)).trans ?_
        rw [freeTorusHeatKernel_symm b.side t z x]
        simpa only [mul_one, mul_assoc, c, f] using freeTorusHeatKernel_anchorPair_le b.side ht hCutoff x y z 1 hFar
      · push Not at hFar
        have hPass : ((e, fun _ ↦ x), a) ∈ quarterSubperiodAnchorReach b τ σ root (cutoff * Real.sqrt t) := by
          intro d
          fin_cases d
          · exact hFar.1
          · exact hFar.2
        have hNot : ((e, fun _ ↦ x), a) ∉ (quarterSubperiodAnchorReach b τ σ root (cutoff * Real.sqrt t))ᶜ :=
          fun h ↦ h hPass
        have hQ : Q a = 0 := indicator_of_notMem hNot _
        rw [hQ, mul_zero]
        exact zero_le
    · have hQ : Q a = 0 := by
        by_cases h : ((e, fun _ ↦ x), a) ∈ (quarterSubperiodAnchorReach b τ σ root (cutoff * Real.sqrt t))ᶜ
        · exact (indicator_of_mem h _).trans (indicator_of_notMem hx _)
        · exact indicator_of_notMem h _
      rw [hQ, mul_zero]
      exact zero_le
  change (∫⁻ a, (freeTorusHeatKernel b.side t y x * freeTorusHeatKernel b.side t z x) *
    staticProbeLivePathWeight b v t τ σ (Frozen root) w e.2 a * Q a ∂J (e, fun _ ↦ x)) ≤
    D.indicator (fun x ↦ c * f x) x
  let _ : IsProbabilityMeasure (J (e, fun _ ↦ x)) := inferInstanceAs
    (IsProbabilityMeasure (staticProbeRemainingArmKernel b ht τ σ (Frozen root) (e, fun _ ↦ x)))
  refine (lintegral_mono hPoint).trans_eq ?_
  exact lintegral_const _ |>.trans (by rw [measure_univ, mul_one])

/-- The normalized frozen-exterior mean after broadening just the two
replantable heat kernels. Every exterior weight and length stays physical. -/
def quarterBroadenedRootMean (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {t : ℝ}
    (ht : 0 < t) {m : ℕ} (S : Finset (Child m)) (D : Child m → Set (Torus b.side))
    (w : Torus b.side → ℝ) : ℝ≥0∞ :=
  let Z := canonicalStaticFieldLoopMeasure b v T w (-1) univ
  let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
  (Z⁻¹ * c ^ 2) * ∑ τ, ∑ σ, ∑ root, ∑ i ∈ S, ∫⁻ e,
    let y := staticProbeRootAnchor b τ σ root e.1.1 0
    let z := staticProbeRootAnchor b τ σ root e.1.1 1
    let fill : CanonicalSubperiodLift b := ((root, 0), 0, 0, 0)
    canonicalSubperiodFrozenHeat b l t τ σ (Frozen root) e.1 *
      (staticProbeFrozenPathWeight b v l t τ σ (Frozen root) w e fill *
        ∫⁻ x in D i, freeTorusHeatKernel b.side (2 * t) y x * freeTorusHeatKernel b.side (2 * t) x z)
      ∂canonicalSubperiodFrozenMarkPrior b l ht τ σ (Frozen root)

set_option maxHeartbeats 1600000 in
/-- The exact normalized loss from the reach gate reduces to a single
broadened exterior mean, with an exponentially small cutoff factor. -/
theorem quarterRetainedRootMean_reachRejected_le_broadened
    (b : Box) (v : Interaction) (T : Temperature) {l t cutoff : ℝ}
    (hl : 0 < l) (ht : 0 < t) (hCutoff : 0 ≤ cutoff)
    {m : ℕ} (S : Finset (Child m)) (D : Child m → Set (Torus b.side))
    (hD : ∀ i ∈ S, MeasurableSet (D i))
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    {M : ℝ} (hwM : ∀ x, |w x| ≤ M) :
    quarterRetainedRootMean b v T l ht S w
      (fun τ σ root i ↦ (quarterSubperiodAnchorReach b τ σ root (cutoff * Real.sqrt t))ᶜ.indicator
        (staticProbeRootProbeIndicator b root (D i))) (fun _ _ _ _ _ ↦ 1) ≤
      ENNReal.ofReal (8 * Real.exp (-cutoff ^ 2 / 8)) * quarterBroadenedRootMean b v T l ht S D w := by
  let κ := ENNReal.ofReal (8 * Real.exp (-cutoff ^ 2 / 8))
  set N := ((canonicalStaticFieldLoopMeasure b v T w (-1) univ)⁻¹ *
    ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) ^ 2) with hN
  unfold quarterRetainedRootMean quarterBroadenedRootMean
  simp only [one_mul, ← hN]
  rw [mul_left_comm κ N]
  apply mul_le_mul' (le_refl N)
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro τ _
  apply Finset.sum_le_sum
  intro σ _
  apply Finset.sum_le_sum
  intro root _
  apply Finset.sum_le_sum
  intro i hi
  let old := (quarterSubperiodAnchorReach b τ σ root (cutoff * Real.sqrt t))ᶜ.indicator
    (staticProbeRootProbeIndicator b root (D i))
  let fill : CanonicalSubperiodLift b := ((root, 0), 0, 0, 0)
  have hOld : Measurable old := (measurable_staticProbeRootProbeIndicator b root (hD i hi)).indicator
    (measurableSet_quarterSubperiodAnchorReach b τ σ root _).compl
  change (∫⁻ p, old (splitTiltedSubperiodArms b (Frozen root) p)
    ∂staticProbeSubperiodLiftedBranch b v l ht τ σ w) ≤ _
  rw [lintegral_staticProbeSubperiodLiftedBranch_root b v hl ht τ σ root hw hOld,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro e
  dsimp only
  rw [staticProbeRootLocalMass_eq_frozen_mul_live b v hl.le ht τ σ root hw hw₀ hwM old e fill]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (staticProbeRootLiveMass_quarterAnchorReach_compl_le b v ht hCutoff τ σ root hw₀ (D i) (hD i hi) e))).trans_eq ?_
  ac_rfl

end
end BoseEinstein
