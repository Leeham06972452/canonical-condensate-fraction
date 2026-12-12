import BoseEinstein.SparseProbeWholePeriodSurvival
import BoseEinstein.OpenArmCanonicalTimePartition

/-! The whole-period bounded interaction separates over unchanged and incident pairs. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

open private integrable_canonicalPairPotential from BoseEinstein.OpenArmCanonicalTimePartition

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

private def wholePeriodBoundedPairAction (b : Box) (v : BoundedRepulsion)
    (x y : ConfigurationPath 1 b.side) : ℝ :=
  ∫ u : Time, v.periodize b.side (x u 0 - y u 0)

private def wholePeriodBoundedExteriorHalfAction (v : BoundedRepulsion) (d : Bool) (ξ : s.ExteriorArray) : ℝ :=
  ∑ i : Fin b.particles, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
    if hi : (d, i) ∈ s.Exterior then
      if hj : (d, j) ∈ s.Exterior then wholePeriodBoundedPairAction b v (ξ ⟨(d, i), hi⟩) (ξ ⟨(d, j), hj⟩)
      else 0
    else 0

private def wholePeriodBoundedLiveHalfAction (v : BoundedRepulsion) (d : Bool) (ω : WholePeriodPathArray b) : ℝ :=
  ∑ i : Fin b.particles, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
    if (d, i) ∈ s.Exterior ∧ (d, j) ∈ s.Exterior then 0
    else wholePeriodBoundedPairAction b v (ω (d, i)) (ω (d, j))

private theorem wholePeriodBoundedHalfAction_reconstruct (v : BoundedRepulsion) (p : s.PriorSample) (d : Bool) :
    (∫ u : Time, (Interaction.bounded v).pairEnergy b
      ((openArmSingletonPathEquiv b).symm (fun i ↦ (s.reconstruct p).2 (d, i)) u)) =
      s.wholePeriodBoundedExteriorHalfAction v d p.2.1 +
        s.wholePeriodBoundedLiveHalfAction v d (s.reconstruct p).2 := by
  let ω := (s.reconstruct p).2
  let path := (openArmSingletonPathEquiv b).symm (fun i ↦ ω (d, i))
  let g (i j : Fin b.particles) (u : Time) := v.periodize b.side (path u i - path u j)
  let after (i : Fin b.particles) := Finset.univ.filter (fun j ↦ i < j)
  have hInt (i j : Fin b.particles) : Integrable (g i j) volume := integrable_canonicalPairPotential b v path i j
  change (∫ u : Time, ∑ i, ∑ j ∈ after i, g i j u) = _
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum (after i) (fun j _ ↦ hInt i j))]
  unfold wholePeriodBoundedExteriorHalfAction wholePeriodBoundedLiveHalfAction
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ ↦ hInt i j), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hPair : (∫ u : Time, g i j u) = wholePeriodBoundedPairAction b v (ω (d, i)) (ω (d, j)) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun _ ↦ by simp only [g, path, openArmSingletonPathEquiv_symm_apply]
  rw [hPair]
  by_cases hi : (d, i) ∈ s.Exterior <;> by_cases hj : (d, j) ∈ s.Exterior <;> simp [hi, hj]
  rw [← s.sparseWholePeriod_reconstruct_exterior p ⟨(d, i), hi⟩,
    ← s.sparseWholePeriod_reconstruct_exterior p ⟨(d, j), hj⟩]
  all_goals rfl

/-- The fixed weight of all bounded interactions between unchanged pieces,
together with their external field. -/
def sparseWholePeriodBoundedExteriorWeight [Fintype s.Exterior] (v : BoundedRepulsion)
    (w : Torus b.side → ℝ) (ξ : s.ExteriorArray) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(s.halfTime.val * (s.wholePeriodBoundedExteriorHalfAction v true ξ +
    s.wholePeriodBoundedExteriorHalfAction v false ξ)))) * s.sparseWholePeriodExteriorField w ξ

/-- The weight of all bounded interactions incident to new pieces, together
with the field on the new pieces. -/
def sparseWholePeriodBoundedLiveWeight (v : BoundedRepulsion) (w : Torus b.side → ℝ)
    (p : s.PriorSample) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(s.halfTime.val * (s.wholePeriodBoundedLiveHalfAction v true (s.reconstruct p).2 +
    s.wholePeriodBoundedLiveHalfAction v false (s.reconstruct p).2)))) * s.sparseWholePeriodLiveField w p.2.2

theorem sparseWholePeriodBoundedExteriorWeight_ne_top [Fintype s.Exterior] (v : BoundedRepulsion)
    (w : Torus b.side → ℝ) (ξ : s.ExteriorArray) : s.sparseWholePeriodBoundedExteriorWeight v w ξ ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top)

theorem sparseWholePeriodBoundedExteriorWeight_ne_zero [Fintype s.Exterior] (v : BoundedRepulsion)
    (w : Torus b.side → ℝ) (ξ : s.ExteriorArray) : s.sparseWholePeriodBoundedExteriorWeight v w ξ ≠ 0 := by
  apply mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

private theorem wholePeriodBoundedLiveHalfAction_nonneg (v : BoundedRepulsion) (d : Bool)
    (ω : WholePeriodPathArray b) : 0 ≤ s.wholePeriodBoundedLiveHalfAction v d ω := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact le_rfl
  · exact integral_nonneg fun _ ↦ v.periodize_nonneg b.side _

theorem sparseWholePeriodBoundedLiveWeight_le_one (v : BoundedRepulsion) {w : Torus b.side → ℝ}
    (hw : ∀ x, 0 ≤ w x) (p : s.PriorSample) : s.sparseWholePeriodBoundedLiveWeight v w p ≤ 1 := by
  refine mul_le_one' ?_ (s.sparseWholePeriodLiveField_le_one hw p.2.2)
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg s.halfTime.property.le (add_nonneg (s.wholePeriodBoundedLiveHalfAction_nonneg v true _)
      (s.wholePeriodBoundedLiveHalfAction_nonneg v false _)))))

/-- On each individual replant fibre, the two bounded weights multiply to
the original chronological interaction and field. -/
theorem sparseWholePeriodBoundedWeight_reconstruct [Fintype s.Exterior]
    (v : BoundedRepulsion) (w : Torus b.side → ℝ) (p : s.PriorSample) :
    wholePeriodChronologicalInteraction b (.bounded v) s.halfTime.val (s.reconstruct p).2 *
        sparseWholePeriodFieldWeight b s.halfTime.val w (s.reconstruct p).2 =
      s.sparseWholePeriodBoundedExteriorWeight v w p.2.1 * s.sparseWholePeriodBoundedLiveWeight v w p := by
  rw [s.sparseWholePeriodFieldWeight_reconstruct_eq]
  unfold sparseWholePeriodBoundedExteriorWeight sparseWholePeriodBoundedLiveWeight
  have hInt : wholePeriodChronologicalInteraction b (.bounded v) s.halfTime.val (s.reconstruct p).2 =
      ENNReal.ofReal (Real.exp (-(s.halfTime.val * (s.wholePeriodBoundedExteriorHalfAction v true p.2.1 +
        s.wholePeriodBoundedExteriorHalfAction v false p.2.1)))) *
      ENNReal.ofReal (Real.exp (-(s.halfTime.val * (s.wholePeriodBoundedLiveHalfAction v true (s.reconstruct p).2 +
        s.wholePeriodBoundedLiveHalfAction v false (s.reconstruct p).2)))) := by
    simp only [wholePeriodChronologicalInteraction, interactionPathWeight, softPathWeight]
    rw [s.wholePeriodBoundedHalfAction_reconstruct, s.wholePeriodBoundedHalfAction_reconstruct,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  rw [hInt]
  ac_rfl

set_option maxHeartbeats 1600000 in
/-- No incident contact within the support radius makes the bounded live
interaction factor one. The unchanged exterior retains its bounded weight. -/
theorem sparseWholePeriodLiveWeight_support_le_bounded (v : BoundedRepulsion)
    (w : Torus b.side → ℝ) (p : s.PriorSample) :
    s.sparseWholePeriodLiveWeight v.range w p ≤ s.sparseWholePeriodBoundedLiveWeight v w p := by
  let ω := (s.reconstruct p).2
  by_cases hp : ω ∈ s.sparseWholePeriodLiveClear v.range
  · have hZero (d : Bool) : s.wholePeriodBoundedLiveHalfAction v d ω = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j hj
      have hij := (Finset.mem_filter.mp hj).2
      by_cases h : (d, i) ∈ s.Exterior ∧ (d, j) ∈ s.Exterior
      · exact ite_eq_left h
      · rw [ite_eq_right h]
        have hNe : (d, i) ≠ (d, j) := fun hp ↦ hij.ne (congrArg Prod.snd hp)
        have hLive : (d, i) ∉ s.Exterior ∨ (d, j) ∉ s.Exterior := not_and_or.mp h
        unfold wholePeriodBoundedPairAction
        have hDist (u : Time) : v.range < torusDistance b.side (ω (d, i) u 0) (ω (d, j) u 0) :=
          hp (d, i) (d, j) rfl hNe hLive u
        have hClear (u : Time) : v.periodize b.side (ω (d, i) u 0 - ω (d, j) u 0) = 0 :=
          boundedRepulsion_periodize_eq_zero_of_range_lt b.side v _ _ (hDist u)
        simp only [hClear, integral_zero]
    unfold sparseWholePeriodLiveWeight sparseWholePeriodBoundedLiveWeight
    change (s.sparseWholePeriodLiveClear v.range).indicator _ ω * _ ≤
      ENNReal.ofReal (Real.exp (-(s.halfTime.val * (s.wholePeriodBoundedLiveHalfAction v true ω +
        s.wholePeriodBoundedLiveHalfAction v false ω)))) * _
    simp only [indicator_of_mem hp, hZero, add_zero, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul, le_rfl]
  · unfold sparseWholePeriodLiveWeight
    change (s.sparseWholePeriodLiveClear v.range).indicator _ ω * _ ≤ _
    rw [indicator_of_notMem hp, zero_mul]
    exact zero_le

end
end BoseEinstein.OpenArmWholePeriodStitch
