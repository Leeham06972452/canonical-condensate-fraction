import BoseEinstein.SparseProbeColdQuarterOffsetIntegral

/-! Match the retained-root finite set with the exact old weight of the cold bath mean. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

set_option maxHeartbeats 2300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Fixed-offset estimates for the finite sets of physically retained
roots bound the original centered bath-loss mean on the complete quarters. -/
theorem quarterRetainedRootMean_boundedColdBathLoss_le_of_retainedOffsets
    (b : Box) (a : BoundedRepulsion) (T : Temperature) {l t : ℝ} (hl : 0 < l) (ht : 0 < t)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {I Q : Type*} [Fintype I] [Fintype Q]
    (sites : I × Q ↪ Child m) (w : Torus b.side → ℝ) (q : ℝ≥0∞)
    (old : QuarterRetainedOldTest b (m := m)) (hOld : ∀ τ σ root h, Measurable (old τ σ root (sites h)))
    (hOne : ∀ τ σ root h p, old τ σ root (sites h) p ≤ 1)
    (buffer : ℝ) (cutoff : Time) (hCutoff : 0 < (cutoff : ℝ))
    (hCover : buffer + t / (n : ℝ) ≤ t * (cutoff : ℝ)) (E : ℝ≥0∞) :
    let v := Interaction.bounded a
    let D₀ := torusTrimmedMeshCell b.side (fun _ ↦ ⟨0, hm⟩) (3 / 8)
    let Z := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
    let roots (k : Q) (τ σ : Equiv.Perm (Fin b.particles)) (p : CanonicalSubperiodArmArray b) (i : I) :=
      Finset.univ.filter (fun root : Fin b.particles ↦ old τ σ root (sites (i, k))
        (splitTiltedSubperiodArms b (Frozen root) p) ≠ 0)
    (∀ k, ∀ z ∈ D₀, q * ((Z⁻¹ * c ^ 2) * ∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles),
      ∫⁻ p, (∑ i, ∑ root ∈ roots k τ σ p i,
        sparseProbeColdQuarterBathCharge b t τ σ root (splitTiltedSubperiodArms b (Frozen root) p).1.1
          a.range buffer n cutoff (z + sparseProbeMeshCoreShift b.side (sites (i, k))))
        ∂staticProbeSubperiodLiftedBranch b v l ht τ σ w) ≤ E) →
    q * quarterRetainedRootMean b v T l ht (Finset.univ.map sites) w old
      (fun τ σ root i e ↦ ENNReal.ofReal (boundedQuarterCenteredBathLoss b a t τ σ root i e)) ≤
      (Fintype.card Q : ℝ≥0∞) * E * ENNReal.ofReal ((torusMeshWidth b.side m / 4) ^ 3) := by
  intro v D₀ Z c roots hOffset
  refine quarterRetainedRootMean_boundedColdBathLoss_le_of_fixedOffset b a T hl ht hm hn sites w q old hOld buffer cutoff hCutoff hCover E ?_
  intro k z hz
  let x (i : I) := z + sparseProbeMeshCoreShift b.side (sites (i, k))
  let ν τ σ := staticProbeSubperiodLiftedBranch b v l ht τ σ w
  let B (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (i : I) (p : CanonicalSubperiodArmArray b) :=
    sparseProbeColdQuarterBathCharge b t τ σ root (splitTiltedSubperiodArms b (Frozen root) p).1.1 a.range buffer n cutoff (x i)
  let F (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (i : I) (p : CanonicalSubperiodArmArray b) :=
    B τ σ root i p * old τ σ root (sites (i, k)) (splitTiltedSubperiodArms b (Frozen root) p)
  have hF (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (i : I) : Measurable (F τ σ root i) := by
    let split := splitTiltedSubperiodArms b (Frozen root)
    have hArg : Measurable (fun p : CanonicalSubperiodArmArray b ↦ ((split p).1.1, x i)) :=
      (measurable_fst.fst.comp split.measurable).prodMk measurable_const
    have hB := (measurable_sparseProbeColdQuarterBathCharge b t τ σ root a.range buffer n cutoff).comp hArg
    exact hB.mul ((hOld τ σ root (i, k)).comp split.measurable)
  have hPoint (τ σ : Equiv.Perm (Fin b.particles)) (i : I) (p : CanonicalSubperiodArmArray b) :
      (∑ root, F τ σ root i p) ≤ ∑ root ∈ roots k τ σ p i, B τ σ root i p := by
    simp only [roots, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro root _
    by_cases hr : old τ σ root (sites (i, k)) (splitTiltedSubperiodArms b (Frozen root) p) = 0
    · simp only [F, hr, ne_eq, not_true_eq_false, ite_false, mul_zero, zero_le]
    · rw [ite_eq_left hr]
      exact (mul_le_mul' le_rfl (hOne τ σ root (i, k) _)).trans_eq (mul_one _)
  have hBranch (τ σ : Equiv.Perm (Fin b.particles)) :
      (∑ root, ∑ i, ∫⁻ p, F τ σ root i p ∂ν τ σ) ≤ ∫⁻ p, ∑ i, ∑ root ∈ roots k τ σ p i, B τ σ root i p ∂ν τ σ := by
    simp_rw [← lintegral_finsetSum _ (fun i _ ↦ hF τ σ _ i),
      ← lintegral_finsetSum _ (fun root _ ↦ Finset.measurable_fun_sum _ (fun i _ ↦ hF τ σ root i))]
    apply lintegral_mono
    intro p
    change (∑ root, ∑ i, F τ σ root i p) ≤ ∑ i, ∑ root ∈ roots k τ σ p i, B τ σ root i p
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ ↦ hPoint τ σ i p
  change (q * (Z⁻¹ * c ^ 2)) * (∑ τ, ∑ σ, ∑ root, ∑ i, ∫⁻ p, F τ σ root i p ∂ν τ σ) ≤ E
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun σ _ ↦ hBranch τ σ)).trans ?_
  rw [mul_assoc]
  exact hOffset k z hz

end
end BoseEinstein
