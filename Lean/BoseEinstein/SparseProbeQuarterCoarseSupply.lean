import BoseEinstein.SparseProbeQuarterGainBudget

/-! The unfiltered old-root supply equals the coarse physical cut mass. -/

namespace BoseEinstein

open MeasureTheory Set
open GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

set_option maxHeartbeats 1600000 in
/-- Assign a disjoint coarse source to each target. Before rejecting any
roots, their total normalized supply is the exact cut mass on the sources. -/
theorem quarterRetainedRootMean_coarse_eq_cutMass
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {l t : ℝ} (hl : 0 < l) (ht : 0 < t) (hClock : l + t = T.val⁻¹ / 2)
    {m : ℕ} (S : Finset (Child m)) (D : Child m → Set (Torus b.side))
    (hD : ∀ i ∈ S, MeasurableSet (D i)) (hDisj : (↑S : Set (Child m)).PairwiseDisjoint D)
    {w : Torus b.side → ℝ} (hw : Measurable w) {M : ℝ} (hwM : ∀ x, |w x| ≤ M) :
    quarterRetainedRootMean b v T l ht S w
      (fun _ _ root i ↦ staticProbeRootProbeIndicator b root (D i))
      (fun _ _ _ _ _ ↦ 1) =
    ∫⁻ x in ⋃ i ∈ S, D i, canonicalStaticFieldCutOneBodyDensity b v T w (-1) x := by
  let U := ⋃ i ∈ S, D i
  have hU : MeasurableSet U := S.measurableSet_biUnion hD
  let F (X : Configuration b) := ENNReal.ofReal (cutProbeCount b U X)
  have hF : Measurable F := (measurable_cutProbeCount b hU).ennreal_ofReal
  have hSym (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
      F (relabelConfiguration b σ X) = F X := by
    unfold F cutProbeCount
    rw [cutFieldSum_relabel]
  have hObs := lintegral_staticProbeTiltedMark_eq_liftedBranchSum b v T hZ hl ht hClock hw hwM hF hSym
  let ν := canonicalStaticFieldTiltedLaw b v T w (-1)
  let x (root : Fin b.particles) (p : CanonicalLoopSample b) := p.2.1.1 root
  have hx (root : Fin b.particles) : Measurable (x root) :=
    (measurable_pi_apply root).comp measurable_snd.fst.fst
  have hCut (X : Configuration b) : F X =
      ∑ root : Fin b.particles, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (X root) := by
    unfold F cutProbeCount cutFieldSum
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    apply Finset.sum_congr rfl
    intro root _
    by_cases h : X root ∈ U <;> simp [h]
  have hLocal (τ σ : Equiv.Perm (Fin b.particles)) :
      (∑ root : Fin b.particles, ∑ i ∈ S, ∫⁻ p,
        staticProbeRootProbeIndicator b root (D i) (splitTiltedSubperiodArms b (Frozen root) p)
        ∂staticProbeSubperiodLiftedBranch b v l ht τ σ w) =
      ∫⁻ p, F p.1.1.2 ∂staticProbeSubperiodLiftedBranch b v l ht τ σ w := by
    let g (root : Fin b.particles) (i : Child m) (p : CanonicalSubperiodArmArray b) :=
      staticProbeRootProbeIndicator b root (D i) (splitTiltedSubperiodArms b (Frozen root) p)
    have hg (root : Fin b.particles) (i : Child m) (hi : i ∈ S) : Measurable (g root i) :=
      (measurable_staticProbeRootProbeIndicator b root (hD i hi)).comp
        (splitTiltedSubperiodArms b (Frozen root)).measurable
    let μ := staticProbeSubperiodLiftedBranch b v l ht τ σ w
    change (∑ root, ∑ i ∈ S, ∫⁻ p, g root i p ∂μ) = ∫⁻ p, F p.1.1.2 ∂μ
    have hSum (root : Fin b.particles) :
        (∑ i ∈ S, ∫⁻ p, g root i p ∂μ) = ∫⁻ p, ∑ i ∈ S, g root i p ∂μ :=
      (lintegral_finsetSum S (hg root)).symm
    simp_rw [hSum]
    have hgSum (root : Fin b.particles) :
        Measurable (fun p ↦ ∑ i ∈ S, g root i p) := Finset.measurable_fun_sum _ (hg root)
    rw [← lintegral_finsetSum Finset.univ (fun root _ ↦ hgSum root)]
    apply lintegral_congr
    intro p
    rw [hCut]
    apply Finset.sum_congr rfl
    intro root _
    simp_rw [g, staticProbeRootProbeIndicator_split]
    by_cases hIn : p.1.1.2 root ∈ U
    · obtain ⟨i, hi, hp⟩ := by simpa only [U, mem_iUnion, exists_prop] using hIn
      rw [indicator_of_mem hIn, Finset.sum_eq_single i]
      · exact indicator_of_mem hp _
      · intro j hj hji
        exact indicator_of_notMem (fun h ↦ Set.disjoint_left.mp (hDisj hj hi hji) h hp) _
      · exact fun h ↦ (h hi).elim
    · rw [indicator_of_notMem hIn]
      apply Finset.sum_eq_zero
      intro i hi
      exact indicator_of_notMem (fun h ↦ hIn (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, h⟩⟩)) _
  let Z := canonicalStaticFieldLoopMeasure b v T w (-1) univ
  let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
  calc
    _ = (Z⁻¹ * c ^ 2) * ∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles),
        ∫⁻ p, F p.1.1.2 ∂staticProbeSubperiodLiftedBranch b v l ht τ σ w := by
      unfold quarterRetainedRootMean
      simp only [one_mul, hLocal, Z, c]
    _ = ∫⁻ p, F p.2.1.1 ∂ν := hObs.symm
    _ = ∑ root, (ν.map (x root)) U := by
      simp_rw [hCut]
      have hG : Measurable (U.indicator (fun _ ↦ (1 : ℝ≥0∞))) := measurable_const.indicator hU
      let G (root : Fin b.particles) := (U.indicator (fun _ ↦ (1 : ℝ≥0∞))) ∘ x root
      change (∫⁻ p, ∑ root, G root p ∂ν) = _
      have hG' (root : Fin b.particles) : Measurable (G root) := hG.comp (hx root)
      rw [lintegral_finsetSum _ (fun root _ ↦ hG' root)]
      apply Finset.sum_congr rfl
      intro root _
      exact (lintegral_map hG (hx root)).symm.trans (by rw [lintegral_indicator_const hU 1, one_mul])
    _ = _ := by
      rw [← Measure.finsetSum_apply,
        map_canonicalStaticFieldTiltedLaw_cut_oneBody_eq_withDensity b v T hw hwM hZ, withDensity_apply _ hU]

set_option maxHeartbeats 1500000 in
/-- Every discarded root can be charged in the original normalized law.
The retained and discarded means add to the full old supply. -/
theorem quarterRetainedRootMean_thin_add_compl
    (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (S : Finset (Child m)) (w : Torus b.side → ℝ)
    (old : QuarterRetainedOldTest b (m := m)) (F : QuarterRetainedExteriorWeight b (m := m))
    (P : (τ σ : Equiv.Perm (Fin b.particles)) → (root : Fin b.particles) →
      Child m → Set (SubperiodFrozenMarkSample b (Frozen root)))
    (hOld : ∀ τ σ root i, i ∈ S → Measurable (old τ σ root i))
    (hF : ∀ τ σ root i, i ∈ S → Measurable (F τ σ root i))
    (hP : ∀ τ σ root i, i ∈ S → MeasurableSet (P τ σ root i)) :
    quarterRetainedRootMean b v T l ht S w
        (fun τ σ root i ↦ (P τ σ root i).indicator (old τ σ root i)) F +
      quarterRetainedRootMean b v T l ht S w
        (fun τ σ root i ↦ (P τ σ root i)ᶜ.indicator (old τ σ root i)) F =
      quarterRetainedRootMean b v T l ht S w old F := by
  unfold quarterRetainedRootMean
  dsimp only
  rw [← mul_add]
  apply congrArg (fun y : ℝ≥0∞ ↦
    (canonicalStaticFieldLoopMeasure b v T w (-1) univ)⁻¹ *
      ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) ^ 2 * y)
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro τ _
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro root _
  apply Finset.sum_congr rfl
  intro i hi
  let E := splitTiltedSubperiodArms b (Frozen root)
  let W (p : CanonicalSubperiodArmArray b) := F τ σ root i (E p).1.1
  let O := old τ σ root i
  let A := P τ σ root i
  let μ := staticProbeSubperiodLiftedBranch b v l ht τ σ w
  let first (p : CanonicalSubperiodArmArray b) := W p * A.indicator O (E p)
  let rejected (p : CanonicalSubperiodArmArray b) := W p * Aᶜ.indicator O (E p)
  have hW : Measurable W := (hF τ σ root i hi).comp (measurable_fst.fst.comp E.measurable)
  have hFirst : Measurable first :=
    hW.mul (((hOld τ σ root i hi).indicator (hP τ σ root i hi)).comp E.measurable)
  change (∫⁻ p, first p ∂μ) + (∫⁻ p, rejected p ∂μ) = ∫⁻ p, W p * O (E p) ∂μ
  rw [← lintegral_add_left hFirst]
  apply lintegral_congr
  intro p
  change W p * A.indicator O (E p) + W p * Aᶜ.indicator O (E p) = _
  by_cases hp : E p ∈ A
  · rw [indicator_of_mem hp, indicator_of_notMem (show E p ∉ Aᶜ from fun h ↦ h hp), mul_zero, add_zero]
  · rw [indicator_of_notMem hp, indicator_of_mem (show E p ∈ Aᶜ from hp), mul_zero, zero_add]

end
end BoseEinstein
