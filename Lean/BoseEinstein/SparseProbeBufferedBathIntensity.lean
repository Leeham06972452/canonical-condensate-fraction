import BoseEinstein.SparseProbeTiltedBathRemoval
import BoseEinstein.SparseProbeFreeBathBuffers
import BoseEinstein.SparseProbeTiltedBathBoundaryBins

/-! # The buffered one-path bound for the actual tilted FK bath -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private def sparseProbeTagSplit (b : Box) {m : ℕ} (hN : m + 1 = b.particles)
    (j : Fin b.particles) : Fin m ⊕ Fin 1 ≃ Fin b.particles :=
  let A := (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin (m + 1)).trans (finCongr hN)
  A.trans (Equiv.swap (A (.inr 0)) j)

private theorem sparseProbeTagSplit_root (b : Box) {m : ℕ} (hN : m + 1 = b.particles)
    (j : Fin b.particles) (i : Fin 1) : sparseProbeTagSplit b hN j (.inr i) = j := by
  have : i = 0 := Subsingleton.elim _ _
  subst i
  exact Equiv.swap_apply_left _ _

/-- The sum of the removed-arc kernels tested against the two free buffers.
The partition normalization is kept outside this kernel. -/
def sparseProbeBufferedBathKernel (b : Box) {m : ℕ} (hN : m + 1 = b.particles)
    (v : Interaction) (T : Temperature) (w : Torus b.side → ℝ) (s δ : ℝ)
    (p : LabelledEndpoints (b.withParticles 1)) : ℝ≥0∞ :=
  ∑ j : Fin b.particles, sparseProbeFreeRightBuffer (b.withParticles 1) δ
    (sparseProbeFreeLeftBuffer (b.withParticles 1) δ
      (sparseProbeTiltedRemovedArcKernel b m (sparseProbeTagSplit b hN j) v w
        (δ + (s + δ)) (T.val⁻¹ - (δ + (s + δ))))) p

theorem measurable_sparseProbeBufferedBathKernel (b : Box) {m : ℕ} (hN : m + 1 = b.particles)
    (v : Interaction) (T : Temperature) {w : Torus b.side → ℝ} (hw : Measurable w) (s δ : ℝ) :
    Measurable (sparseProbeBufferedBathKernel b hN v T w s δ) :=
  Finset.measurable_fun_sum _ fun j _ ↦ measurable_sparseProbeFreeRightBuffer _ _
    (measurable_sparseProbeFreeLeftBuffer _ _ (measurable_sparseProbeTiltedRemovedArcKernel b m
      (sparseProbeTagSplit b hN j) v hw _ _))

set_option maxHeartbeats 1000000 in
private theorem lintegral_sparseProbeTiltedArc_tag_le_buffered (b : Box) {m : ℕ}
    (hN : m + 1 = b.particles) (v : Interaction) (T : Temperature)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (hRest : 0 < T.val⁻¹ - (δ + (s + δ)))
    (j : Fin b.particles) {f : ConfigurationPath 1 b.side → ℝ≥0∞} (hf : Measurable f) :
    let z := (canonicalStaticFieldLoopMeasure b v T w (-1) univ)⁻¹
    let K := sparseProbeTiltedRemovedArcKernel b m (sparseProbeTagSplit b hN j) v w
      (δ + (s + δ)) (T.val⁻¹ - (δ + (s + δ)))
    (∫⁻ ω, f (onePathAt j ω) ∂(freePathLaw b.particles b.side s).withDensity
      (sparseProbeTiltedArcDensity b v T w s (T.val⁻¹ - s))) ≤
    z * ∫⁻ η, f η * sparseProbeFreeRightBuffer (b.withParticles 1) δ
      (sparseProbeFreeLeftBuffer (b.withParticles 1) δ K) (pathEndpoints (b.withParticles 1) η)
      ∂freePathLaw 1 b.side s := by
  intro z K
  let B := b.withParticles 1
  let A (k : ℕ) := configurationSuffix k b.side (splitTime δ (s + δ) hδ (add_pos hs hδ))
  let P (k : ℕ) := configurationPrefix k b.side (splitTime s δ hs hδ)
  let g (ω : ConfigurationPath 1 b.side) := f (P 1 (A 1 ω))
  let e := sparseProbeTagSplit b hN j
  let J (i : Fin 1) := e (.inr i)
  let r := T.val⁻¹ - (δ + (s + δ))
  let t := δ + (s + δ)
  let μ := (freePathLaw b.particles b.side t).withDensity (sparseProbeTiltedArcDensity b v T w t r)
  have hSuffix (k : ℕ) : Measurable (A k) := (configurationSuffix_continuous _ _ _).measurable
  have hPrefix (k : ℕ) : Measurable (P k) := (configurationPrefix_continuous _ _ _).measurable
  have hg : Measurable g := hf.comp ((hPrefix 1).comp (hSuffix 1))
  have hRead : μ.map (P b.particles ∘ A b.particles) =
      (freePathLaw b.particles b.side s).withDensity (sparseProbeTiltedArcDensity b v T w s (T.val⁻¹ - s)) := by
    have hRest' : δ + (δ + r) = T.val⁻¹ - s := by dsimp only [r]; ring
    rw [← Measure.map_map (hPrefix _) (hSuffix _)]
    rw [show μ.map (A b.particles) = _ from map_sparseProbeTiltedArc_suffix b v T hw hC hδ (add_pos hs hδ) hRest,
      map_sparseProbeTiltedArc_prefix b v T hw hC hs hδ (add_pos hδ hRest), hRest']
  have hTag (ω : ConfigurationPath b.particles b.side) : onePathAt j ω = restrictConfigurationPath b J ω := by
    apply ContinuousMap.ext
    intro u
    funext i
    change ω u j = ω u (e (.inr i))
    rw [sparseProbeTagSplit_root]
  have hObs : Measurable (fun ω ↦ f (onePathAt j ω)) := hf.comp (onePathAt_continuous j).measurable
  rw [← hRead, lintegral_map hObs ((hPrefix _).comp (hSuffix _))]
  have hComm (ω : ConfigurationPath b.particles b.side) :
      f (onePathAt j ((P b.particles ∘ A b.particles) ω)) = g (restrictConfigurationPath b J ω) := by
    rw [hTag]
    rfl
  simp_rw [hComm]
  refine (lintegral_sparseProbeTiltedArc_tag_le_removedKernel b m e v T hw hw₀ hC
    (add_pos hδ (add_pos hs hδ)) r hg).trans_eq ?_
  congr 1
  simp only [mul_comm (sparseProbeTiltedRemovedArcKernel b m e v w _ _ _)]
  exact lintegral_sparseProbeFreePath_middle_buffers B hδ hs hδ
    (measurable_sparseProbeTiltedRemovedArcKernel b m e v hw t r) hf

set_option maxHeartbeats 1200000 in
/-- The weighted bath intensity is dominated by the free bin law times the
exact two-buffer multiplier from the full interacting and removed sectors. -/
theorem sparseProbeBathIntensity_le_bufferedKernel (b : Box) {m : ℕ} (hN : m + 1 = b.particles)
    (v : Interaction) (T : Temperature) {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) (hZ : 0 < interactionPartitionFunction b v T)
    (q : ℝ≥0∞) (branch : Bool) (a d : Time)
    (ha₁ : (a : ℝ) < 1) (hd₀ : 0 < (d : ℝ))
    {δ : ℝ} (hδ : 0 < δ) (hRest : 0 < T.val⁻¹ - (δ + (sparseProbeBathBinDuration T a d + δ))) :
    let s := sparseProbeBathBinDuration T a d
    let z := (canonicalStaticFieldLoopMeasure b v T w (-1) univ)⁻¹
    sparseProbeBathIntensity b v T w q branch a d ≤ (q * z) •
      (freePathLaw 1 b.side s).withDensity (fun η ↦ sparseProbeBufferedBathKernel b hN v T w s δ
        (pathEndpoints (b.withParticles 1) η)) := by
  intro s z
  let μ := canonicalStaticFieldTiltedLaw b v T w (-1)
  let B := b.withParticles 1
  let F (p : CanonicalLoopSample b) := configurationPrefix b.particles b.side d
    (configurationSuffix b.particles b.side a (canonicalLoopHalfPath b T branch p))
  have hF : Measurable F := (configurationPrefix_continuous _ _ _).measurable.comp
    ((configurationSuffix_continuous _ _ _).measurable.comp (measurable_canonicalLoopHalfPath b T branch))
  have hBin := map_canonicalStaticFieldTiltedLaw_positiveBin_eq_density b v T hw hC hZ branch a d ha₁ hd₀
  have hs : 0 < s := mul_pos (mul_pos (div_pos (inv_pos.mpr T.property) (by norm_num)) (sub_pos.mpr ha₁)) hd₀
  apply Measure.le_iff.mpr
  intro S hS
  let f : ConfigurationPath 1 b.side → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator hS
  let K (j : Fin b.particles) := sparseProbeFreeRightBuffer B δ
    (sparseProbeFreeLeftBuffer B δ (sparseProbeTiltedRemovedArcKernel b m (sparseProbeTagSplit b hN j) v w
      (δ + (s + δ)) (T.val⁻¹ - (δ + (s + δ)))))
  have hK (j : Fin b.particles) : Measurable (K j) := measurable_sparseProbeFreeRightBuffer B δ
    (measurable_sparseProbeFreeLeftBuffer B δ (measurable_sparseProbeTiltedRemovedArcKernel b m
      (sparseProbeTagSplit b hN j) v hw _ _))
  have hObs (j : Fin b.particles) : Measurable (fun p ↦ f (sparseProbeBathBin b T branch a d j p)) :=
    hf.comp (measurable_sparseProbeBathBin b T branch a d j)
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS]
  change (∫⁻ η, f η ∂sparseProbeBathIntensity b v T w q branch a d) ≤
    ∫⁻ η, f η ∂(q * z) • (freePathLaw 1 b.side s).withDensity
      (fun η ↦ sparseProbeBufferedBathKernel b hN v T w s δ (pathEndpoints B η))
  rw [lintegral_sparseProbeBathIntensity b v T w q branch a d hf,
    lintegral_finsetSum _ (fun j _ ↦ hObs j), lintegral_smul_measure]
  have hDensity : Measurable (fun η ↦ sparseProbeBufferedBathKernel b hN v T w s δ (pathEndpoints B η)) :=
    (measurable_sparseProbeBufferedBathKernel b hN v T hw s δ).comp (measurable_pathEndpoints B)
  rw [lintegral_withDensity_eq_lintegral_mul _ hDensity hf]
  simp only [smul_eq_mul, sparseProbeBufferedBathKernel, Pi.mul_apply, Finset.sum_mul]
  change q * (∑ j, ∫⁻ p, f (sparseProbeBathBin b T branch a d j p) ∂μ) ≤
    (q * z) * ∫⁻ η, (∑ j, K j (pathEndpoints B η) * f η) ∂freePathLaw 1 b.side s
  have hTerm (j : Fin b.particles) : Measurable (fun η ↦ K j (pathEndpoints B η) * f η) :=
    ((hK j).comp (measurable_pathEndpoints B)).mul hf
  rw [lintegral_finsetSum _ (fun j _ ↦ hTerm j), mul_assoc]
  apply mul_le_mul' le_rfl
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hTest : Measurable (fun ω ↦ f (onePathAt j ω)) := hf.comp (onePathAt_continuous j).measurable
  change (∫⁻ p, f (onePathAt j (F p)) ∂μ) ≤ _
  rw [← lintegral_map hTest hF, hBin]
  simpa only [mul_comm (f _)] using
    lintegral_sparseProbeTiltedArc_tag_le_buffered b hN v T hw hw₀ hC hs hδ hRest j hf

end
end BoseEinstein
