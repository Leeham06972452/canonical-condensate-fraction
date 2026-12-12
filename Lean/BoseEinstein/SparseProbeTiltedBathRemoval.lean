import BoseEinstein.SparseProbeTiltedBathArcSplit
import BoseEinstein.StaticProbeSubperiodFieldFactors
import OAI.Analysis.HardSphere.Geometry.JoinConfiguration

/-! # Removing a tagged path from an arc in the tilted FK bath -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private measurable_staticInteractionWeight measurable_wholePeriodInteractingFieldKernel
  from BoseEinstein.SparseFieldTiltedStationarity
open private wholePeriodFieldWeight_le_one_of_nonneg from BoseEinstein.StaticProbeSubperiodFieldFactors

noncomputable section

/-- Join the bath and marked endpoints in the physical sector labels. -/
def sparseProbeJoinedEndpoint (b : Box) (m : ℕ) (e : Fin m ⊕ Fin 1 ≃ Fin b.particles)
    (X : Configuration (b.withParticles m)) (Y : Configuration (b.withParticles 1)) : Configuration b :=
  (splitCycleConfiguration b e).symm (X, Y)

/-- The open bath kernel after removing the tagged trajectory on the
observed arc. The full sector propagates on the complementary arc. -/
def sparseProbeTiltedRemovedArcKernel (b : Box) (m : ℕ) (e : Fin m ⊕ Fin 1 ≃ Fin b.particles)
    (v : Interaction) (w : Torus b.side → ℝ) (t h : ℝ)
    (p : LabelledEndpoints (b.withParticles 1)) : ℝ≥0∞ :=
  ∫⁻ q, wholePeriodInteractingFieldKernel (b.withParticles m) v t w q *
    sparseProbeTiltedClosingKernel b v w h
      (sparseProbeJoinedEndpoint b m e q.1 p.1, sparseProbeJoinedEndpoint b m e q.2 p.2)
    ∂EndpointVolume (b.withParticles m)

theorem measurable_sparseProbeTiltedRemovedArcKernel (b : Box) (m : ℕ)
    (e : Fin m ⊕ Fin 1 ≃ Fin b.particles) (v : Interaction)
    {w : Torus b.side → ℝ} (hw : Measurable w) (t h : ℝ) :
    Measurable (sparseProbeTiltedRemovedArcKernel b m e v w t h) := by
  let J := splitCycleConfiguration b e
  have hA := measurable_wholePeriodInteractingFieldKernel (b.withParticles m) v hw t
  have hB := measurable_sparseProbeTiltedClosingKernel b v hw h
  exact ((hA.comp measurable_snd).mul (hB.comp
    ((J.symm.measurable.comp (measurable_snd.fst.prodMk measurable_fst.fst)).prodMk
      (J.symm.measurable.comp (measurable_snd.snd.prodMk measurable_fst.snd))))).lintegral_prod_right'

private theorem sparseProbeJoinedEndpoint_apply (b : Box) (m : ℕ) (e : Fin m ⊕ Fin 1 ≃ Fin b.particles)
    (X : Configuration (b.withParticles m)) (Y : Configuration (b.withParticles 1)) (i : Fin b.particles) :
    sparseProbeJoinedEndpoint b m e X Y i = Sum.elim X Y (e.symm i) := by
  obtain ⟨j, rfl⟩ := e.surjective i
  have h := (splitCycleConfiguration b e).apply_symm_apply (X, Y)
  cases j with
  | inl j => simpa only [sparseProbeJoinedEndpoint, Equiv.symm_apply_apply, Sum.elim_inl,
      splitCycleConfiguration_fst, restrictConfiguration, Function.comp_apply] using congrFun (congrArg Prod.fst h) j
  | inr j => simpa only [sparseProbeJoinedEndpoint, Equiv.symm_apply_apply, Sum.elim_inr,
      splitCycleConfiguration_snd, restrictConfiguration, Function.comp_apply] using congrFun (congrArg Prod.snd h) j

private theorem measurePreserving_castConfigurationPath (L : SideLength) (t : ℝ) {m n : ℕ}
    (he : m = n) : MeasurePreserving (fun ω : ConfigurationPath m L ↦
      (he ▸ ω : ConfigurationPath n L)) (freePathLaw m L t) (freePathLaw n L t) := by
  subst n
  exact MeasurePreserving.id _

private theorem castConfigurationPath_apply (L : SideLength) {m n : ℕ} (he : m = n)
    (ω : ConfigurationPath m L) (s : Time) (j : Fin n) :
    (he ▸ ω : ConfigurationPath n L) s j = ω s (Fin.cast he.symm j) := by
  subst n
  rfl

set_option maxHeartbeats 1400000 in
/-- Removing all interactions and the nonnegative field incident to the
tagged trajectory gives an unconditional free path with a physical
open-bath density at its two pins. -/
theorem lintegral_sparseProbeTiltedArc_tag_le_removedKernel
    (b : Box) (m : ℕ) (e : Fin m ⊕ Fin 1 ≃ Fin b.particles) (v : Interaction) (T : Temperature)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) (h : ℝ) {f : ConfigurationPath 1 b.side → ℝ≥0∞} (hf : Measurable f) :
    let J := fun j : Fin 1 ↦ e (.inr j)
    let z := (canonicalStaticFieldLoopMeasure b v T w (-1) univ)⁻¹
    (∫⁻ ω, f (restrictConfigurationPath b J ω) ∂(freePathLaw b.particles b.side t).withDensity
      (sparseProbeTiltedArcDensity b v T w t h)) ≤
      z * ∫⁻ η, sparseProbeTiltedRemovedArcKernel b m e v w t h (pathEndpoints (b.withParticles 1) η) * f η
        ∂freePathLaw 1 b.side t := by
  intro J z
  let A := b.withParticles m
  let B := b.withParticles (m + 1)
  let C₁ := b.withParticles 1
  let I (i : Fin m) := e (.inl i)
  let ρ : Fin B.particles ≃ Fin b.particles := (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin (m + 1)).symm.trans e
  have hn : m + 1 = b.particles := by simpa using Fintype.card_congr e
  let σ : Equiv.Perm (Fin b.particles) := (Fin.castOrderIso hn).toEquiv.symm.trans ρ
  let μ := freePathLaw m b.side t
  let ν := freePathLaw 1 b.side t
  let μb := freePathLaw b.particles b.side t
  let W := staticInteractionWeight A v w t
  let K := sparseProbeTiltedClosingKernel b v w h
  let g (ω : ConfigurationPath b.particles b.side) := f (restrictConfigurationPath b J ω)
  let V (ω : ConfigurationPath b.particles b.side) := W (restrictConfigurationPath b I ω) * K (pathEndpoints b ω) * g ω
  have hW := measurable_staticInteractionWeight A v hw t
  have hK := measurable_sparseProbeTiltedClosingKernel b v hw h
  have hg : Measurable g := hf.comp (continuous_restrictConfigurationPath b J).measurable
  have hV : Measurable V := (((hW.comp (continuous_restrictConfigurationPath b I).measurable).mul
    (hK.comp (measurable_pathEndpoints b))).mul hg)
  let F (p : ConfigurationPath m b.side × ConfigurationPath 1 b.side) : ConfigurationPath b.particles b.side :=
    relabelPath b σ.symm (hn ▸ joinConfigurationPath m 1 b.side p)
  have hF : MeasurePreserving F (μ.prod ν) μb := by
    have hJoin := joinConfigurationPath_preserving m 1 b.side t
    exact (freePathLaw_relabel_preserving b σ.symm t).comp
      ((measurePreserving_castConfigurationPath b.side t hn).comp hJoin)
  have hFApply (p : ConfigurationPath m b.side × ConfigurationPath 1 b.side) (s : Time) :
      F p s = sparseProbeJoinedEndpoint b m e (p.1 s) (p.2 s) := by
    funext i
    rw [sparseProbeJoinedEndpoint_apply]
    simp only [F, relabelPath_apply, relabelConfiguration_apply, castConfigurationPath_apply]
    have he : Fin.cast hn.symm (σ.symm i) = finSumFinEquiv (e.symm i) := by
      change Fin.cast hn.symm (Fin.cast hn (finSumFinEquiv (e.symm i))) = _
      exact Fin.ext rfl
    rw [he]
    cases e.symm i with
    | inl j =>
      change Fin.addCases (p.1 s) (p.2 s) (Fin.castAdd 1 j) = p.1 s j
      exact Fin.addCases_left j
    | inr j =>
      change Fin.addCases (p.1 s) (p.2 s) (Fin.natAdd m j) = p.2 s j
      exact Fin.addCases_right j
  have hI (p : ConfigurationPath m b.side × ConfigurationPath 1 b.side) :
      restrictConfigurationPath b I (F p) = p.1 := by
    apply ContinuousMap.ext
    intro s
    funext i
    change F p s (e (.inl i)) = _
    rw [hFApply, sparseProbeJoinedEndpoint_apply, Equiv.symm_apply_apply]
    rfl
  have hJ (p : ConfigurationPath m b.side × ConfigurationPath 1 b.side) :
      restrictConfigurationPath b J (F p) = p.2 := by
    apply ContinuousMap.ext
    intro s
    funext i
    change F p s (e (.inr i)) = _
    rw [hFApply, sparseProbeJoinedEndpoint_apply, Equiv.symm_apply_apply]
    rfl
  change (∫⁻ ω, g ω ∂μb.withDensity (sparseProbeTiltedArcDensity b v T w t h)) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_sparseProbeTiltedArcDensity b v T hw t h) hg]
  calc
    _ ≤ ∫⁻ ω, z * V ω ∂μb := by
      apply lintegral_mono
      intro ω
      have hDrop := wholePeriod_interactionFieldWeight_le_split b v ht.le e hw hC ω
      change staticInteractionWeight b v w t ω ≤ W (restrictConfigurationPath b I ω) *
        wholePeriodFieldWeight C₁ t w (restrictConfigurationPath b J ω) at hDrop
      have hLe := hDrop.trans (mul_le_of_le_one_right' (wholePeriodFieldWeight_le_one_of_nonneg C₁ ht.le hw₀ _))
      change (z * staticInteractionWeight b v w t ω * K (pathEndpoints b ω)) * g ω ≤ z * V ω
      exact (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hLe) le_rfl) le_rfl).trans_eq (by dsimp only [V]; ac_rfl)
    _ = z * ∫⁻ p, V (F p) ∂μ.prod ν := by
      rw [lintegral_const_mul _ hV, hF.lintegral_comp hV]
    _ = _ := by
      congr 1
      have hVF : Measurable (fun p ↦ V (F p)) := hV.comp hF.measurable
      rw [lintegral_prod_symm' _ hVF]
      apply lintegral_congr
      intro η
      let H (p : LabelledEndpoints A) := K (sparseProbeJoinedEndpoint b m e p.1 (η 0),
        sparseProbeJoinedEndpoint b m e p.2 (η 1))
      have hJoin := (splitCycleConfiguration b e).symm.measurable
      have hH : Measurable H := hK.comp ((hJoin.comp (measurable_fst.prodMk measurable_const)).prodMk
        (hJoin.comp (measurable_snd.prodMk measurable_const)))
      have hWeight : Measurable (fun ω ↦ W ω * H (pathEndpoints A ω)) :=
        hW.mul (hH.comp (measurable_pathEndpoints A))
      have hExact (ω : ConfigurationPath m b.side) : V (F (ω, η)) =
          (W ω * H (pathEndpoints A ω)) * f η := by
        unfold V g H pathEndpoints
        rw [hI, hJ, hFApply, hFApply]
      simp_rw [hExact]
      rw [lintegral_mul_const _ hWeight, lintegral_freePath_weightedEndpoints A ht hW hH]
      rfl

end
end BoseEinstein
