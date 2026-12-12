import BoseEinstein.CanonicalSubperiodTerminalPhysicalSiteTests
import BoseEinstein.CanonicalMarkedEndpointSeparationMesh
import BoseEinstein.CanonicalVacancyHalves

/-! # The three physical cut positions in the canonical subperiod law -/

namespace BoseEinstein

open MeasureTheory Set Filter GoodSiteRouting OpenArmSubperiodFreezeData
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private map_canonicalSubperiodLiftedBranchMeasure from BoseEinstein.OpenArmCanonicalSubperiodFreezeLoss

noncomputable section

private def subperiodOuterPhaseConfiguration (b : Box) (phase : Fin 3)
    (p : SubperiodOuterRecord b) : Configuration b :=
  if phase = 0 then p.2.1.1 else if phase = 1 then p.1.2 else p.2.2.1

/-- Each cut reads exactly one position per particle in its original
phase labels. The center phase excludes the unused second mark IDs. -/
def canonicalSubperiodPhaseConfiguration (b : Box) (phase : Fin 3)
    (p : CanonicalSubperiodArmArray b) : Configuration b :=
  subperiodOuterPhaseConfiguration b phase p.1

theorem measurable_canonicalSubperiodPhaseConfiguration (b : Box) (phase : Fin 3) :
    Measurable (canonicalSubperiodPhaseConfiguration b phase) := by
  fin_cases phase
  · exact measurable_fst.snd.fst.fst
  · exact measurable_fst.fst.snd
  · exact measurable_fst.snd.snd.fst

/-- The two anchors use the interior split time in their own half,
whereas the shared middle vertex is an endpoint of either half. -/
def canonicalSubperiodPhaseTime {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (phase : Fin 3) : Time :=
  if phase = 1 then 1 else subperiodCutTime l r hl hr

private def subperiodCanonicalPhaseRead (b : Box) (T : Temperature) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (phase : Fin 3) (p : CanonicalLoopSample b) : Configuration b :=
  if phase = 1 then p.2.1.2 else
    canonicalLoopHalfPath b T (decide (phase = 2)) p (canonicalSubperiodPhaseTime hl hr phase)

private theorem measurable_subperiodCanonicalPhaseRead (b : Box) (T : Temperature) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (phase : Fin 3) :
    Measurable (subperiodCanonicalPhaseRead b T hl hr phase) := by
  unfold subperiodCanonicalPhaseRead
  split_ifs
  · exact measurable_snd.fst.snd
  · exact (continuous_eval_const (canonicalSubperiodPhaseTime hl hr phase)).measurable.comp
      (measurable_canonicalLoopHalfPath b T (decide (phase = 2)))

private theorem fixedTwoCut_phaseRead_mem (b : Box) (T : Temperature) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2)
    (τ σ : Equiv.Perm (Fin b.particles)) (phase : Fin 3) (p : LoopPathSample b)
    (U : Set (Configuration b))
    (hRel : ∀ π : Equiv.Perm (Fin b.particles), ∀ x, relabelConfiguration b π x ∈ U ↔ x ∈ U) :
    subperiodOuterPhaseConfiguration b phase
        (fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ (subperiodCanonicalAssignment τ σ) p).1 ∈ U ↔
      subperiodCanonicalPhaseRead b T hl hr phase (τ.symm * σ, loopSampleRelabelSecondCut b τ p) ∈ U := by
  fin_cases phase
  · change (fixedTwoCutBranchPaths b (l + r) τ σ p).1 (subperiodCutTime l r hl hr) ∈ U ↔ _
    rw [ht]
    rfl
  · change p.1.2 ∈ U ↔ relabelConfiguration b τ p.1.2 ∈ U
    exact (hRel τ p.1.2).symm
  · change (fixedTwoCutBranchPaths b (l + r) τ σ p).2 (subperiodCutTime l r hl hr) ∈ U ↔ _
    rw [ht]
    rfl

/-- A measurable relabeling-invariant event at any of the three active
cuts has its physical half-path marginal under the normalized lifted law.
The original closed mark labels can differ by the canonical permutation. -/
theorem measure_canonicalSubperiodLiftedMeasure_phaseConfiguration (b : Box) (v : Interaction)
    (T : Temperature) {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2)
    (phase : Fin 3) (U : Set (Configuration b)) (hU : MeasurableSet U)
    (hRel : ∀ π : Equiv.Perm (Fin b.particles), ∀ x, relabelConfiguration b π x ∈ U ↔ x ∈ U) :
    canonicalSubperiodLiftedMeasure b v T l hr (canonicalSubperiodPhaseConfiguration b phase ⁻¹' U) =
      canonicalHalfPathMeasure b v T ((fun ω ↦ ω (canonicalSubperiodPhaseTime hl hr phase)) ⁻¹' U) := by
  let read := subperiodCanonicalPhaseRead b T hl hr phase
  let cut := canonicalSubperiodPhaseConfiguration b phase
  let μ := canonicalLoopMeasure b v T
  let N := canonicalSubperiodLiftedNormalization b v T
  have hRead : Measurable read := measurable_subperiodCanonicalPhaseRead b T hl hr phase
  have hOut : Measurable (subperiodOuterPhaseConfiguration b phase) := by
    fin_cases phase
    · exact measurable_snd.fst.fst
    · exact measurable_fst.snd
    · exact measurable_snd.snd.fst
  let f (τ σ : Equiv.Perm (Fin b.particles)) (p : LoopPathSample b) :=
    (τ.symm * σ, loopSampleRelabelSecondCut b τ p)
  have hf (τ σ : Equiv.Perm (Fin b.particles)) : Measurable (f τ σ) :=
    measurable_const.prodMk (loopSampleRelabelSecondCut b τ).measurable
  have hBranch (τ σ : Equiv.Perm (Fin b.particles)) :
      canonicalSubperiodLiftedBranchMeasure b v l hr τ σ (cut ⁻¹' U) =
        ((fixedTwoCutLoopMeasure b v (l + r) τ σ).map (f τ σ)) (read ⁻¹' U) := by
    let out : SubperiodOuterRecord b × ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side) → Configuration b :=
      subperiodOuterPhaseConfiguration b phase ∘ Prod.fst
    have hout : Measurable out := hOut.comp measurable_fst
    let project : CanonicalSubperiodArmArray b →
        SubperiodOuterRecord b × ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side) :=
      Prod.map id (openArmProjectTaggedArmArray b.side r)
    have hp : Measurable project := measurable_id.prodMap (measurable_openArmProjectTaggedArmArray b.side r)
    change canonicalSubperiodLiftedBranchMeasure b v l hr τ σ (project ⁻¹' (out ⁻¹' U)) = _
    rw [← Measure.map_apply hp (hout hU), map_canonicalSubperiodLiftedBranchMeasure b v hl hr τ σ]
    rw [Measure.map_apply (measurable_fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ _) (hout hU),
      Measure.map_apply (hf τ σ) (hRead hU)]
    congr 1
    ext p
    exact fixedTwoCut_phaseRead_mem b T hl hr ht τ σ phase p U hRel
  have hCut : canonicalSubperiodLiftedMeasure b v T l hr (cut ⁻¹' U) = μ (read ⁻¹' U) := by
    have hCanonical := canonicalLoopMeasure_eq_twoCutSum b v T
    simp only at hCanonical
    rw [← ht] at hCanonical
    change _ = canonicalLoopMeasure b v T (read ⁻¹' U)
    rw [hCanonical, canonicalSubperiodLiftedMeasure]
    simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply, hBranch, f,
      canonicalSubperiodLiftedNormalization, pow_two, mul_assoc]
  have hPath := measurePreserving_canonicalLoopHalfPath b v T (decide (phase = 2))
  let eval (ω : ConfigurationPath b.particles b.side) := ω (canonicalSubperiodPhaseTime hl hr phase)
  have heval : Measurable eval := (continuous_eval_const _).measurable
  rw [hCut, ← hPath.measure_preimage (heval hU).nullMeasurableSet]
  by_cases h : phase = 1
  · subst phase
    have ha := canonicalLoopHalfPath_endpoints_ae b v T false
    apply measure_congr
    filter_upwards [ha] with p hp
    have he : canonicalLoopHalfPath b T false p 1 = p.2.1.2 := congrArg Prod.snd hp
    change (p.2.1.2 ∈ U) = (canonicalLoopHalfPath b T false p 1 ∈ U)
    rw [he]
  · have heq : read = eval ∘ canonicalLoopHalfPath b T (decide (phase = 2)) := by
      funext p
      simp only [read, subperiodCanonicalPhaseRead, h, ite_false, eval, Function.comp_apply]
    rw [heq]
    rfl

end
end BoseEinstein
