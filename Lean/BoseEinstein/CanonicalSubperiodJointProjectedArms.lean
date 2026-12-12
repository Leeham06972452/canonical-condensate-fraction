import BoseEinstein.OpenArmCanonicalSubperiodProjectedDiameter

/-! # The jointly named projected arms at a single canonical cut -/
namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private lintegral_canonicalLoopMeasure_eq_twoCut_average singletonPartPath subperiodSingleSeg_comm
  from BoseEinstein.OpenArmCanonicalSubperiodProjectedDiameter
open private map_canonicalSubperiodLiftedBranchMeasure from BoseEinstein.OpenArmCanonicalSubperiodFreezeLoss

noncomputable section

set_option synthInstance.maxSize 512

variable (b : Box) (v : Interaction) (T : Temperature)

local notation "Label" => Fin b.particles
local notation "Arm" => Label × Fin 2
local notation "Path" => ConfigurationPath 1 b.side
local notation "Lift" => CanonicalSubperiodArmArray b
local notation "Perm" => Equiv.Perm Label

/-- The two terminal suffixes in the canonical loop, indexed by the
common physical mark at their end. The second half's path labels are
recovered using the closing permutation. -/
def canonicalLoopTerminalArmArray (t : ℝ) (u : Time) (p : CanonicalLoopSample b) : Arm → Path :=
  fun j ↦
    let γ := subperiodHalfAt (singletonBathBranches b t p) j.2
    let i := if j.2 = 0 then j.1 else p.1.symm j.1
    (singletonPartPath γ i).comp (suffixTime u)

theorem measurable_canonicalLoopTerminalArmArray (t : ℝ) (u : Time) :
    Measurable (canonicalLoopTerminalArmArray b t u) := by
  apply Measurable.of_eval
  intro j
  apply measurable_from_prod_countable_right
  intro π
  let i := if j.2 = 0 then j.1 else π.symm j.1
  exact (measurable_subperiodCutPaths ⟨1, b.side⟩ u).snd.snd.comp
    ((continuous_restrictConfigurationPath b (fun _ : Fin 1 ↦ i)).measurable.comp
      (((measurable_subperiodHalfAt j.2).comp (measurable_singletonBathBranches b t)).comp
        (measurable_const.prodMk measurable_id)))

set_option maxHeartbeats 1200000 in
/-- The four fixed-cut pieces project to the actual canonical loop at
the same physical marked cut. The common name change is simultaneous
on both arms of each pair. -/
theorem fixedTwoCutSubperiodPinnedArmArray_eq_loopTerminalArmArray {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (τ σ : Perm) (p : LoopPathSample b) :
    (fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ (subperiodCanonicalAssignment τ σ) p).2 =
      canonicalLoopTerminalArmArray b (l + r) (subperiodCutTime l r hl hr)
        (τ.symm * σ, loopSampleRelabelSecondCut b τ p) ∘ (fun j : Arm ↦ (τ.symm j.1, j.2)) := by
  funext j
  obtain ⟨i, d⟩ := j
  let u := subperiodCutTime l r hl hr
  let γ := fixedTwoCutBranchPaths b (l + r) τ σ p
  have hRead :
      (fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ (subperiodCanonicalAssignment τ σ) p).2 (i, d) =
        (singletonPartPath (subperiodHalfAt γ d) ((subperiodCanonicalAssignment τ σ d).symm i)).comp
          (suffixTime u) := by
    fin_cases d <;> exact subperiodSingleSeg_comm b (suffixTime u) _ _
  rw [hRead]
  change (singletonPartPath (subperiodHalfAt γ d) ((subperiodCanonicalAssignment τ σ d).symm i)).comp
      (suffixTime u) =
    (singletonPartPath (subperiodHalfAt γ d) (if d = 0 then τ.symm i else (τ.symm * σ).symm (τ.symm i))).comp
      (suffixTime u)
  fin_cases d
  · rfl
  · congr 2
    change σ.symm i = (τ.symm * σ).symm (τ.symm i)
    simp [Equiv.Perm.mul_def]

set_option maxHeartbeats 1500000 in
/-- Every measurable observable of the two jointly named projected arms
which is invariant under simultaneous renaming has the same integral
under the actual lifted law and its original canonical loop readout. -/
theorem lintegral_canonicalSubperiodLiftedMeasure_jointProjectedArms {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2) {f : (Arm → Path) → ℝ≥0∞} (hf : Measurable f)
    (hNames : ∀ (ρ : Perm) (g : Arm → Path), f (g ∘ fun j ↦ (ρ j.1, j.2)) = f g) :
    (∫⁻ p : Lift, f (openArmProjectTaggedArmArray b.side r p.2) ∂canonicalSubperiodLiftedMeasure b v T l hr) =
      ∫⁻ p, f (canonicalLoopTerminalArmArray b (T.val⁻¹ / 2) (subperiodCutTime l r hl hr) p)
        ∂canonicalLoopMeasure b v T := by
  let project : Lift → SubperiodOuterRecord b × (Arm → Path) :=
    Prod.map id (openArmProjectTaggedArmArray b.side r)
  let w (p : CanonicalLoopSample b) := f (canonicalLoopTerminalArmArray b (T.val⁻¹ / 2) (subperiodCutTime l r hl hr) p)
  have hw : Measurable w := hf.comp (measurable_canonicalLoopTerminalArmArray b _ _)
  have hp : Measurable project := measurable_id.prodMap (measurable_openArmProjectTaggedArmArray b.side r)
  have hBranch (τ σ : Perm) :
      (∫⁻ p : Lift, f (openArmProjectTaggedArmArray b.side r p.2)
        ∂canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) =
        ∫⁻ p, w (τ.symm * σ, loopSampleRelabelSecondCut b τ p) ∂fixedTwoCutLoopMeasure b v (l + r) τ σ := by
    change (∫⁻ p, (f ∘ Prod.snd) (project p) ∂canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) = _
    rw [← lintegral_map (hf.comp measurable_snd) hp,
      show (canonicalSubperiodLiftedBranchMeasure b v l hr τ σ).map project = _ from
        map_canonicalSubperiodLiftedBranchMeasure b v hl hr τ σ,
      lintegral_map (hf.comp measurable_snd) (measurable_fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ
        (subperiodCanonicalAssignment τ σ))]
    apply lintegral_congr
    intro p
    change f (fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ (subperiodCanonicalAssignment τ σ) p).2 = _
    rw [fixedTwoCutSubperiodPinnedArmArray_eq_loopTerminalArmArray, hNames]
    dsimp only [w]
    rw [ht]
  rw [canonicalSubperiodLiftedMeasure, lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure]
  simp_rw [lintegral_finsetSum_measure, hBranch]
  exact (lintegral_canonicalLoopMeasure_eq_twoCut_average b v T hw ht).symm

end
end BoseEinstein

