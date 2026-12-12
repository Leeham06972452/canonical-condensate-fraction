import BoseEinstein.OpenArmLiftedDiameterProjection
import BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss
import BoseEinstein.HardSphereFactorialDomination
import BoseEinstein.HalfPeriodBranchSwap
import Mathlib.Logic.Equiv.Embedding

/-! # Canonical half-path domination of the actual lifted diameter loss -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OpenArmSubperiodFreezeData
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private map_canonicalSubperiodLiftedBranchMeasure from BoseEinstein.OpenArmCanonicalSubperiodFreezeLoss
open private canonicalSubperiodDiameterLoss_le_armCount subperiodDiameterEvent from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss

noncomputable section

set_option synthInstance.maxSize 512

variable (b : Box) (v : Interaction) (T : Temperature)

local notation "I" => Fin b.particles
local notation "J" => I × Fin 2
local notation "P" => Equiv.Perm I
local notation "X" => Torus b.side
local notation "Lift" => CanonicalSubperiodArmArray b
local notation "Path" => ConfigurationPath 1 b.side

private def singletonPartPath {b : Box} (γ : ConfigurationPath b.particles b.side) (i : Fin b.particles) :
    ConfigurationPath 1 b.side := restrictConfigurationPath b (fun _ ↦ i) γ

/-- A terminal subperiod test on an entire singleton half-path. -/
def terminalSubperiodProjectedDiameterEvent (L : SideLength) (u : Time) (R : ℝ) (Q : Set (Torus L)) :
    Set (ConfigurationPath 1 L) :=
  {γ | γ 1 0 ∈ Q ∧ γ.comp (suffixTime u) ∈ openArmProjectedDiameterFail L R}

theorem measurableSet_terminalSubperiodProjectedDiameterEvent (L : SideLength) (u : Time) (R : ℝ)
    {Q : Set (Torus L)} (hQ : MeasurableSet Q) : MeasurableSet (terminalSubperiodProjectedDiameterEvent L u R Q) := by
  have hg : Measurable (fun γ : ConfigurationPath 1 L ↦ γ.comp (suffixTime u)) :=
    (measurable_subperiodCutPaths ⟨1, L⟩ u).snd.snd
  have hEnd : Continuous (fun γ : ConfigurationPath 1 L ↦ γ 1 0) :=
    (continuous_apply (0 : Fin 1)).comp (continuous_eval_const (1 : Time))
  exact (hEnd.measurable hQ).inter (hg (measurableSet_openArmProjectedDiameterFail L R))

private theorem map_canonicalLoopMeasure_halfTrajectory (s : Fin 2) :
    (canonicalLoopMeasure b v T).map (fun p ↦ subperiodHalfAt (singletonBathBranches b (T.val⁻¹ / 2) p) s) =
      canonicalHalfPathMeasure b v T := by
  let B := bridgeTrajectory b (T.val⁻¹ / 2) ∘ branchToBridgeSample b
  have hB : Measurable B := (continuous_bridgeTrajectory b _).measurable.comp (measurable_branchToBridgeSample b)
  have h1 : (canonicalLoopMeasure b v T).map (B ∘ firstBranch b) = canonicalHalfPathMeasure b v T := by
    rw [canonicalHalfPathMeasure, canonicalHalfMeasure, Measure.map_map (continuous_bridgeTrajectory b _).measurable
      ((measurable_branchToBridgeSample b).comp (measurable_firstBranch b))]
    rfl
  fin_cases s
  · exact h1
  · change (canonicalLoopMeasure b v T).map (B ∘ secondBranch b) = _
    have h2 : Measurable (secondBranch b) := (measurable_firstBranch b).comp (measurable_swapCanonicalLoopBranches b)
    rw [← Measure.map_map hB h2, map_canonicalLoopMeasure_secondBranch, Measure.map_map hB (measurable_firstBranch b)]
    exact h1

private theorem lintegral_canonicalLoopMeasure_eq_twoCut_average {f : CanonicalLoopSample b → ℝ≥0∞}
    (hf : Measurable f) {l r : ℝ} (ht : l + r = T.val⁻¹ / 2) :
    (∫⁻ p, f p ∂canonicalLoopMeasure b v T) = canonicalSubperiodLiftedNormalization b v T *
      ∑ τ : P, ∑ σ : P, ∫⁻ p, f (τ.symm * σ, loopSampleRelabelSecondCut b τ p) ∂fixedTwoCutLoopMeasure b v (l + r) τ σ := by
  let M (τ σ : P) := (fixedTwoCutLoopMeasure b v (l + r) τ σ).map (fun p ↦ (τ.symm * σ, loopSampleRelabelSecondCut b τ p))
  let N := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
  let Z := (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹
  have hLaw : canonicalLoopMeasure b v T = Z • N • N • ∑ τ : P, ∑ σ : P, M τ σ := by
    unfold M
    rw [ht]
    exact canonicalLoopMeasure_eq_twoCutSum b v T
  rw [hLaw, lintegral_smul_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [smul_eq_mul, canonicalSubperiodLiftedNormalization, pow_two, N, Z, mul_assoc]
  apply congrArg ((ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ * ·)
  apply congrArg ((ENNReal.ofReal (↑b.particles.factorial : ℝ)⁻¹) * ·)
  apply congrArg ((ENNReal.ofReal (↑b.particles.factorial : ℝ)⁻¹) * ·)
  apply Finset.sum_congr rfl
  intro τ _
  rw [lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro σ _
  exact lintegral_map hf (measurable_const.prodMk (loopSampleRelabelSecondCut b τ).measurable)

private theorem subperiodSingleSeg_comm (q : C(Time, Time)) (γ : ConfigurationPath b.particles b.side) (i : I) :
    openArmSingletonPathEquiv b (γ.comp q) i = (singletonPartPath γ i).comp q := by
  ext s j
  rfl

set_option maxHeartbeats 1000000 in
/-- Integrating any observable of a projected arm and summing over the
original marks gives exactly two copies of the corresponding canonical
singleton factorial moment of the terminal suffix of a half-path. -/
theorem lintegral_canonicalSubperiodLiftedMeasure_projectedArmSum {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2) {f : Path → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p : Lift, ∑ j : J, f (openArmPinnedSamplePath b.side r (p.2 j).2) ∂canonicalSubperiodLiftedMeasure b v T l hr) =
      2 * ∫⁻ γ, f (γ.comp (suffixTime (subperiodCutTime l r hl hr))) ∂canonicalHalfFactorialPathMeasure b v T 1 := by
  let assign : P → P → Fin 2 → P := subperiodCanonicalAssignment
  let u := subperiodCutTime l r hl hr
  let g (γ : Path) := f (γ.comp (suffixTime u))
  have hg : Measurable g := hf.comp (measurable_subperiodCutPaths ⟨1, b.side⟩ u).snd.snd
  let F (γ : ConfigurationPath b.particles b.side) := ∑ i : I, g (singletonPartPath γ i)
  have hF : Measurable F := Finset.measurable_fun_sum _ fun i _ ↦ hg.comp
    (continuous_restrictConfigurationPath b (fun _ : Fin 1 ↦ i)).measurable
  let w (p : CanonicalLoopSample b) := ∑ s : Fin 2, F (subperiodHalfAt (singletonBathBranches b (T.val⁻¹ / 2) p) s)
  have hw : Measurable w := Finset.measurable_fun_sum _ fun d _ ↦ hF.comp
    ((measurable_subperiodHalfAt d).comp (measurable_singletonBathBranches b _))
  have hBranch (τ σ : P) :
      (∫⁻ p : Lift, ∑ j : J, f (openArmPinnedSamplePath b.side r (p.2 j).2)
        ∂canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) =
        ∫⁻ p, w (τ.symm * σ, loopSampleRelabelSecondCut b τ p) ∂fixedTwoCutLoopMeasure b v (l + r) τ σ := by
    let h (p : SubperiodOuterRecord b × (J → Path)) := ∑ j : J, f (p.2 j)
    let project : Lift → SubperiodOuterRecord b × (J → Path) :=
      Prod.map id (openArmProjectTaggedArmArray b.side r)
    have hh : Measurable h := Finset.measurable_fun_sum _ fun j _ ↦ hf.comp ((measurable_pi_apply j).comp measurable_snd)
    have hp : Measurable project := measurable_id.prodMap (measurable_openArmProjectTaggedArmArray b.side r)
    change (∫⁻ p, h (project p) ∂canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) = _
    rw [← lintegral_map hh hp, show (canonicalSubperiodLiftedBranchMeasure b v l hr τ σ).map project = _ from
      map_canonicalSubperiodLiftedBranchMeasure b v hl hr τ σ,
      lintegral_map hh (measurable_fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ (assign τ σ))]
    apply lintegral_congr
    intro p
    let γ := fixedTwoCutBranchPaths b (l + r) τ σ p
    have hRead (s : Fin 2) (i : I) :
        (fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ (assign τ σ) p).2 (i, s) =
          (singletonPartPath (subperiodHalfAt γ s) ((assign τ σ s).symm i)).comp (suffixTime u) := by
      fin_cases s <;> exact subperiodSingleSeg_comm b (suffixTime u) _ _
    unfold h w F
    change (∑ j, f ((fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ (assign τ σ) p).2 j)) =
      ∑ s : Fin 2, ∑ i : I, g (singletonPartPath
        (subperiodHalfAt (singletonBathBranches b (T.val⁻¹ / 2) (τ.symm * σ, loopSampleRelabelSecondCut b τ p)) s) i)
    rw [← ht, ← Equiv.sum_comp (Equiv.prodComm (Fin 2) I), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Equiv.prodComm_apply, hRead]
    exact Equiv.sum_comp (assign τ σ s).symm fun i ↦ g (singletonPartPath (subperiodHalfAt γ s) i)
  rw [canonicalSubperiodLiftedMeasure, lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure]
  simp_rw [lintegral_finsetSum_measure, hBranch]
  rw [← lintegral_canonicalLoopMeasure_eq_twoCut_average b v T hw ht]
  have hSide (s : Fin 2) :
      (∫⁻ p, F (subperiodHalfAt (singletonBathBranches b (T.val⁻¹ / 2) p) s) ∂canonicalLoopMeasure b v T) =
        ∫⁻ γ, F γ ∂canonicalHalfPathMeasure b v T := by
    rw [← map_canonicalLoopMeasure_halfTrajectory b v T s]
    exact (lintegral_map hF ((measurable_subperiodHalfAt s).comp (measurable_singletonBathBranches b _))).symm
  have hFact : (∫⁻ γ, F γ ∂canonicalHalfPathMeasure b v T) = ∫⁻ γ, g γ ∂canonicalHalfFactorialPathMeasure b v T 1 := by
    let e : (Fin 1 ↪ I) ≃ I := Equiv.uniqueEmbeddingEquivResult
    unfold canonicalHalfFactorialPathMeasure
    rw [lintegral_finsetSum_measure]
    have hMap (k : Fin 1 ↪ I) :
        (∫⁻ γ, g γ ∂(canonicalHalfPathMeasure b v T).map (restrictConfigurationPath b k)) =
          ∫⁻ γ, g (singletonPartPath γ (e k)) ∂canonicalHalfPathMeasure b v T := by
      rw [lintegral_map hg (continuous_restrictConfigurationPath b k).measurable]
      congr 1
      funext γ
      congr 1
      ext s i
      rw [show i = 0 from Subsingleton.elim _ _]
      rfl
    simp only [hMap]
    have hSum := Equiv.sum_comp e
      (fun i ↦ ∫⁻ γ, g (singletonPartPath γ i) ∂canonicalHalfPathMeasure b v T)
    rw [hSum]
    unfold F
    exact lintegral_finsetSum _ (fun i _ ↦ hg.comp
      (continuous_restrictConfigurationPath b (fun _ : Fin 1 ↦ i)).measurable)
  let read (s : Fin 2) (p : CanonicalLoopSample b) := F (subperiodHalfAt (singletonBathBranches b (T.val⁻¹ / 2) p) s)
  have hRead (s : Fin 2) : Measurable (read s) := hF.comp
    ((measurable_subperiodHalfAt s).comp (measurable_singletonBathBranches b _))
  change (∫⁻ p, ∑ s, read s p ∂canonicalLoopMeasure b v T) = _
  rw [lintegral_finsetSum _ (fun s _ ↦ hRead s)]
  simp only [read]
  simp only [hSide, hFact, Fin.sum_univ_two, two_mul, g, u]

set_option maxHeartbeats 1300000 in
/-- The lifted diameter loss on the actual canonical mixture is bounded
by the physical singleton factorial mass of terminal projected diameter
failures. The interacting weight in this bound is the full canonical law. -/
theorem lintegral_canonicalSubperiodDiameterLoss_le_halfFactorial {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2) {radius : ℝ}
    (hRadius : 0 ≤ radius) (hSide : radius / 8 < b.side.val / 2)
    (regularity clearance : ℝ) (anchorCap visitorCap : ℕ) {Q : Set X} (hQ : MeasurableSet Q) :
    (∫⁻ p : Lift, (canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap Q p : ℝ≥0∞)
      ∂canonicalSubperiodLiftedMeasure b v T l hr) ≤
        2 * canonicalHalfFactorialPathMeasure b v T 1
          (terminalSubperiodProjectedDiameterEvent b.side (subperiodCutTime l r hl hr) (radius / 8) Q) := by
  let R := radius / 8
  let D := canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
  let E : Set Path := {γ | γ 1 0 ∈ Q ∧ γ ∈ openArmProjectedDiameterFail b.side R}
  have hEnd : Continuous (fun γ : Path ↦ γ 1 0) :=
    (continuous_apply (0 : Fin 1)).comp (continuous_eval_const (1 : Time))
  have hE : MeasurableSet E := (hEnd.measurable hQ).inter (measurableSet_openArmProjectedDiameterFail b.side R)
  let f := E.indicator (1 : Path → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hE
  let W (p : Lift) := ∑ j : J, f (openArmPinnedSamplePath b.side r (p.2 j).2)
  let C := canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap Q
  have hKernel (τ σ : P) :
      (∫⁻ p : Lift, (C p : ℝ≥0∞) ∂canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) ≤
        ∫⁻ p, W p ∂canonicalSubperiodLiftedBranchMeasure b v l hr τ σ := by
    apply lintegral_mono_ae
    have hAC : canonicalSubperiodLiftedBranchMeasure b v l hr τ σ ≪
        subperiodOuterRecordLaw b l ⊗ₘ openArmProductKernel (canonicalSubperiodLiftKernel b hr τ σ) :=
      withDensity_absolutelyContinuous _ _
    filter_upwards [canonicalSubperiodRecordFits_ae b hr τ σ radius regularity clearance anchorCap visitorCap
      (subperiodOuterRecordLaw b l) (canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) hAC] with p hp
    have hPin (j : J) : openArmPinnedSamplePath b.side r (p.2 j).2 1 0 = p.1.1.2 j.1 := by
      rw [openArmPinnedSamplePath_apply]
      change localTorusPositionProject b.side (D.armPath (canonicalSubperiodFreezeSample b p) j 1) = _
      rw [D.armPath_one hp j]
      exact hp.endpoint j.1 j.2
    refine (Nat.cast_le.mpr (canonicalSubperiodDiameterLoss_le_armCount b r radius regularity clearance anchorCap
      visitorCap Q p)).trans ?_
    unfold W
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : p ∈ subperiodDiameterEvent b r (radius / 8) Q j
    · have hj' : p.1.1.2 j.1 ∈ Q ∧ (p.2 j).2 ∈ openArmPinnedDiameterFail r R := hj
      have hs : openArmPinnedSamplePath b.side r (p.2 j).2 ∈ E := by
        exact ⟨(hPin j).symm ▸ hj'.1,
          openArmPinnedDiameterFail_subset_projected b.side r (by positivity) hSide hj'.2⟩
      simp [hj, f, hs]
    · simp [hj]
  have hAvg : (∫⁻ p : Lift, (C p : ℝ≥0∞) ∂canonicalSubperiodLiftedMeasure b v T l hr) ≤
      ∫⁻ p, W p ∂canonicalSubperiodLiftedMeasure b v T l hr := by
    simp only [canonicalSubperiodLiftedMeasure, lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure]
    exact mul_le_mul' le_rfl (Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun σ _ ↦ hKernel τ σ)
  refine hAvg.trans_eq ?_
  unfold W
  rw [lintegral_canonicalSubperiodLiftedMeasure_projectedArmSum b v T hl hr ht hf]
  congr 1
  let u := subperiodCutTime l r hl hr
  let A := terminalSubperiodProjectedDiameterEvent b.side u R Q
  have hA : MeasurableSet A := measurableSet_terminalSubperiodProjectedDiameterEvent b.side u R hQ
  rw [← lintegral_indicator_one hA]
  apply lintegral_congr
  intro γ
  have hSuffix (ζ : Path) : ζ (suffixTime u 1) 0 = ζ 1 0 := by simp [suffixTime]
  have hSet : γ.comp (suffixTime u) ∈ E ↔ γ ∈ A := by
    change γ (suffixTime u 1) 0 ∈ Q ∧ γ.comp (suffixTime u) ∈ openArmProjectedDiameterFail b.side R ↔ _
    rw [hSuffix γ]
    rfl
  change f (γ.comp (suffixTime u)) = A.indicator 1 γ
  simp only [f, indicator, hSet, Pi.one_apply]

end
end BoseEinstein
