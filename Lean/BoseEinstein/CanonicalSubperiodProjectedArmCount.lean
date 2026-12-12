import BoseEinstein.OpenArmCanonicalSubperiodProjectedDiameter
import BoseEinstein.CanonicalColdEligibleSupply

/-! The actual distribution of one side of the lifted projected arm count. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OpenArmSubperiodFreezeData
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private map_canonicalSubperiodLiftedBranchMeasure from BoseEinstein.OpenArmCanonicalSubperiodFreezeLoss
open private singletonPartPath subperiodSingleSeg_comm map_canonicalLoopMeasure_halfTrajectory
  lintegral_canonicalLoopMeasure_eq_twoCut_average from BoseEinstein.OpenArmCanonicalSubperiodProjectedDiameter

open private canonicalSubperiodDiameterLoss_le_armCount subperiodDiameterEvent
  from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss
open private measure_exp_score_ge_le from BoseEinstein.CanonicalColdEligibleSupply

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature)

local notation "Label" => Fin b.particles
local notation "P" => Equiv.Perm Label
local notation "Lift" => CanonicalSubperiodArmArray b
local notation "Path" => ConfigurationPath 1 b.side

/-- Number of projected arms on a given side satisfying a common path test. -/
def canonicalSubperiodProjectedSideCount (r : ℝ) (A : Set Path) (s : Fin 2) (p : Lift) : ℕ :=
  (Finset.univ.filter (fun i : Label ↦ openArmPinnedSamplePath b.side r (p.2 (i, s)).2 ∈ A)).card

theorem measurable_canonicalSubperiodProjectedSideCount (r : ℝ) {A : Set Path}
    (hA : MeasurableSet A) (s : Fin 2) : Measurable (canonicalSubperiodProjectedSideCount b r A s) := by
  apply measurable_openArmFinsetCount
  intro i
  have hTag : Measurable (fun p : Lift ↦ p.2 (i, s)) := (measurable_pi_apply (i, s)).comp measurable_snd
  have hPath : Measurable (fun p : Lift ↦ openArmPinnedSamplePath b.side r (p.2 (i, s)).2) :=
    (measurable_openArmPinnedSamplePath b.side r).comp (measurable_snd.comp hTag)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hPath hA

/-- The exact marginal of an arbitrary nonnegative test of the count of
one side of all projected arms. The half-path test is at the actual
terminal suffix, and no moment approximation or independence is used. -/
theorem lintegral_canonicalSubperiodProjectedSideCount {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2)
    {A : Set Path} (hA : MeasurableSet A) (s : Fin 2) (F : ℕ → ℝ≥0∞) :
    (∫⁻ p : Lift, F (canonicalSubperiodProjectedSideCount b r A s p)
        ∂canonicalSubperiodLiftedMeasure b v T l hr) =
      ∫⁻ γ, F ((canonicalHalfTestedLabels b
        ((fun γ : Path ↦ γ.comp (suffixTime (subperiodCutTime l r hl hr))) ⁻¹' A) γ).card)
        ∂canonicalHalfPathMeasure b v T := by
  let u := subperiodCutTime l r hl hr
  let S : Set Path := (fun γ : Path ↦ γ.comp (suffixTime u)) ⁻¹' A
  have hS : MeasurableSet S := (measurable_subperiodCutPaths ⟨1, b.side⟩ u).snd.snd hA
  let G (γ : ConfigurationPath b.particles b.side) := F ((canonicalHalfTestedLabels b S γ).card)
  have hG : Measurable G := (measurable_of_countable F).comp (measurable_card_canonicalHalfTestedLabels b hS)
  let read (p : CanonicalLoopSample b) := subperiodHalfAt (singletonBathBranches b (T.val⁻¹ / 2) p) s
  have hRead := (measurable_subperiodHalfAt s).comp (measurable_singletonBathBranches b (T.val⁻¹ / 2))
  let W (p : CanonicalLoopSample b) := G (read p)
  have hW : Measurable W := hG.comp hRead
  have hBranch (τ σ : P) :
      (∫⁻ p : Lift, F (canonicalSubperiodProjectedSideCount b r A s p)
        ∂canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) =
        ∫⁻ p, W (τ.symm * σ, loopSampleRelabelSecondCut b τ p) ∂fixedTwoCutLoopMeasure b v (l + r) τ σ := by
    let Out := SubperiodOuterRecord b × ((Label × Fin 2) → Path)
    let h (p : Out) := F ((Finset.univ.filter (fun i : Label ↦ p.2 (i, s) ∈ A)).card)
    have hh : Measurable h := by
      apply (measurable_of_countable F).comp
      apply measurable_openArmFinsetCount
      intro i
      have hPath : Measurable (fun p : Out ↦ p.2 (i, s)) := (measurable_pi_apply (i, s)).comp measurable_snd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hPath hA
    let project : Lift → Out := Prod.map id (openArmProjectTaggedArmArray b.side r)
    have hp : Measurable project := measurable_id.prodMap (measurable_openArmProjectTaggedArmArray b.side r)
    let assign := subperiodCanonicalAssignment τ σ
    change (∫⁻ p : Lift, h (project p) ∂canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) = _
    rw [← lintegral_map hh hp, show (canonicalSubperiodLiftedBranchMeasure b v l hr τ σ).map project = _ from
      map_canonicalSubperiodLiftedBranchMeasure b v hl hr τ σ,
      lintegral_map hh (measurable_fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ assign)]
    apply lintegral_congr
    intro p
    let γ := fixedTwoCutBranchPaths b (l + r) τ σ p
    have hRead (i : Label) :
        (fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ assign p).2 (i, s) =
          (singletonPartPath (subperiodHalfAt γ s) ((assign s).symm i)).comp (suffixTime u) := by
      fin_cases s <;> exact subperiodSingleSeg_comm b (suffixTime u) _ _
    unfold h W G read
    rw [← ht]
    congr 1
    simp only [Finset.card_filter, hRead, canonicalHalfTestedLabels, S, mem_preimage]
    exact Equiv.sum_comp (assign s).symm (fun i : Label ↦
      if (singletonPartPath (subperiodHalfAt γ s) i).comp (suffixTime u) ∈ A then (1 : ℕ) else 0)
  rw [canonicalSubperiodLiftedMeasure, lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure]
  simp_rw [lintegral_finsetSum_measure, hBranch]
  rw [← lintegral_canonicalLoopMeasure_eq_twoCut_average b v T hW ht,
    ← map_canonicalLoopMeasure_halfTrajectory b v T s]
  change (∫⁻ p, W p ∂canonicalLoopMeasure b v T) = ∫⁻ γ, G γ ∂(canonicalLoopMeasure b v T).map read
  exact (lintegral_map hG hRead).symm

/-- A physical half-path diameter moment bounds the original lifted mark
loss in the same region. Each failing mark is charged to one of its two
actual arms, with no independence assumption between the sides. -/
theorem measure_canonicalSubperiodDiameterLoss_le_exp {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2)
    {radius : ℝ} (hRadius : 0 ≤ radius) (hSide : radius / 8 < b.side.val / 2)
    (regularity clearance : ℝ) (anchorCap visitorCap : ℕ) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q)
    (k : ℝ) {z M : ℝ} (hz : 0 ≤ z)
    (hMoment : (∫⁻ γ, ENNReal.ofReal (Real.exp (z *
        ((canonicalHalfTestedLabels b (terminalSubperiodProjectedDiameterEvent b.side
          (subperiodCutTime l r hl hr) (radius / 8) Q) γ).card : ℝ))) ∂canonicalHalfPathMeasure b v T) ≤
      ENNReal.ofReal (Real.exp M)) :
    canonicalSubperiodLiftedMeasure b v T l hr {p | k ≤
      (canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap Q p : ℝ)} ≤
      2 * ENNReal.ofReal (Real.exp (M - z * (k / 2))) := by
  let R := radius / 8
  let D := canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
  let A : Set Path := {γ | γ 1 0 ∈ Q ∧ γ ∈ openArmProjectedDiameterFail b.side R}
  have hEnd : Continuous (fun γ : Path ↦ γ 1 0) :=
    (continuous_apply (0 : Fin 1)).comp (continuous_eval_const (1 : Time))
  have hA : MeasurableSet A := (hEnd.measurable hQ).inter (measurableSet_openArmProjectedDiameterFail b.side R)
  let C (s : Fin 2) (p : Lift) := (canonicalSubperiodProjectedSideCount b r A s p : ℝ)
  let L (p : Lift) := canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap Q p
  let μ := canonicalSubperiodLiftedMeasure b v T l hr
  let E (s : Fin 2) := {p | k / 2 ≤ C s p}
  have hCut : (fun γ : Path ↦ γ.comp (suffixTime (subperiodCutTime l r hl hr))) ⁻¹' A =
      terminalSubperiodProjectedDiameterEvent b.side (subperiodCutTime l r hl hr) R Q := by
    ext γ
    change (γ (suffixTime (subperiodCutTime l r hl hr) 1) 0 ∈ Q ∧ _) ↔ _
    rw [show suffixTime (subperiodCutTime l r hl hr) 1 = 1 by simp [suffixTime]]
    rfl
  have hT (s : Fin 2) : μ (E s) ≤ ENNReal.ofReal (Real.exp (M - z * (k / 2))) := by
    let F (p : Lift) := z * C s p
    have hC : Measurable (C s) := (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_canonicalSubperiodProjectedSideCount b r hA s)
    have hF : Measurable F := hC.const_mul z
    have hMF : (∫⁻ p, ENNReal.ofReal (Real.exp (F p)) ∂μ) ≤ ENNReal.ofReal (Real.exp M) := by
      let J (n : ℕ) := ENNReal.ofReal (Real.exp (z * n))
      change (∫⁻ p, J (canonicalSubperiodProjectedSideCount b r A s p)
        ∂canonicalSubperiodLiftedMeasure b v T l hr) ≤ _
      rw [lintegral_canonicalSubperiodProjectedSideCount b v T hl hr ht hA s J, hCut]
      exact hMoment
    exact (measure_mono (t := {p | z * (k / 2) ≤ F p}) (fun p hp ↦
      mul_le_mul_of_nonneg_left (show k / 2 ≤ C s p from hp) hz)).trans
      (measure_exp_score_ge_le μ hF hMF)
  have hLoss : ∀ᵐ p ∂μ, (L p : ℝ) ≤ C 0 p + C 1 p := by
    unfold μ canonicalSubperiodLiftedMeasure
    apply Measure.ae_smul_measure
    rw [ae_finsetSum_measure_iff]
    intro τ _
    rw [ae_finsetSum_measure_iff]
    intro σ _
    have hAC : canonicalSubperiodLiftedBranchMeasure b v l hr τ σ ≪
        subperiodOuterRecordLaw b l ⊗ₘ openArmProductKernel (canonicalSubperiodLiftKernel b hr τ σ) :=
      withDensity_absolutelyContinuous _ _
    filter_upwards [canonicalSubperiodRecordFits_ae b hr τ σ radius regularity clearance anchorCap visitorCap
      (subperiodOuterRecordLaw b l) (canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) hAC] with p hp
    have hPin (j : Label × Fin 2) : openArmPinnedSamplePath b.side r (p.2 j).2 1 0 = p.1.1.2 j.1 := by
      rw [openArmPinnedSamplePath_apply]
      change localTorusPositionProject b.side (D.armPath (canonicalSubperiodFreezeSample b p) j 1) = _
      rw [D.armPath_one hp j]
      exact hp.endpoint j.1 j.2
    have hCard := canonicalSubperiodDiameterLoss_le_armCount b r radius regularity clearance anchorCap visitorCap Q p
    have hInc : (Finset.univ.filter fun j : Label × Fin 2 ↦ p ∈ subperiodDiameterEvent b r R Q j) ⊆
        (Finset.univ.filter fun j : Label × Fin 2 ↦ openArmPinnedSamplePath b.side r (p.2 j).2 ∈ A) := by
      intro j hj
      have hj' : p.1.1.2 j.1 ∈ Q ∧ (p.2 j).2 ∈ openArmPinnedDiameterFail r R := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨(hPin j).symm ▸ hj'.1, openArmPinnedDiameterFail_subset_projected b.side r (by positivity) hSide hj'.2⟩⟩
    have hSum : (Finset.univ.filter fun j : Label × Fin 2 ↦ openArmPinnedSamplePath b.side r (p.2 j).2 ∈ A).card =
        (canonicalSubperiodProjectedSideCount b r A 0 p) + (canonicalSubperiodProjectedSideCount b r A 1 p) := by
      simp only [canonicalSubperiodProjectedSideCount, Finset.card_filter]
      rw [← Equiv.sum_comp (Equiv.prodComm (Fin 2) Label), Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        by_cases hp : openArmPinnedSamplePath b.side r (p.2 (i, 0)).2 ∈ A <;> simp [hp]
      · apply Finset.sum_congr rfl
        intro i _
        by_cases hp : openArmPinnedSamplePath b.side r (p.2 (i, 1)).2 ∈ A <;> simp [hp]
    dsimp only [L, C]
    exact_mod_cast (hCard.trans ((Finset.card_le_card hInc).trans_eq hSum))
  calc
    _ ≤ μ (E 0 ∪ E 1) := measure_mono_ae (by
      filter_upwards [hLoss] with p hp hFail
      by_contra h
      have h₀ : C 0 p < k / 2 := lt_of_not_ge (fun hh ↦ h (Or.inl hh))
      have h₁ : C 1 p < k / 2 := lt_of_not_ge (fun hh ↦ h (Or.inr hh))
      change k ≤ (L p : ℝ) at hFail
      linarith only [hp, hFail, h₀, h₁])
    _ ≤ μ (E 0) + μ (E 1) := measure_union_le _ _
    _ ≤ _ := by rw [two_mul]; exact add_le_add (hT 0) (hT 1)

end
end BoseEinstein



