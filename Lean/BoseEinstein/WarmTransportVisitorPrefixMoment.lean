import BoseEinstein.WarmTransportJointHalfTails
import BoseEinstein.ColdNativeUpperSitePressure

/-! Compare warm half-period visitor scores with scores on shorter arcs. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private exists_prefixTime_of_le from BoseEinstein.PathCovering

noncomputable section

private theorem warm_canonicalColdArmClock_cover {T : Temperature} {s : ℝ} (hs : 0 < s)
    (hShort : s < T.val⁻¹ / 2) (hCover : T.val⁻¹ / 2 ≤ 2 * s) :
    1 / 2 ≤ (canonicalColdArmClock T s hs hShort : ℝ) := by
  have ht : 0 < T.val⁻¹ / 2 := hs.trans hShort
  have he := canonicalColdArmClock_physicalTime T s hs hShort
  apply (le_of_mul_le_mul_left _ ht)
  nlinarith only [he, hCover]

private theorem coldNativeUpperSiteScore_le_prefix_add_reverse {b : Box} {m : ℕ}
    (S : Finset (Child m)) (R : ℝ) {η : ℝ} (hη : 0 ≤ η) (u : Time) (hu : 1 / 2 ≤ (u : ℝ))
    (ω : ConfigurationPath 1 b.side) :
    let P := configurationPrefix 1 b.side u
    let Z := reverseConfigurationPath 1 b.side
    let F := coldNativeUpperSiteScore b S R η univ
    F ω ≤ F (P ω) + F (P (Z ω)) := by
  intro P Z F
  let G := canonicalPathVisitedSites S (torusMeshCenter b.side) (200 * R)
  have hVisit : G ω ⊆ G (P ω) ∪ G (P (Z ω)) := by
    intro j hj
    obtain ⟨hjS, t, ht⟩ := Finset.mem_filter.mp hj
    by_cases htu : t ≤ u
    · obtain ⟨w, hw⟩ := exists_prefixTime_of_le u t (by linarith only [hu]) htu
      apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨hjS, w, by
        change torusDistance b.side (ω (prefixTime u w) 0) _ ≤ _
        rwa [hw]⟩
    · have hRev : reverseTime t ≤ u := by
        change 1 - (t : ℝ) ≤ (u : ℝ)
        have hTU : (u : ℝ) < t := lt_of_not_ge htu
        linarith only [hTU, hu]
      obtain ⟨w, hw⟩ := exists_prefixTime_of_le u (reverseTime t) (by linarith only [hu]) hRev
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨hjS, w, by
        change torusDistance b.side (ω (reverseTime (prefixTime u w)) 0) _ ≤ _
        rwa [hw, reverseTime_reverse]⟩
  have hCount : ((G ω).card : ℝ) ≤ ((G (P ω)).card : ℝ) + ((G (P (Z ω))).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hVisit).trans (Finset.card_union_le _ _)
  simp only [F, coldNativeUpperSiteScore, testedMeshVisitorWeight, indicator_univ, ← add_div, ← mul_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCount hη) (by positivity)

/-- Two overlapping observations of fixed duration cover the entire actual
warm half. Time reversal makes their tilted moments equal under its
canonical law, so Cauchy--Schwarz pays only a doubled one-arc tilt. -/
theorem warmTransportHalfVisitorMoment_le_of_twoPrefixes
    (b : Box) (v : Interaction) (T : Temperature) (α : Icc (0 : ℝ) 1)
    {s : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹ / 2) (hCover : T.val⁻¹ / 2 ≤ 2 * s)
    {m : ℕ} (S : Finset (Child m)) (R : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    warmTransportHalfScoreMoment b v T α S R η univ ≤
      coldNativeUpperSiteScoreMoment b v T s R S (2 * η) univ := by
  let u := canonicalColdArmClock T s hs hShort
  let P := configurationPrefix b.particles b.side u
  let Z := reverseConfigurationPath b.particles b.side
  let μ := canonicalHalfPathMeasure b v T
  let F := coldNativeUpperSiteScore b S R η univ
  let F₂ := coldNativeUpperSiteScore b S R (2 * η) univ
  let A := canonicalColdArcTotalScore b F
  let G (ω : ConfigurationPath b.particles b.side) := ENNReal.ofReal (Real.exp (A ω))
  have hF : Measurable F := measurable_testedMeshVisitorWeight S (torusMeshCenter b.side) (200 * R)
    coldNativeSiteOverlap η MeasurableSet.univ
  have hG : Measurable G := (measurable_canonicalColdArcTotalScore b hF).exp.ennreal_ofReal
  have hP : Measurable P := (configurationPrefix_continuous b.particles b.side u).measurable
  have hZ : Measurable Z := (reverseConfigurationPath_continuous b.particles b.side).measurable
  have hZp : MeasurePreserving Z μ μ := ⟨hZ, map_canonicalHalfPathMeasure_reverse b v T⟩
  let A₁ := G ∘ P
  let A₂ := A₁ ∘ Z
  have h₁ : Measurable A₁ := hG.comp hP
  have h₂ : Measurable A₂ := h₁.comp hZ
  have hu := warm_canonicalColdArmClock_cover hs hShort hCover
  have hSplit (ω : ConfigurationPath b.particles b.side) : A ω ≤ A (P ω) + A (P (Z ω)) := by
    unfold A canonicalColdArcTotalScore
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ coldNativeUpperSiteScore_le_prefix_add_reverse S R hη u hu
      (MarkedSegment.singleSegment ω i)
  have hScore (ω : ConfigurationPath b.particles b.side) : canonicalColdArcTotalScore b F₂ ω = 2 * A ω := by
    unfold A canonicalColdArcTotalScore
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [F₂, F, coldNativeUpperSiteScore, testedMeshVisitorWeight, indicator_univ]
    ring
  change (∫⁻ p, G (canonicalMarkedFirstHalf b T p) ∂canonicalMarkedLoopMeasure b v T α) ≤ _
  rw [← lintegral_map hG (measurable_canonicalMarkedFirstHalf b T), map_canonicalMarkedLoopMeasure_firstHalf]
  calc
    _ ≤ ∫⁻ ω, A₁ ω * A₂ ω ∂μ := by
      apply lintegral_mono
      intro ω
      dsimp only [A₁, A₂, G, Function.comp_apply]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hSplit ω))
    _ ≤ (∫⁻ ω, A₁ ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, A₂ ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two h₁.aemeasurable h₂.aemeasurable
    _ = coldNativeUpperSiteScoreMoment b v T s R S (2 * η) univ := by
      have hSame : (∫⁻ ω, A₂ ω ^ (2 : ℝ) ∂μ) = ∫⁻ ω, A₁ ω ^ (2 : ℝ) ∂μ :=
        hZp.lintegral_comp (h₁.pow_const _)
      rw [hSame, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
      have hSquare (ω : ConfigurationPath b.particles b.side) : G ω ^ (2 : ℝ) =
          ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b F₂ ω)) := by
        dsimp only [G]
        rw [hScore, show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast,
          ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
      simp only [A₁, Function.comp_apply, hSquare]
      have hF₂ : Measurable F₂ := measurable_testedMeshVisitorWeight S (torusMeshCenter b.side) (200 * R)
        coldNativeSiteOverlap (2 * η) MeasurableSet.univ
      rw [← lintegral_map (measurable_canonicalColdArcTotalScore b hF₂).exp.ennreal_ofReal hP]
      change (∫⁻ ω, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b F₂ ω))
        ∂(canonicalHalfPathMeasure b v T).map P) = _
      rw [map_canonicalHalfPathMeasure_subperiodPrefix_eq_withDensity]
      rfl

end
end BoseEinstein

