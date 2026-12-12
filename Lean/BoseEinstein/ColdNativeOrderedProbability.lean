import BoseEinstein.CanonicalSubperiodActualShortageReduction
import BoseEinstein.CanonicalSubperiodColdArcReadout
import BoseEinstein.CanonicalSubperiodColdBalancedTails

/-! # Joint cold shortage from normalized short-arc and cut estimates -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature)

/-- Reversing a half-path replaces its terminal diameter count by the
outward count on a physical short arc. This identity keeps the full canonical
law and works for functions of the entire count. -/
theorem lintegral_terminalSubperiodDiameterCount_eq_coldPrefix {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (hClock : l + r = T.val⁻¹ / 2)
    (hrβ : r < T.val⁻¹ / 2) (A : Set (Torus b.side)) (hA : MeasurableSet A)
    (R : ℝ) (F : ℕ → ℝ≥0∞) :
    (∫⁻ γ, F (canonicalHalfTestedLabels b (terminalSubperiodProjectedDiameterEvent b.side
      (subperiodCutTime l r hl hr) R A) γ).card ∂canonicalHalfPathMeasure b v T) =
      ∫⁻ ω, F (canonicalHalfTestedLabels b (coldOutwardDiameterTest b A R) ω).card
        ∂(canonicalHalfPathMeasure b v T).map
          (configurationPrefix b.particles b.side (canonicalColdArmClock T r hr hrβ)) := by
  let μ := canonicalHalfPathMeasure b v T
  let u := subperiodCutTime l r hl hr
  let w := canonicalColdArmClock T r hr hrβ
  let reverse := reverseConfigurationPath b.particles b.side
  let cutPrefix := configurationPrefix b.particles b.side w
  let E := terminalSubperiodProjectedDiameterEvent b.side u R A
  let G := coldOutwardDiameterTest b A R
  let f (ω : ConfigurationPath b.particles b.side) := F (canonicalHalfTestedLabels b G ω).card
  have hf : Measurable f := (measurable_of_countable F).comp
    (measurable_card_canonicalHalfTestedLabels b (measurableSet_coldOutwardDiameterTest b hA R))
  have hPrefix : Measurable cutPrefix := (configurationPrefix_continuous b.particles b.side w).measurable
  have hReverse : Measurable reverse := (reverseConfigurationPath_continuous b.particles b.side).measurable
  change (∫⁻ γ, F (canonicalHalfTestedLabels b E γ).card ∂μ) = ∫⁻ ω, f ω ∂μ.map cutPrefix
  rw [lintegral_map hf hPrefix]
  have hInvariant : μ.map reverse = μ := map_canonicalHalfPathMeasure_reverse b v T
  conv_rhs => rw [← hInvariant]
  have hTest : Measurable (fun γ ↦ f (cutPrefix γ)) := hf.comp hPrefix
  rw [lintegral_map hTest hReverse]
  refine lintegral_congr fun γ ↦ congrArg F (congrArg Finset.card ?_)
  ext i
  simp only [canonicalHalfTestedLabels, Finset.mem_filter, Finset.mem_univ, true_and]
  have hPath : MarkedSegment.singleSegment (cutPrefix (reverse γ)) i =
      ((MarkedSegment.singleSegment γ i).comp (suffixTime u)).comp reverseTime := by
    apply ContinuousMap.ext
    intro t
    funext j
    change γ (reverseTime (prefixTime w t)) i = γ (suffixTime u (reverseTime t)) i
    rw [canonicalSubperiod_outwardClock T hl hr hClock hrβ]
  rw [hPath]
  change (γ 1 i ∈ A ∧ _) ↔ (γ (suffixTime u (reverseTime 0)) i ∈ A ∧ _)
  rw [reverseTime_zero, show suffixTime u 1 = 1 by simp [suffixTime]]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨s, t, h⟩
    exact ⟨reverseTime s, reverseTime t, by simpa only [ContinuousMap.comp_apply, reverseTime_reverse] using h⟩
  · rintro ⟨s, t, h⟩
    exact ⟨reverseTime s, reverseTime t, h⟩

local notation "Lift" => CanonicalSubperiodArmArray b

/-- A cut Laplace bound and one normalized outward moment give the joint
physical shortage test for arbitrary repulsive interactions. Both bounds
use the same union of trimmed cells. -/
theorem measure_canonicalSubperiodJointShortage_le_pow_of_coldPrefix {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (hClock : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T) (hrβ : r < T.val⁻¹ / 2)
    {m : ℕ} (hm : 0 < m) (S : Finset (Child m))
    (radius regularity clearance quota : ℝ) (anchorCap visitorCap : ℕ)
    (hRadius : 0 ≤ radius) (hSide : radius / 8 < b.side.val / 2) :
    let N := (S.card : ℝ)
    let U := ⋃ j ∈ S, torusTrimmedMeshCell b.side j (1 / 4)
    (∃ η : Torus b.side → ℝ, Measurable η ∧ (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∉ U, η x = 0) ∧
      (∫ X, Real.exp (-cutFieldSum b (fun x ↦ η x ^ 2) X) ∂canonicalCutLaw b v T) ≤
        Real.exp (-(3 * (N * quota)))) →
    (∫⁻ ω, ENNReal.ofReal (Real.exp (4 *
      ((canonicalHalfTestedLabels b (coldOutwardDiameterTest b U (radius / 8)) ω).card : ℝ)))
      ∂(canonicalHalfPathMeasure b v T).map
        (configurationPrefix b.particles b.side (canonicalColdArmClock T r hr hrβ))) ≤
        ENNReal.ofReal (Real.exp (N * quota)) →
    canonicalSubperiodLiftedMeasure b v T l hr
      {p | ∀ j ∈ S, canonicalSubperiodSiteShortageFailure b r radius regularity clearance
        anchorCap visitorCap quota j p} ≤ ENNReal.ofReal (3 * Real.exp (-quota)) ^ S.card := by
  intro N U hCut hMoment
  let μ := canonicalSubperiodLiftedMeasure b v T l hr
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalSubperiodLiftedMeasure b v T hl hr hClock hZ
  by_cases hS : S.Nonempty
  · obtain ⟨η, hηm, hη, hSupport, hLaplace⟩ := hCut
    have hU : MeasurableSet U := S.measurableSet_biUnion fun j _ ↦ measurableSet_torusTrimmedMeshCell b.side j _
    have hTail := measure_canonicalSubperiodSiteShortage_le_exp b v T hr radius regularity clearance
      anchorCap visitorCap hm hl hClock hZ hRadius hSide S quota (N * quota) (2 * (N * quota)) (3 * (N * quota))
      (by dsimp only [N]; ring_nf; exact le_rfl) hηm hη (z := 4) (M := N * quota) (by norm_num)
      hSupport hLaplace (by
        exact (lintegral_terminalSubperiodDiameterCount_eq_coldPrefix b v T hl hr hClock hrβ U hU
          (radius / 8) (fun k ↦ ENNReal.ofReal (Real.exp (4 * k)))).le.trans hMoment)
    have hThree : (3 : ℝ) ≤ 3 ^ S.card := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Finset.card_pos.mpr hS)
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-quota * N)) + 2 * ENNReal.ofReal (Real.exp (-quota * N)) := by
        simpa only [show 2 * (N * quota) - 3 * (N * quota) = -quota * N by ring,
          show N * quota - 4 * ((N * quota) / 2) = -quota * N by ring] using hTail
      _ = ENNReal.ofReal (3 * Real.exp (-quota * N)) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ← one_add_mul]
        norm_num
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by positivity), mul_pow, ← Real.exp_nat_mul]
        apply ENNReal.ofReal_le_ofReal
        rw [mul_comm N (-quota)]
        exact mul_le_mul_of_nonneg_right hThree (Real.exp_pos _).le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, pow_zero]
    exact prob_le_one

/-- On physical witness coordinates the same estimates give the shortage
field of the terminal joint site bounds at any larger geometric base. -/
theorem measure_canonicalSubperiodWitness_shortage_le_of_coldPrefix {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (hClock : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T) (hrβ : r < T.val⁻¹ / 2)
    {m : ℕ} (hm : 0 < m) (V : Finset GoodSiteWitness.Position)
    (hValid : ∀ w ∈ V, ∀ j, w j < m)
    (regularity clearance quota : ℝ) (anchorCap visitorCap : ℕ)
    {pTest : ℝ≥0∞} (hBase : ENNReal.ofReal (3 * Real.exp (-quota)) ≤ pTest) :
    let S := subperiodWitnessSites V hValid
    let radius := torusMeshWidth b.side m
    let N := (V.card : ℝ)
    let U := ⋃ j ∈ S, torusTrimmedMeshCell b.side j (1 / 4)
    (∃ η : Torus b.side → ℝ, Measurable η ∧ (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∉ U, η x = 0) ∧
      (∫ X, Real.exp (-cutFieldSum b (fun x ↦ η x ^ 2) X) ∂canonicalCutLaw b v T) ≤
        Real.exp (-(3 * (N * quota)))) →
    (∫⁻ ω, ENNReal.ofReal (Real.exp (4 *
      ((canonicalHalfTestedLabels b (coldOutwardDiameterTest b U (radius / 8)) ω).card : ℝ)))
      ∂(canonicalHalfPathMeasure b v T).map
        (configurationPrefix b.particles b.side (canonicalColdArmClock T r hr hrβ))) ≤
        ENNReal.ofReal (Real.exp (N * quota)) →
    canonicalSubperiodLiftedMeasure b v T l hr
      {x | ∀ w ∈ V, subperiodFineSiteTest (m := m)
        (canonicalSubperiodSiteShortageFailure b r radius regularity clearance anchorCap visitorCap quota) x w} ≤
      pTest ^ V.card := by
  intro S radius N U hCut hMoment
  have hRadius : 0 ≤ radius := (div_pos b.side.property (Nat.cast_pos.mpr hm)).le
  have hMeshLe : radius ≤ b.side.val := div_le_self b.side.property.le
    (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm.ne'))
  have hSide : radius / 8 < b.side.val / 2 := by linarith only [hMeshLe, b.side.property]
  have hTail := measure_canonicalSubperiodJointShortage_le_pow_of_coldPrefix b v T hl hr hClock hZ hrβ hm S
    radius regularity clearance quota anchorCap visitorCap hRadius hSide
    (by simpa only [S, card_subperiodWitnessSites] using hCut)
    (by simpa only [S, card_subperiodWitnessSites] using hMoment)
  let test := canonicalSubperiodSiteShortageFailure b r radius regularity clearance anchorCap visitorCap
    (m := m) quota
  have hEvent : {p : Lift | ∀ w ∈ V, subperiodFineSiteTest test p w} = {p | ∀ j ∈ S, test j p} := by
    ext p
    exact (forall_mem_subperiodWitnessSites_iff V hValid test p).symm
  change canonicalSubperiodLiftedMeasure b v T l hr {p | ∀ w ∈ V, subperiodFineSiteTest test p w} ≤ _
  rw [hEvent, ← card_subperiodWitnessSites V hValid]
  exact hTail.trans (pow_le_pow_left' hBase _)

end
end BoseEinstein
