import BoseEinstein.CanonicalSubperiodColdShortage
import BoseEinstein.CanonicalColdDiameterMoment

/-! The joint shortage base for actual cold terminal site tests. -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private torusMeshWidth_pos from BoseEinstein.TorusUniformMesh

noncomputable section

set_option synthInstance.maxSize 512

private theorem volume_real_canonicalSubperiodTrimmedUnion (L : SideLength) {m : ℕ} (hm : 0 < m)
    (S : Finset (Child m)) :
    (volume : Measure (Torus L)).real (⋃ j ∈ S, torusTrimmedMeshCell L j (1 / 4)) =
      (S.card : ℝ) * (torusMeshWidth L m / 2) ^ 3 := by
  have hDisjoint : (↑S : Set (Child m)).PairwiseDisjoint (fun j ↦ torusTrimmedMeshCell L j (1 / 4)) :=
    fun _ _ _ _ h ↦ pairwise_disjoint_torusTrimmedMeshCell L hm (by norm_num : (0 : ℝ) ≤ 1 / 4) h
  unfold Measure.real
  rw [measure_biUnion_finset hDisjoint (fun j _ ↦ measurableSet_torusTrimmedMeshCell L j _)]
  simp_rw [volume_torusTrimmedMeshCell L hm _ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2),
    show (1 - 2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num, mul_one_div]
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg (div_nonneg (torusMeshWidth_pos L hm).le (by norm_num)) 3)]

set_option maxHeartbeats 1500000 in
/-- Only the static cut-pressure input remains for the joint physical
shortage tail once the short-duration Gaussian scale is satisfied. -/
theorem exists_measure_canonicalSubperiodJointSiteShortage_le_pow :
    ∃ (c K : ℝ), 0 < c ∧ 0 ≤ K ∧ ∀ (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature),
      0 < interactionPartitionFunction b (.hardSphere a) T → ∀ {l r : ℝ},
      (hl : 0 < l) → (hr : 0 < r) → l + r = T.val⁻¹ / 2 → ∀ {m : ℕ}, 0 < m →
      ∀ (S : Finset (Child m)) (radius regularity clearance quota D : ℝ) (anchorCap visitorCap : ℕ),
      radius = torusMeshWidth b.side m → radius / 8 < b.side.val / 2 → 0 ≤ D →
      (∀ k, canonicalHalfFactorialPathMeasure b (.hardSphere a) T k ≤
        ENNReal.ofReal D ^ k • freePathLaw k b.side (T.val⁻¹ / 2)) →
      D * (Real.exp 4 - 1) * (radius / 2) ^ 3 * K * Real.exp (-c * (radius / 16) ^ 2 / r) ≤ quota →
      (∃ η : Torus b.side → ℝ, Measurable η ∧ (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∉ ⋃ j ∈ S, torusTrimmedMeshCell b.side j (1 / 4), η x = 0) ∧
        (∫ X, Real.exp (-cutFieldSum b (fun x ↦ η x ^ 2) X) ∂canonicalCutLaw b (.hardSphere a) T) ≤
          Real.exp (-(S.card : ℝ) * (3 * quota))) →
      canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr
        {p | ∀ j ∈ S, canonicalSubperiodSiteShortageFailure b r radius regularity clearance
          anchorCap visitorCap quota j p} ≤ ENNReal.ofReal (3 * Real.exp (-quota)) ^ S.card := by
  obtain ⟨c, K, hc, hK, hMoment⟩ := exists_lintegral_canonicalColdArc_diameterCount_exp_le
  refine ⟨c, K, hc, hK, ?_⟩
  intro b a T hZ l r hl hr ht m hm S radius regularity clearance quota D anchorCap visitorCap
    hWidth hSide hD hDom hScale hLaplace
  obtain ⟨η, hηm, hη, hηSupport, hηLaplace⟩ := hLaplace
  have hrβ : r < T.val⁻¹ / 2 := by linarith
  have hR : 0 ≤ radius := hWidth.symm ▸ (torusMeshWidth_pos b.side hm).le
  let N := (S.card : ℝ)
  let U := ⋃ j ∈ S, torusTrimmedMeshCell b.side j (1 / 4)
  let μ := canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr
  let E := {p | ∀ j ∈ S, canonicalSubperiodSiteShortageFailure b r radius regularity clearance
    anchorCap visitorCap quota j p}
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalSubperiodLiftedMeasure b (.hardSphere a) T hl hr ht hZ
  change μ E ≤ _
  by_cases hEmpty : S = ∅
  · rw [hEmpty, Finset.card_empty, pow_zero]
    exact prob_le_one
  have hU : MeasurableSet U := S.measurableSet_biUnion fun j _ ↦ measurableSet_torusTrimmedMeshCell b.side j _
  have hV : (volume : Measure (Torus b.side)).real U = N * (radius / 2) ^ 3 := by
    rw [hWidth]
    exact volume_real_canonicalSubperiodTrimmedUnion b.side hm S
  have hM : D * (Real.exp 4 - 1) * (volume : Measure (Torus b.side)).real U * K *
      Real.exp (-c * (radius / 16) ^ 2 / r) ≤ N * quota := by
    rw [hV]
    calc
      _ = N * (D * (Real.exp 4 - 1) * (radius / 2) ^ 3 * K * Real.exp (-c * (radius / 16) ^ 2 / r)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hScale (by positivity)
  have hMLaplace : (∫ X, Real.exp (-cutFieldSum b (fun x ↦ η x ^ 2) X)
      ∂canonicalCutLaw b (.hardSphere a) T) ≤ Real.exp (-(3 * (N * quota))) := by
    rw [show -(3 * (N * quota)) = -(S.card : ℝ) * (3 * quota) by dsimp only [N]; ring]
    exact hηLaplace
  have hTail := measure_canonicalSubperiodJointSiteShortage_le_exp b T l hr radius regularity clearance
    anchorCap visitorCap a hZ hl ht hrβ hR hSide hm S quota (N * quota) (2 * (N * quota)) (3 * (N * quota))
    (by dsimp only [N]; linarith) hηm hη hηSupport hMLaplace
    (z := 4) (M := N * quota) (by norm_num) (by
      have hInt := hMoment b a T hr hrβ (R := radius / 16) (z := 4) (by positivity) (by norm_num) hD hU hDom
      rw [show (radius / 8) / 2 = radius / 16 by ring]
      exact hInt.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hM)))
  have h3 : (3 : ℝ) ≤ 3 ^ S.card := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr hEmpty))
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
      exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

end
end BoseEinstein
