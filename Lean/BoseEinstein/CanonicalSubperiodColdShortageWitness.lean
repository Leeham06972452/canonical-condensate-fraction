import BoseEinstein.CanonicalSubperiodColdShortageScale
import BoseEinstein.CanonicalSubperiodColdBalancedTails

/-! The cold short-arm shortage bound in the coordinates of balanced witnesses. -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting GoodSiteWitness OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

set_option synthInstance.maxSize 512

/-- Physical shortage in natural witness coordinates, with the Gaussian
loss absorbed and only the trimmed-configuration Laplace test left. -/
theorem exists_measure_subperiodWitness_shortage_le_cold :
    ∃ (c K : ℝ), 0 < c ∧ 0 ≤ K ∧ ∀ (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature),
      0 < interactionPartitionFunction b (.hardSphere a) T → ∀ {l r : ℝ},
      0 < l → (hr : 0 < r) → l + r = T.val⁻¹ / 2 → ∀ {m : ℕ}, 0 < m →
      ∀ (V : Finset GoodSiteWitness.Position) (hValid : ∀ w ∈ V, ∀ j, w j < m)
        (radius regularity clearance quota D : ℝ) (anchorCap visitorCap : ℕ),
      radius = torusMeshWidth b.side m → radius / 8 < b.side.val / 2 → 0 ≤ D →
      (∀ k, canonicalHalfFactorialPathMeasure b (.hardSphere a) T k ≤
        ENNReal.ofReal D ^ k • freePathLaw k b.side (T.val⁻¹ / 2)) →
      D * (Real.exp 4 - 1) * (radius / 2) ^ 3 * K * Real.exp (-c * (radius / 16) ^ 2 / r) ≤ quota →
      (∃ η : Torus b.side → ℝ, Measurable η ∧ (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∉ ⋃ j ∈ subperiodWitnessSites V hValid, torusTrimmedMeshCell b.side j (1 / 4), η x = 0) ∧
        (∫ X, Real.exp (-cutFieldSum b (fun x ↦ η x ^ 2) X) ∂canonicalCutLaw b (.hardSphere a) T) ≤
          Real.exp (-(V.card : ℝ) * (3 * quota))) →
      canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr
        {p | ∀ w ∈ V, subperiodFineSiteTest (m := m)
          (canonicalSubperiodSiteShortageFailure b r radius regularity clearance anchorCap visitorCap quota) p w} ≤
        ENNReal.ofReal (3 * Real.exp (-quota)) ^ V.card := by
  obtain ⟨c, K, hc, hK, hMain⟩ := exists_measure_canonicalSubperiodJointSiteShortage_le_pow
  refine ⟨c, K, hc, hK, ?_⟩
  intro b a T hZ l r hl hr ht m hm V hValid radius regularity clearance quota D anchorCap visitorCap
    hWidth hSide hD hDom hScale hLaplace
  let test := canonicalSubperiodSiteShortageFailure b r radius regularity clearance anchorCap visitorCap (m := m) quota
  let S := subperiodWitnessSites V hValid
  let μ := canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr
  have hCard : S.card = V.card := card_subperiodWitnessSites V hValid
  have hEvent : {p | ∀ w ∈ V, subperiodFineSiteTest test p w} = {p | ∀ j ∈ S, test j p} := by
    ext p
    exact (forall_mem_subperiodWitnessSites_iff V hValid test p).symm
  change μ {p | ∀ w ∈ V, subperiodFineSiteTest test p w} ≤ _
  rw [hEvent, ← hCard]
  refine hMain b a T hZ hl hr ht hm S radius regularity clearance quota D anchorCap visitorCap
    hWidth hSide hD hDom hScale ?_
  simpa only [S, card_subperiodWitnessSites] using hLaplace

end
end BoseEinstein
