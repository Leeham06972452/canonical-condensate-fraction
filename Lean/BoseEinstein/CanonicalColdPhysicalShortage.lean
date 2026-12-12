import BoseEinstein.CanonicalColdJointShortagePressure
import BoseEinstein.StaticProbePerturbationSlope

/-! The cold witness shortage bound with the physical static derivative discharged. -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting GoodSiteWitness OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

set_option maxHeartbeats 1450000 in
/-- The actual hard-sphere cold shortage has a geometric bound from the
static inner pressure estimate and the specified physical time and density scales. -/
theorem exists_measure_subperiodWitness_shortage_le_cold_of_staticPressure {D q : ℝ}
    (hD : 0 ≤ D) (hq : 0 < q) :
    ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature),
      0 < interactionPartitionFunction b (.hardSphere a) T → ∀ {l r : ℝ},
      0 < l → (hr : 0 < r) → l + r = T.val⁻¹ / 2 → ∀ {m : ℕ}, 0 < m →
      ∀ (V : Finset GoodSiteWitness.Position) (hValid : ∀ w ∈ V, ∀ j, w j < m)
        (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ) {ε γ : ℝ},
      0 < ε → radius = torusMeshWidth b.side m → radius / 8 < b.side.val / 2 → r ≤ t₀ * radius ^ 2 →
      (∀ k, canonicalHalfFactorialPathMeasure b (.hardSphere a) T k ≤
        ENNReal.ofReal D ^ k • freePathLaw k b.side (T.val⁻¹ / 2)) →
      T.val * ((b.particles : ℝ) / b.side.val ^ 3) * radius ^ 2 ≤ 4 * γ →
      3 * q ≤ γ / (2 * (ε + C)) →
      γ * (V.card : ℝ) * radius ≤ -canonicalStaticFieldPressure b (.hardSphere a) T
        ((coldProbeHalfRegion b.side (subperiodWitnessSites V hValid) (torusMeshCenter b.side) (radius / 4)).indicator
          (fun _ ↦ (1 : ℝ))) (-(ε / radius ^ 2)) →
      canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr
        {p | ∀ w ∈ V, subperiodFineSiteTest (m := m)
          (canonicalSubperiodSiteShortageFailure b r radius regularity clearance anchorCap visitorCap
            (q * radius ^ 3)) p w} ≤ ENNReal.ofReal (3 * Real.exp (-(q * radius ^ 3))) ^ V.card := by
  obtain ⟨C, t₀, hC, ht₀, hPressure⟩ := exists_measure_subperiodWitness_shortage_le_cold_of_pressure hD hq
  refine ⟨C, t₀, hC, ht₀, ?_⟩
  intro b a T hZ l r hl hr ht m hm V hValid radius regularity clearance anchorCap visitorCap ε γ hε
    hWidth hSide hTime hDom hTemp hDensity hBarrier
  refine hPressure b a T hZ hl hr ht hm V hValid radius regularity clearance anchorCap visitorCap
    hε hWidth hSide hTime hDom hTemp hDensity hBarrier ?_
  intro w hw hw₀ u
  let W : C(Torus b.side, ℝ) := ⟨w, hw⟩
  have hBound (x : Torus b.side) : |w x| ≤ ‖W‖ := by
    change |W x| ≤ ‖W‖
    simpa only [Real.norm_eq_abs] using W.norm_coe_le_norm x
  exact hasDerivWithinAt_staticProbePathDiagonal_hardSphere b a hw hw₀ hBound u

end
end BoseEinstein
