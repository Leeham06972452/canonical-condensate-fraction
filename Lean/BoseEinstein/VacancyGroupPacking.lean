import BoseEinstein.RadialVacancyBridgeTube

/-!
# Uniform size and vacancy probability of a confined group
-/

namespace BoseEinstein

open Set MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- A fixed-radius ball contains a uniformly bounded number of
hard-sphere centers. -/
theorem exists_uniform_hardSphere_group_card_le {a R : ℝ} (ha : 0 < a) :
    ∃ M : ℕ, ∀ (b : Box), 2 * R ≤ b.side.val / 2 →
      ∀ (z : Torus b.side) (X : Configuration b),
      (∀ i, torusDistance b.side z (X i) ≤ R) →
      (∀ i j, i < j → a ≤ torusDistance b.side (X i) (X j)) → b.particles ≤ M := by
  classical
  obtain ⟨S, _, hF, hCov⟩ := (isCompact_closedBall (0 : Position) R).finite_cover_balls
    (show 0 < a / 2 by positivity)
  let _ : Fintype S := hF.fintype
  refine ⟨Fintype.card S, fun b hL z X hRad hSep ↦ ?_⟩
  let v (i : Fin b.particles) := torusLocalPosition b.side z (X i)
  have hR (i : Fin b.particles) : v i ∈ Metric.closedBall (0 : Position) R := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_torusLocalPosition]
    exact hRad i
  have hCov' (i : Fin b.particles) : ∃ c ∈ S, dist (v i) c < a / 2 := by
    obtain ⟨c, hc, hc'⟩ := mem_iUnion₂.mp (hCov (hR i))
    exact ⟨c, hc, hc'⟩
  choose c hc hd using hCov'
  let f (i : Fin b.particles) : S := ⟨c i, hc i⟩
  have hInj : Function.Injective f := by
    intro i j hij
    have hC : c i = c j := congrArg Subtype.val hij
    have hDist := dist_triangle (v i) (c i) (v j)
    have hJ := hd j
    rw [← hC, dist_comm (v j)] at hJ
    have hSmall : dist (v i) (v j) < a := by linarith [hd i]
    rw [dist_eq_norm, ← torusDistance_eq_norm_torusLocalPosition_sub b.side z (X i) (X j) hL (hRad i) (hRad j)] at hSmall
    by_contra hne
    have hBig : a ≤ torusDistance b.side (X i) (X j) := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact hSep i j h
      · rw [torusDistance_comm]
        exact hSep j i h
    exact (not_lt_of_ge hBig) hSmall
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hInj

set_option maxHeartbeats 950000 in
/-- A regular group has a lower bound for vacant bridge mass independent
of both the box side and the number of particles in the group. -/
theorem exists_uniform_radialVacancy_bridgeEndpointKernel_lower {a r R gap t : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hR : 0 ≤ R) (hGap : 0 < gap) (ht : 0 < t)
    (m : ℕ) (δ : ℝ → ℝ) (hδ : ∀ ε > 0, 0 < δ ε) :
    ∃ p : ℝ≥0∞, 0 < p ∧ p ≤ 1 ∧ ∀ (b : Box), 1 ≤ b.side.val → 2 * (R + 3 * a) ≤ b.side.val / 2 →
      ∀ (z : Torus b.side) (X : ConfigurationPath b.particles b.side),
      RegularVacancyGroup a r R gap m δ z X →
      ∀ (w : ConfigurationPath b.particles b.side → ℝ≥0∞),
      (∀ ω, ω ∈ staysAllowed b.particles b.side a →
        (∀ s i, torusDistance b.side (ω s i) (torusVacancyRadialPush b.side a z (X s) i) < min a gap / 10) →
        (∀ s i, 2 * a < torusDistance b.side (ω s i) z ∧ torusDistance b.side (ω s i) z < R + 4 * a) →
        1 ≤ w ω) →
      p * bridgeEndpointKernel b t (fun _ ↦ 1) (pathEndpoints b X) ≤
        bridgeEndpointKernel b t w (pathEndpoints b X) := by
  obtain ⟨M, hPack⟩ := exists_uniform_hardSphere_group_card_le (R := R) ha
  obtain ⟨q, hq, hq₁, hTube⟩ := exists_radialVacancy_bridgeEndpointKernel_lower ha hr hR hGap ht m δ hδ
  refine ⟨q ^ M, ENNReal.pow_pos hq M, pow_le_one₀ zero_le hq₁, fun b hb hSide z X hX w hw ↦ ?_⟩
  have hCard := hPack b (by linarith) z (X 0)
    (fun i ↦ (hX.radius 0 i).2) (fun i j hij ↦ by linarith [hX.clearance 0 i j hij])
  exact (mul_le_mul' (pow_le_pow_right_of_le_one' hq₁ hCard) le_rfl).trans
    (hTube b hb hSide z X hX w hw)

end
end BoseEinstein
