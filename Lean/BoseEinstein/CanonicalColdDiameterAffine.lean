import BoseEinstein.CanonicalColdDiameterKernel
import BoseEinstein.CanonicalSubperiodColdScoreMoments

/-! The short-window Gaussian loss in the physical cold affine heat expansion. -/
namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

theorem canonicalColdArcTotalScore_diameter_eq_count (b : Box) (A : Set (Torus b.side))
    (R z : ℝ) (ω : ConfigurationPath b.particles b.side) :
    canonicalColdArcTotalScore b ((coldOutwardDiameterTest b A R).indicator (fun _ ↦ z)) ω =
      z * ((canonicalHalfTestedLabels b (coldOutwardDiameterTest b A R) ω).card : ℝ) := by
  unfold canonicalColdArcTotalScore canonicalHalfTestedLabels
  rw [show (z * ((Finset.univ.filter fun i ↦ MarkedSegment.singleSegment ω i ∈
      coldOutwardDiameterTest b A R).card : ℝ)) = ∑ _i ∈ Finset.univ.filter
        (fun i ↦ MarkedSegment.singleSegment ω i ∈ coldOutwardDiameterTest b A R), z by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm], Finset.sum_filter]
  rfl

set_option maxHeartbeats 1200000 in
/-- The actual cold diameter score at order `k` is bounded by its physical
affine heat moment with the Gaussian rarity raised to exactly that order. -/
theorem exists_canonicalColdDiameterCoefficient_le_affineHeatMoment :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C < ∞ ∧ ∀ (b : Box) (m k : ℕ)
      (a : {a : ℝ // 0 < a}) (T : Temperature) (α : Icc (0 : ℝ) 1) {r : ℝ},
      (hr : 0 < r) → (hrβ : r < T.val⁻¹ / 2) → ∀ {A : Set (Torus b.side)}, MeasurableSet A →
      ∀ {R : ℝ}, 0 ≤ R → ∀ (d : Torus b.side → ℝ), Measurable d → (∀ x, 0 ≤ d x) →
      (∀ x y, y ∈ A → d x ≤ torusDistance b.side x y) → ∀ (z : ℝ),
      0 < partitionFunction (hardSphereEigenenergy (b.withParticles m) a) T →
      0 < partitionFunction (hardSphereEigenenergy (b.withParticles (m + k)) a) T →
      let ψ := fun x ↦ Real.exp (-(c / 4) * d x ^ 2 / r)
      let q := ENNReal.ofReal (Real.exp z - 1) * C * ENNReal.ofReal (Real.exp (-c * R ^ 2 / r))
      let F := (coldOutwardDiameterTest (b.withParticles (m + k)) A R).indicator (fun _ ↦ z)
      ∃ g : Torus b.side → ColdTorusL2 b.side,
        (∀ x, g x =ᵐ[volume] fun y ↦ (coldLocalizedHeatFeature b.side r ψ y x : ℂ)) ∧
        canonicalColdUnorderedScoreCoefficient (b.withParticles (m + k)) a T α r hr hrβ k F ≤
          (k.factorial : ℝ≥0∞)⁻¹ * q ^ k * ∫⁻ x : Configuration (b.withParticles k),
            ENNReal.ofReal (coldSmearedProductAffineMoment b m k a T r (fun i ↦ g (x i))) := by
  obtain ⟨c, C, hc, hC, hKernel⟩ := exists_bridgeEndpointKernel_coldOutwardDiameter_le
  refine ⟨c, C, hc, hC, ?_⟩
  intro b m k a T α r hr hrβ A hA R hR d hdMeas hd₀ hd z hZA hZB ψ q F
  let E := coldOutwardDiameterTest (b.withParticles (m + k)) A R
  have hE : MeasurableSet E := measurableSet_coldOutwardDiameterTest _ hA R
  have hF : Measurable F := measurable_const.indicator hE
  have hψ : Measurable ψ := ((hdMeas.pow_const 2).const_mul (-(c / 4))).div_const r |>.exp
  have hψ₁ (x : Torus b.side) : ψ x ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) hr.le)
  have hW (ω : ConfigurationPath 1 b.side) : ENNReal.ofReal (Real.exp (F ω) - 1) =
      (coldOutwardDiameterTest (b.withParticles 1) A R).indicator (fun _ ↦ ENNReal.ofReal (Real.exp z - 1)) ω := by
    change ENNReal.ofReal (Real.exp (E.indicator (fun _ ↦ z) ω) - 1) =
      E.indicator (fun _ ↦ ENNReal.ofReal (Real.exp z - 1)) ω
    by_cases h : ω ∈ E <;> simp [h]
  refine exists_canonicalColdUnorderedScoreCoefficient_le_affineHeatMoment b m k a T α r hr hrβ hF q hr hψ hψ₁
    (fun p ↦ ?_) hZA hZB
  simp_rw [hW]
  exact hKernel b hr hA hR d hd₀ hd _ p

end
end BoseEinstein
