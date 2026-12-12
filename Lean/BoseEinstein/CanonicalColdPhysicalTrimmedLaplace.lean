import BoseEinstein.CanonicalColdPhysicalShortage

/-! The physical cold cut Laplace estimate from the static inner pressure. -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting
open scoped ENNReal Classical

open private continuous_of_coldProbeLift from BoseEinstein.CanonicalColdJointShortagePressure
open private coldStaticField_nonneg from BoseEinstein.StaticProbePhysicalPressure

noncomputable section

set_option maxHeartbeats 1300000 in
/-- The physical half-cell Laplace test is controlled by the static
quarter-cell pressure, with explicit temperature and gradient costs. -/
theorem exists_canonicalColdTrimmedLaplace_of_staticPressure :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature),
      0 < interactionPartitionFunction b (.hardSphere a) T → ∀ {m : ℕ},
      0 < m → ∀ (S : Finset (Child m)) {ε γ : ℝ}, 0 < ε →
      let radius := torusMeshWidth b.side m
      let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
      let U := ⋃ j ∈ S, torusTrimmedMeshCell b.side j (1 / 4)
      T.val * ((b.particles : ℝ) / b.side.val ^ 3) * radius ^ 2 ≤ 4 * γ →
      γ * (S.card : ℝ) * radius ≤ -canonicalStaticFieldPressure b (.hardSphere a) T
        (inner.indicator (fun _ ↦ (1 : ℝ))) (-(ε / radius ^ 2)) →
      ∃ η : Torus b.side → ℝ, Measurable η ∧ (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∉ U, η x = 0) ∧
        (∫ X, Real.exp (-cutFieldSum b (fun x ↦ η x ^ 2) X) ∂canonicalCutLaw b (.hardSphere a) T) ≤
          Real.exp (-(S.card : ℝ) * (γ / (2 * (ε + C)) * radius ^ 3)) := by
  obtain ⟨C, hC, hLaplace⟩ := exists_canonicalColdTrimmedLaplace_of_diagonals
  refine ⟨C, hC, ?_⟩
  intro b a T hZ m hm S ε γ hε radius inner U hTemp hBarrier
  let field := ε / radius ^ 2
  refine hLaplace b a T hZ hm S hε hTemp hBarrier ?_
  intro η hMeas hSmooth hη hGrad hPlateau hSupport
  dsimp only
  intro i
  let s := coldCutGibbsTrial b a T hMeas hSmooth hη (div_nonneg hC.le (sq_nonneg radius)) hGrad zero_le_one hZ
  let u := s.state i
  let w (x : Torus b.side) := field * η x ^ 2
  have hw : Continuous w := ((continuous_of_coldProbeLift b.side hSmooth.continuous).pow 2).const_mul field
  let W : C(Torus b.side, ℝ) := ⟨w, hw⟩
  have hBound (x : Torus b.side) : |w x| ≤ ‖W‖ := by
    change |W x| ≤ ‖W‖
    simpa only [Real.norm_eq_abs] using W.norm_coe_le_norm x
  have hw₀ (x : Torus b.side) : 0 ≤ w x := coldStaticField_nonneg
    (η := η) (div_nonneg hε.le (sq_nonneg radius)) x
  have hField (X : Configuration b) : cutFieldSum b w X = field * cutFieldSum b (fun x ↦ η x ^ 2) X := by
    unfold cutFieldSum w
    rw [Finset.mul_sum]
  have hD := hasDerivWithinAt_staticProbePathDiagonal_hardSphere b a hw hw₀ hBound u
  simp_rw [hField, mul_assoc, integral_const_mul] at hD
  exact hD

end
end BoseEinstein
