import BoseEinstein.CanonicalColdDiameterAffine

/-! Geometric physical Gibbs heat moments give the needed cold diameter moment. -/
namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

set_option maxHeartbeats 1250000 in
/-- The finite physical cold diameter moment is controlled by the
integrated two-ended affine heat moments of the actual Gibbs sectors. -/
theorem exists_lintegral_canonicalColdArc_diameterCount_le_affine :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C < ∞ ∧ ∀ (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
      {r : ℝ}, (hr : 0 < r) → (hrβ : r < T.val⁻¹ / 2) → ∀ {A : Set (Torus b.side)}, MeasurableSet A →
      ∀ {R : ℝ}, 0 ≤ R → ∀ (d : Torus b.side → ℝ), Measurable d → (∀ x, 0 ≤ d x) →
      (∀ x y, y ∈ A → d x ≤ torusDistance b.side x y) → ∀ {z : ℝ}, 0 ≤ z → ∀ Y : ℝ,
      0 < partitionFunction (hardSphereEigenenergy b a) T →
      (∀ k ≤ b.particles, 0 < partitionFunction (hardSphereEigenenergy (b.withParticles (b.particles - k)) a) T) →
      let ψ := fun x ↦ Real.exp (-(c / 4) * d x ^ 2 / r)
      let q := ENNReal.ofReal (Real.exp z - 1) * C * ENNReal.ofReal (Real.exp (-c * R ^ 2 / r))
      (∀ k ≤ b.particles, ∀ g : Torus b.side → ColdTorusL2 b.side,
        (∀ x, g x =ᵐ[volume] fun y ↦ (coldLocalizedHeatFeature b.side r ψ y x : ℂ)) →
        (k.factorial : ℝ≥0∞)⁻¹ * q ^ k * ∫⁻ x : Configuration (b.withParticles k),
          ENNReal.ofReal (coldSmearedProductAffineMoment b (b.particles - k) k a T r (fun i ↦ g (x i))) ≤
            ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp Y)) →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (z *
          ((canonicalHalfTestedLabels b (coldOutwardDiameterTest b A R) ω).card : ℝ)))
          ∂(freePathLaw b.particles b.side r).withDensity (canonicalColdArcDensity b a T r)) ≤
        ENNReal.ofReal (Real.exp (Y + Real.log 2)) := by
  obtain ⟨c, C, hc, hC, hCoeff⟩ := exists_canonicalColdDiameterCoefficient_le_affineHeatMoment
  refine ⟨c, C, hc, hC, ?_⟩
  intro b a T r hr hrβ A hA R hR d hdMeas hd₀ hd z hz Y hZ hZBath ψ q hAffine
  let α : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let E := coldOutwardDiameterTest b A R
  let F := E.indicator (fun _ ↦ z)
  have hF : Measurable F := measurable_const.indicator (measurableSet_coldOutwardDiameterTest b hA R)
  have hF₀ (ω : ConfigurationPath 1 b.side) : 0 ≤ F ω := indicator_nonneg (fun _ _ ↦ hz) ω
  have hGeo (k : ℕ) (hk : k ≤ b.particles) :
      canonicalColdUnorderedScoreCoefficient b a T α r hr hrβ k F ≤
        ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp Y) := by
    have hN : b.particles - k + k = b.particles := Nat.sub_add_cancel hk
    have hFull : 0 < partitionFunction (hardSphereEigenenergy (b.withParticles (b.particles - k + k)) a) T := by
      rw [hN]
      exact hZ
    obtain ⟨g, hg, hMajorant⟩ := hCoeff b (b.particles - k) k a T α hr hrβ hA hR d hdMeas hd₀ hd z
      (hZBath k hk) hFull
    have hUpper := hAffine k hk g hg
    have hLhs : canonicalColdUnorderedScoreCoefficient (b.withParticles (b.particles - k + k)) a T α r hr hrβ k
        ((coldOutwardDiameterTest (b.withParticles (b.particles - k + k)) A R).indicator (fun _ ↦ z)) =
          canonicalColdUnorderedScoreCoefficient b a T α r hr hrβ k F := by
      rw [hN]
    rw [hLhs] at hMajorant
    exact hMajorant.trans hUpper
  have hExp := lintegral_canonicalColdArcDensity_expScore_le_of_geometricCoefficients b a T α r hr hrβ hF hF₀ Y hGeo
  simpa only [F, E, canonicalColdArcTotalScore_diameter_eq_count] using hExp

end
end BoseEinstein
