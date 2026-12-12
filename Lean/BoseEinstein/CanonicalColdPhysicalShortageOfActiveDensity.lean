import BoseEinstein.CanonicalColdPhysicalShortage
import BoseEinstein.CanonicalColdPhysicalShortageAffine
import BoseEinstein.SparseFieldRepulsivePressureBarrier

/-! Joint physical cold mark shortage from the tilted active-sector density. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting GoodSiteWitness OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

/-- A lower density bound in the quarter-cells of an active tilted sector
supplies the short-mark shortage estimate on the actual subperiod law. -/
theorem exists_measure_subperiodWitness_shortage_le_cold_of_activeDensity {D q : ℝ}
    (hD : 0 ≤ D) (hq : 0 < q) :
    ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature),
      0 < interactionPartitionFunction b (.hardSphere a) T → ∀ {l r : ℝ},
      0 < l → (hr : 0 < r) → l + r = T.val⁻¹ / 2 → ∀ {m : ℕ}, 0 < m →
      ∀ (V : Finset GoodSiteWitness.Position) (hValid : ∀ w ∈ V, ∀ j, w j < m)
        (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ) {ε : ℝ} (μ d : ℝ),
      0 < ε → radius = torusMeshWidth b.side m → radius / 8 < b.side.val / 2 → r ≤ t₀ * radius ^ 2 →
      (∀ k, canonicalHalfFactorialPathMeasure b (.hardSphere a) T k ≤
        ENNReal.ofReal D ^ k • freePathLaw k b.side (T.val⁻¹ / 2)) →
      T.val * ((b.particles : ℝ) / b.side.val ^ 3) * radius ^ 2 ≤ 4 * (ε * d / 64) →
      3 * q ≤ (ε * d / 64) / (2 * (ε + C)) →
      let U := coldProbeHalfRegion b.side (subperiodWitnessSites V hValid) (torusMeshCenter b.side) (radius / 4)
      let f := U.indicator (fun _ ↦ (1 : ℝ))
      let field := ε / radius ^ 2
      (∀ j : Fin (b.particles + 1),
        canonicalFreeEnergy b (.hardSphere a) T - μ * ((b.particles : ℝ) - j.val) ≤
          canonicalFreeEnergy (b.withParticles j) (.hardSphere a) T) →
      (∀ j : Fin (b.particles + 1),
        staticFieldMaxSectorRatio b (.hardSphere a) T f (-field) μ =
          staticFieldSectorRatio b (.hardSphere a) T f (-field) μ j →
        d * (volume : Measure (Torus b.side)).real U ≤ ∫ x, f x *
          (canonicalStaticFieldCutOneBodyDensity (b.withParticles j) (.hardSphere a) T f (-field) x).toReal) →
      canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr
        {p | ∀ w ∈ V, subperiodFineSiteTest (m := m)
          (canonicalSubperiodSiteShortageFailure b r radius regularity clearance anchorCap visitorCap
            (q * radius ^ 3)) p w} ≤ ENNReal.ofReal (3 * Real.exp (-(q * radius ^ 3))) ^ V.card := by
  obtain ⟨C, t₀, hC, ht₀, hTail⟩ := exists_measure_subperiodWitness_shortage_le_cold_of_staticPressure hD hq
  refine ⟨C, t₀, hC, ht₀, ?_⟩
  intro b a T hZ l r hl hr ht m hm V hValid radius regularity clearance anchorCap visitorCap ε μ d
    hε hWidth hSide hTime hDom hTemp hScale U f field hSupport hDensity
  refine hTail b a T hZ hl hr ht hm V hValid radius regularity clearance anchorCap visitorCap
    hε hWidth hSide hTime hDom hTemp hScale ?_
  subst radius
  have hB := coldProbeQuarterCells_pressureBarrier_of_activeDensities b (.hardSphere a) T hZ hm
    (subperiodWitnessSites V hValid) hε.le μ d hSupport hDensity
  rwa [card_subperiodWitnessSites V hValid] at hB

/-- The active-sector density lower bound also yields the physical shortage
estimate under the localized affine moments of the cold marked arms. -/
theorem exists_measure_subperiodWitness_shortage_le_cold_of_affineActiveDensity :
    ∃ (C c : ℝ) (G : ℝ≥0∞), 0 < C ∧ 0 < c ∧ G < ∞ ∧
      ∀ (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature),
      0 < interactionPartitionFunction b (.hardSphere a) T → ∀ {l r : ℝ},
      0 < l → (hr : 0 < r) → l + r = T.val⁻¹ / 2 → ∀ {m : ℕ}, 0 < m →
      ∀ (V : Finset GoodSiteWitness.Position) (hValid : ∀ w ∈ V, ∀ j, w j < m)
        (regularity clearance quota Y : ℝ) (anchorCap visitorCap : ℕ) {ε : ℝ} (μ ρlower : ℝ), 0 < ε →
      let S := subperiodWitnessSites V hValid
      let radius := torusMeshWidth b.side m
      let U := ⋃ j ∈ S, torusTrimmedMeshCell b.side j (1 / 4)
      let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
      let f := inner.indicator (fun _ ↦ (1 : ℝ))
      let field := ε / radius ^ 2
      let γ := ε * ρlower / 64
      radius / 8 < b.side.val / 2 → T.val * ((b.particles : ℝ) / b.side.val ^ 3) * radius ^ 2 ≤ 4 * γ →
      3 * quota ≤ γ / (2 * (ε + C)) * radius ^ 3 →
      (∀ j : Fin (b.particles + 1),
        canonicalFreeEnergy b (.hardSphere a) T - μ * ((b.particles : ℝ) - j.val) ≤
          canonicalFreeEnergy (b.withParticles j) (.hardSphere a) T) →
      (∀ j : Fin (b.particles + 1),
        staticFieldMaxSectorRatio b (.hardSphere a) T f (-field) μ =
          staticFieldSectorRatio b (.hardSphere a) T f (-field) μ j →
        ρlower * (volume : Measure (Torus b.side)).real inner ≤ ∫ x, f x *
          (canonicalStaticFieldCutOneBodyDensity (b.withParticles j) (.hardSphere a) T f (-field) x).toReal) →
      Y + Real.log 2 ≤ (V.card : ℝ) * quota →
      (∀ k ≤ b.particles, 0 < partitionFunction (hardSphereEigenenergy (b.withParticles (b.particles - k)) a) T) →
      ∀ (d : Torus b.side → ℝ), Measurable d → (∀ x, 0 ≤ d x) →
      (∀ x y, y ∈ U → d x ≤ torusDistance b.side x y) →
      let ψ := fun x ↦ Real.exp (-(c / 4) * d x ^ 2 / r)
      let q := ENNReal.ofReal (Real.exp 4 - 1) * G * ENNReal.ofReal (Real.exp (-c * (radius / 16) ^ 2 / r))
      (∀ k ≤ b.particles, ∀ g : Torus b.side → ColdTorusL2 b.side,
        (∀ x, g x =ᵐ[volume] fun y ↦ (coldLocalizedHeatFeature b.side r ψ y x : ℂ)) →
        (k.factorial : ℝ≥0∞)⁻¹ * q ^ k * ∫⁻ x : Configuration (b.withParticles k),
          ENNReal.ofReal (coldSmearedProductAffineMoment b (b.particles - k) k a T r (fun i ↦ g (x i))) ≤
            ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp Y)) →
      canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr
        {p | ∀ w ∈ V, subperiodFineSiteTest (m := m)
          (canonicalSubperiodSiteShortageFailure b r radius regularity clearance anchorCap visitorCap quota) p w} ≤
        ENNReal.ofReal (3 * Real.exp (-quota)) ^ V.card := by
  obtain ⟨C, c, G, hC, hc, hG, hTail⟩ := exists_measure_subperiodWitness_shortage_le_cold_of_affinePressure
  refine ⟨C, c, G, hC, hc, hG, ?_⟩
  intro b a T hZ l r hl hr ht m hm V hValid regularity clearance quota Y anchorCap visitorCap ε μ ρlower hε
    S radius U inner f field γ hSide hTemp hScale hSupport hDensity
  refine hTail b a T hZ hl hr ht hm V hValid regularity clearance quota Y anchorCap visitorCap
    (γ := γ) hε hSide hTemp hScale ?_
  have hB := coldProbeQuarterCells_pressureBarrier_of_activeDensities b (.hardSphere a) T hZ hm
    S hε.le μ ρlower hSupport hDensity
  rwa [card_subperiodWitnessSites V hValid] at hB

end
end BoseEinstein
