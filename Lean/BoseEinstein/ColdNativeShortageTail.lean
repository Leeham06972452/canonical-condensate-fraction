import BoseEinstein.ColdGraphShiftedGeometricRate
import BoseEinstein.ColdNativeOrderedProbability
import BoseEinstein.CanonicalColdDiameterAffine
import BoseEinstein.SparseProbeGrowingReadout

/-! # Joint cold shortage from the sparse quarter-cell and short-arc estimates -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting GoodSiteWitness OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

set_option maxHeartbeats 1600000 in
/-- A one-arc endpoint majorant supplies the physical coefficient of every
degree, with the original bath normalization and factorial. -/
theorem canonicalNativeColdUnorderedScoreCoefficient_le_localizedKernel
    (b : Box) (v : Interaction) (T : Temperature) (k : ℕ) (hk : k ≤ b.particles)
    (α : Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 < r) (hrβ : r < T.val⁻¹ / 2)
    {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F)
    (h : ℝ) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (q : ℝ≥0∞)
    (hBridge : ∀ p, bridgeEndpointKernel (b.withParticles 1) r
      (fun ω ↦ ENNReal.ofReal (Real.exp (F ω) - 1)) p ≤
        q * coldSingletonLocalizedHeatTest b h ψ p) :
    canonicalNativeColdUnorderedScoreCoefficient b v T α r hr hrβ k F ≤
      canonicalColdCloseKernelCoefficient b v T r h ψ q k := by
  let U := coldSingletonLocalizedHeatTest b h ψ
  have hN := Nat.sub_add_cancel hk
  have hUpper := canonicalNativeColdUnorderedScoreCoefficient_le_endpointMajorant b (b.particles - k) k v T α r
    hr hrβ hF (fun p ↦ q * U p) hBridge
  dsimp only at hUpper
  rw [hN] at hUpper
  refine hUpper.trans_eq ?_
  congr 2
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
  simp_rw [show ∀ p : LabelledEndpoints (b.withParticles k),
    canonicalSubperiodRemovedArcKernel b (b.particles - k) k v r (T.val⁻¹ - r) p * q ^ k *
      (∏ i, U (coldSingletonEndpoint (b.withParticles k) p i)) =
      q ^ k * (canonicalSubperiodRemovedArcKernel b (b.particles - k) k v r (T.val⁻¹ - r) p *
        (∏ i, U (coldSingletonEndpoint (b.withParticles k) p i))) from fun _ ↦ by ac_rfl]
  have hEnd (i : Fin k) : Measurable (fun p : LabelledEndpoints (b.withParticles k) ↦
      coldSingletonEndpoint (b.withParticles k) p i) :=
    (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply i).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply i).comp measurable_snd)
  have hIntegrand := (measurable_canonicalSubperiodRemovedArcKernel b (b.particles - k) k v r (T.val⁻¹ - r)).mul
    (Finset.measurable_fun_prod (Finset.univ : Finset (Fin k)) fun i _ ↦
      (measurable_coldSingletonLocalizedHeatTest b h hψ).comp (hEnd i))
  exact lintegral_const_mul _ hIntegrand

set_option maxHeartbeats 1600000 in
/-- The physical large-diameter count has a finite exponential moment from
the Gaussian bridge bound and shifted cut moments of the full and bath sectors. -/
theorem exists_coldPrefixDiameterMoment_le_of_shiftedCuts :
    ∃ (c : ℝ) (G : ℝ≥0∞), 0 < c ∧ G < ∞ ∧
      ∀ (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) {r : ℝ},
      (hr : 0 < r) → (hrβ : r < T.val⁻¹ / 2) → ∀ {U : Set (Torus b.side)}, MeasurableSet U →
      ∀ {R μ : ℝ}, 0 ≤ R → ∀ (d : Torus b.side → ℝ), Measurable d → (∀ x, 0 ≤ d x) →
      (∀ x y, y ∈ U → d x ≤ torusDistance b.side x y) →
      ∀ {θ M A E_N E_A : ℝ}, 0 ≤ θ → θ ≤ 1 / 2 → 0 ≤ M → 0 ≤ A →
      let ψ := fun x ↦ Real.exp (-(c / 4) * d x ^ 2 / r)
      let q := ENNReal.ofReal (Real.exp 4 - 1) * G * ENNReal.ofReal (Real.exp (-c * R ^ 2 / r))
      ENNReal.ofReal (Real.exp (r * μ)) * q ≤ (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal θ →
      (∀ x y, freeTorusHeatKernel b.side (r + r) x y ≤ ENNReal.ofReal M) →
      (∫⁻ x, ENNReal.ofReal (Real.sqrt (ψ x))) ≤ ENNReal.ofReal A →
      0 < interactionPartitionFunction b (.hardSphere a) T →
      (∀ k ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles (b.particles - k)) (.hardSphere a) T) →
      (∫⁻ X, ENNReal.ofReal (Real.exp (θ * cutFieldSum b (fun x ↦ Real.sqrt (ψ x)) X))
        ∂canonicalCutLaw b (.hardSphere a) T) ≤ ENNReal.ofReal (Real.exp E_N) →
      (∀ k ≤ b.particles,
        let B := b.withParticles (b.particles - k)
        (ENNReal.ofReal (Real.exp (-T.val⁻¹ * μ * k)) *
          ((ENNReal.ofReal (interactionPartitionFunction b (.hardSphere a) T))⁻¹ *
            ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T))) *
          (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * θ) * cutFieldSum B (fun x ↦ Real.sqrt (ψ x)) X))
            ∂canonicalCutLaw B (.hardSphere a) T) ≤ ENNReal.ofReal (Real.exp E_A)) →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (4 *
        ((canonicalHalfTestedLabels b (coldOutwardDiameterTest b U R) ω).card : ℝ)))
        ∂(canonicalHalfPathMeasure b (.hardSphere a) T).map
          (configurationPrefix b.particles b.side (canonicalColdArmClock T r hr hrβ))) ≤
        ENNReal.ofReal (Real.exp (max E_N (θ * M * A + 2 * (θ * M) * (θ * A) + E_A) + Real.log 2)) := by
  obtain ⟨c, G, hc, hG, hKernel⟩ := exists_bridgeEndpointKernel_coldOutwardDiameter_le
  refine ⟨c, G, hc, hG, ?_⟩
  intro b a T r hr hrβ U hU R μ hR d hd hd₀ hdU θ M A E_N E_A hθ hθSmall hM hA
    ψ q hCharge hHeat hMass hZ hBath hNormal hAnti
  let α : Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  let E := coldOutwardDiameterTest b U R
  let F := E.indicator (fun _ ↦ (4 : ℝ))
  have hF : Measurable F := measurable_const.indicator (measurableSet_coldOutwardDiameterTest b hU R)
  have hF₀ (ω : ConfigurationPath 1 b.side) : 0 ≤ F ω := indicator_nonneg (fun _ _ ↦ by norm_num) ω
  have hψ : Measurable ψ := (((hd.pow_const 2).const_mul (-(c / 4))).div_const r).exp
  have hψB (x : Torus b.side) : ψ x ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc]) (sq_nonneg _)) hr.le)
  have hW (ω : ConfigurationPath 1 b.side) : ENNReal.ofReal (Real.exp (F ω) - 1) =
      (coldOutwardDiameterTest (b.withParticles 1) U R).indicator (fun _ ↦ ENNReal.ofReal (Real.exp 4 - 1)) ω := by
    change ENNReal.ofReal (Real.exp (E.indicator (fun _ ↦ (4 : ℝ)) ω) - 1) =
      E.indicator (fun _ ↦ ENNReal.ofReal (Real.exp 4 - 1)) ω
    by_cases h : ω ∈ E <;> simp [h]
  have hBridge (p : LabelledEndpoints (b.withParticles 1)) :
      bridgeEndpointKernel (b.withParticles 1) r (fun ω ↦ ENNReal.ofReal (Real.exp (F ω) - 1)) p ≤
        q * coldSingletonLocalizedHeatTest b r ψ p := by
    simp_rw [hW]
    exact hKernel b hr hU hR d hd₀ hdU _ p
  have hCoeff (k : ℕ) (hk : k ≤ b.particles) :=
    (canonicalNativeColdUnorderedScoreCoefficient_le_localizedKernel b (.hardSphere a) T k hk α
      hr hrβ hF r hψ q hBridge).trans <|
    canonicalColdCloseKernelCoefficient_le_shifted_geometric b a T k hk hr
      (hrβ.trans (half_lt_self (inv_pos.mpr T.property))) hr hψ hψB μ q
      hθ hθSmall hM hA hCharge hHeat hMass hZ (hBath k hk) hNormal (hAnti k hk)
  rw [map_canonicalHalfPathMeasure_subperiodPrefix_eq_withDensity b (.hardSphere a) T r hr hrβ]
  simpa only [F, E, canonicalColdArcTotalScore_diameter_eq_count] using
    lintegral_canonicalSubperiodArcDensity_expScore_le_of_geometricCoefficients b (.hardSphere a) T α
      r hr hrβ hF hF₀ _ hCoeff

set_option maxHeartbeats 1700000 in
/-- The joint shortage field on the original lifted hard-sphere law.
The quarter-cell density supplies the lower count and the shifted cut
moments control the charge for the roots lost to large diameter. -/
theorem exists_measure_coldWitness_shortage_le_of_activeDensity_shiftedCuts :
    ∃ (C c : ℝ) (G : ℝ≥0∞), 0 < C ∧ 0 < c ∧ G < ∞ ∧
      ∀ (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature),
      0 < interactionPartitionFunction b (.hardSphere a) T → ∀ {l r : ℝ},
      0 < l → (hr : 0 < r) → l + r = T.val⁻¹ / 2 → ∀ {m : ℕ}, 0 < m →
      ∀ (V : Finset GoodSiteWitness.Position) (hValid : ∀ w ∈ V, ∀ j, w j < m)
        (regularity clearance quota : ℝ) (anchorCap visitorCap : ℕ) {ε μ density : ℝ}, 0 < ε →
      let S := subperiodWitnessSites V hValid
      let radius := torusMeshWidth b.side m
      let U := ⋃ j ∈ S, torusTrimmedMeshCell b.side j (1 / 4)
      let γ := ε * density / 64
      T.val * ((b.particles : ℝ) / b.side.val ^ 3) * radius ^ 2 ≤ 4 * γ →
      3 * quota ≤ γ / (2 * (ε + C)) * radius ^ 3 →
      (∀ j : Fin (b.particles + 1), canonicalFreeEnergy b (.hardSphere a) T -
        μ * ((b.particles : ℝ) - j.val) ≤ canonicalFreeEnergy (b.withParticles j) (.hardSphere a) T) →
      sparseProbeQuarterActiveDensity b (.hardSphere a) T S ε μ density →
      ∀ (d : Torus b.side → ℝ), Measurable d → (∀ x, 0 ≤ d x) →
      (∀ x y, y ∈ U → d x ≤ torusDistance b.side x y) →
      ∀ {θ M A E_N E_A : ℝ}, 0 ≤ θ → θ ≤ 1 / 2 → 0 ≤ M → 0 ≤ A →
      let ψ := fun x ↦ Real.exp (-(c / 4) * d x ^ 2 / r)
      let q := ENNReal.ofReal (Real.exp 4 - 1) * G * ENNReal.ofReal (Real.exp (-c * (radius / 8) ^ 2 / r))
      ENNReal.ofReal (Real.exp (r * μ)) * q ≤ (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal θ →
      (∀ x y, freeTorusHeatKernel b.side (r + r) x y ≤ ENNReal.ofReal M) →
      (∫⁻ x, ENNReal.ofReal (Real.sqrt (ψ x))) ≤ ENNReal.ofReal A →
      max E_N (θ * M * A + 2 * (θ * M) * (θ * A) + E_A) + Real.log 2 ≤ (V.card : ℝ) * quota →
      (∀ k ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles (b.particles - k)) (.hardSphere a) T) →
      (∫⁻ X, ENNReal.ofReal (Real.exp (θ * cutFieldSum b (fun x ↦ Real.sqrt (ψ x)) X))
        ∂canonicalCutLaw b (.hardSphere a) T) ≤ ENNReal.ofReal (Real.exp E_N) →
      (∀ k ≤ b.particles,
        let B := b.withParticles (b.particles - k)
        (ENNReal.ofReal (Real.exp (-T.val⁻¹ * μ * k)) *
          ((ENNReal.ofReal (interactionPartitionFunction b (.hardSphere a) T))⁻¹ *
            ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T))) *
          (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * θ) * cutFieldSum B (fun x ↦ Real.sqrt (ψ x)) X))
            ∂canonicalCutLaw B (.hardSphere a) T) ≤ ENNReal.ofReal (Real.exp E_A)) →
      canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr
        {p | ∀ w ∈ V, subperiodFineSiteTest (m := m)
          (canonicalSubperiodSiteShortageFailure b r radius regularity clearance anchorCap visitorCap quota) p w} ≤
        ENNReal.ofReal (3 * Real.exp (-quota)) ^ V.card := by
  obtain ⟨C, hC, hLaplace⟩ := exists_canonicalColdTrimmedLaplace_of_staticPressure
  obtain ⟨c, G, hc, hG, hMoment⟩ := exists_coldPrefixDiameterMoment_le_of_shiftedCuts
  refine ⟨C, c, G, hC, hc, hG, ?_⟩
  intro b a T hZ l r hl hr ht m hm V hValid regularity clearance quota anchorCap visitorCap ε μ density hε
    S radius U γ hThermal hReserve hSupport hDensity d hd hd₀ hdU θ M A E_N E_A hθ hθSmall hM hA
    ψ q hCharge hHeat hMass hBudget hBath hFull hShifted
  have hrβ : r < T.val⁻¹ / 2 := by linarith only [hl, ht]
  have hRadius : 0 ≤ radius := (div_pos b.side.property (Nat.cast_pos.mpr hm)).le
  have hR : 0 ≤ radius / 8 := div_nonneg hRadius (by norm_num)
  have hU : MeasurableSet U := S.measurableSet_biUnion fun j _ ↦ measurableSet_torusTrimmedMeshCell b.side j _
  have hBarrier := sparseProbeQuarter_pressureBarrier b (.hardSphere a) T hZ hm S hε.le μ density hSupport hDensity
  obtain ⟨η, hηm, hη, hSuppη, hCut⟩ := hLaplace b a T hZ hm S hε hThermal hBarrier
  refine measure_canonicalSubperiodWitness_shortage_le_of_coldPrefix b (.hardSphere a) T hl hr ht hZ hrβ
    hm V hValid regularity clearance quota anchorCap visitorCap le_rfl ?_ ?_
  · refine ⟨η, hηm, hη, hSuppη, hCut.trans (Real.exp_le_exp.mpr ?_)⟩
    rw [card_subperiodWitnessSites V hValid]
    change -(V.card : ℝ) * (γ / (2 * (ε + C)) * radius ^ 3) ≤ -(3 * ((V.card : ℝ) * quota))
    linarith only [mul_le_mul_of_nonneg_left hReserve (Nat.cast_nonneg V.card : 0 ≤ (V.card : ℝ))]
  · exact (hMoment b a T hr hrβ hU hR d hd hd₀ hdU hθ hθSmall hM hA hCharge hHeat hMass
        hZ hBath hFull hShifted).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hBudget))

end
end BoseEinstein
