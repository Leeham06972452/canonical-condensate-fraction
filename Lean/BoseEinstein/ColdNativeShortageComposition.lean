import BoseEinstein.ColdNativeShortageMesh
import BoseEinstein.ColdNativeUpperSitePressure
import BoseEinstein.ColdNativeBoundedNegativePressure
import BoseEinstein.CanonicalColdPhysicalTrimmedLaplace
import BoseEinstein.ColdNativeEndpoint

/-! The shifted graph bound for the physical diameter losses in the two physical interactions. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical Topology

open GoodSiteWitness
open private coldCutSectorFugacityRatio_removed_eq from BoseEinstein.ColdNativePhysicalPositiveCut

noncomputable section

set_option maxHeartbeats 2100000 in
/-- The genuine short-prefix diameter count in the trimmed fine mesh has
the exponential moment needed by the joint physical shortage test. A
single shifted sparse-cut estimate controls both ends of every degree. -/
theorem exists_eventually_coldNativePrefixDiameterMoment_le_sparseCuts {quotaDensity : ℝ}
    (hQuota : 0 < quotaDensity) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ (b : Box) (v : Interaction) (T : Temperature) {m : ℕ}, 0 < m →
      ∀ (S : Finset (Child m)) [Nonempty S] (μ : ℝ),
      let center := fun i : S ↦ torusMeshCenter b.side i.val
      let radius := torusMeshWidth b.side m
      let r := t * radius ^ 2
      let U := ⋃ j ∈ S, torusTrimmedMeshCell b.side j (1 / 4)
      let N := (S.card : ℝ) * radius ^ 3
      1 ≤ radius → (hr : 0 < r) → (hrβ : r < T.val⁻¹ / 2) → r * μ ≤ 1 →
      2 * Real.log 2 ≤ quotaDensity * radius ^ 3 →
      0 < interactionPartitionFunction b v T →
      (∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) v T) →
      (∀ j ≤ b.particles,
        let B := b.withParticles j
        ENNReal.ofReal (coldCutSectorFugacityRatio b v T μ j) *
          (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * t ^ 2 * D) * cutFieldSum B
            (sparseTorusEnvelopeReal b.side radius center) X)) ∂canonicalCutLaw B v T) ≤
              ENNReal.ofReal (Real.exp (quotaDensity / 4 * N))) →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (4 *
        ((canonicalHalfTestedLabels b (coldOutwardDiameterTest b U (radius / 8)) ω).card : ℝ)))
        ∂(canonicalHalfPathMeasure b v T).map
          (configurationPrefix b.particles b.side (canonicalColdArmClock T r hr hrβ))) ≤
        ENNReal.ofReal (Real.exp (quotaDensity * N)) := by
  obtain ⟨c, G, hc, hG, hKernel⟩ := exists_bridgeEndpointKernel_coldOutwardDiameter_le
  obtain ⟨H, hH, hMesh⟩ := exists_coldShortageMeshProfile_bounds hc
  let D := Real.exp (2 + 1 / (4 * ((c / 8) / 1)))
  let A₀ := D * 6 ^ 3
  have hD : 0 < D := Real.exp_pos _
  have hA₀ : 0 ≤ A₀ := mul_nonneg hD.le (by norm_num)
  have hTime : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine ⟨D, hD, ?_⟩
  filter_upwards [hTime.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_coldShortageMesh_charge_le hc hG,
    eventually_coldShortageMesh_graphCost_le hH hA₀ (by positivity : 0 < quotaDensity / 4)]
      with t htSmall hCharge hGraph
  intro b v T m hm S hS μ center radius r U N hRadius hr hrβ hSlope hLog hZ hBath hCut
  have hR₀ : 0 < radius := zero_lt_one.trans_le hRadius
  have hrR : r ≤ radius ^ 2 / 2 := (mul_le_mul_of_nonneg_right htSmall.le (sq_nonneg radius)).trans_eq (by ring)
  have hrScale : r ≤ 1 * radius ^ 2 := by linarith only [hrR, sq_nonneg radius]
  let d := coldCoverDistance b.side (2 * radius) center
  let ψ := coldCoverGaussianProfile b.side center (2 * radius) (c / 4) r
  let M := H / (Real.sqrt (r + r)) ^ 3
  let A := D * ((S.card : ℝ) * (6 * radius) ^ 3)
  let E := quotaDensity / 4 * N
  have hN₀ : 0 ≤ N := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hR₀.le _)
  have hS₁ : (1 : ℝ) ≤ S.card := by
    obtain ⟨j⟩ := hS
    exact_mod_cast Finset.card_pos.mpr ⟨j.val, j.property⟩
  have hLogBudget : Real.log 2 ≤ quotaDensity / 2 * N := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS₁ (pow_nonneg hR₀.le 3)) hQuota.le
    simp only [one_mul] at h
    change quotaDensity * radius ^ 3 ≤ quotaDensity * N at h
    linarith only [h, hLog]
  obtain ⟨_, hd₀, hdU, hM, _, hHeat, _, _⟩ := hMesh b.side hm S hr hrR
  have hGraphBudget : t ^ 2 * M * A + 2 * (t ^ 2 * M) * (t ^ 2 * A) ≤ E := by
    have hA : A = A₀ * N := by dsimp only [A, A₀, N]; ring
    rw [hA]
    exact hGraph.2 hRadius hN₀
  let Q := ENNReal.ofReal (Real.exp 4 - 1) * G * ENNReal.ofReal (Real.exp (-c * (radius / 8) ^ 2 / r))
  let α : Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  let test := coldOutwardDiameterTest b U (radius / 8)
  let F := test.indicator (fun _ ↦ (4 : ℝ))
  have hU : MeasurableSet U := S.measurableSet_biUnion fun j _ ↦ measurableSet_torusTrimmedMeshCell b.side j _
  have hF : Measurable F := measurable_const.indicator (measurableSet_coldOutwardDiameterTest b hU _)
  have hF₀ (ω : ConfigurationPath 1 b.side) : 0 ≤ F ω := indicator_nonneg (fun _ _ ↦ by norm_num) ω
  have hW (ω : ConfigurationPath 1 b.side) : ENNReal.ofReal (Real.exp (F ω) - 1) =
      (coldOutwardDiameterTest (b.withParticles 1) U (radius / 8)).indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp 4 - 1)) ω := by
    change ENNReal.ofReal (Real.exp (test.indicator (fun _ ↦ (4 : ℝ)) ω) - 1) =
      test.indicator (fun _ ↦ ENNReal.ofReal (Real.exp 4 - 1)) ω
    by_cases h : ω ∈ test <;> simp [h]
  have hBridge (p : LabelledEndpoints (b.withParticles 1)) :
      bridgeEndpointKernel (b.withParticles 1) r (fun ω ↦ ENNReal.ofReal (Real.exp (F ω) - 1)) p ≤
        Q * coldSingletonLocalizedHeatTest b r ψ p := by
    simp_rw [hW]
    exact hKernel b hr hU (div_nonneg hR₀.le (by norm_num)) d hd₀ hdU _ p
  have hHalfShape : c / 4 / 2 = c / 8 := by ring
  have hβ : r < T.val⁻¹ := hrβ.trans (half_lt_self (inv_pos.mpr T.property))
  have hDegree : ∀ k ≤ b.particles, canonicalColdCloseKernelCoefficient b v T r r ψ Q k ≤
      ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp (t ^ 2 * M * A + 2 * (t ^ 2 * M) * (t ^ 2 * A) + E)) := by
    cases v with
    | hardSphere a =>
      simpa only [ψ, A, D, hHalfShape, Fintype.card_coe] using
        canonicalColdCloseKernelCoefficient_le_shifted_sparseCover b a T center hr hβ hr
          (by positivity : 0 < c / 4) (by norm_num : (0 : ℝ) < 1) hr hR₀ hrScale 2 μ Q
          (E := E) (sq_nonneg t) hGraph.1 hM (hCharge hR₀ hSlope) hHeat hZ hBath
          (by simpa only [hHalfShape] using hCut)
    | bounded w =>
      simpa only [ψ, A, D, hHalfShape, Fintype.card_coe] using
        canonicalBoundedColdCloseKernelCoefficient_le_shifted_sparseCover b w T center hr hβ hr
          (by positivity : 0 < c / 4) (by norm_num : (0 : ℝ) < 1) hr hR₀ hrScale 2 μ Q
          (E := E) (sq_nonneg t) hGraph.1 hM (hCharge hR₀ hSlope) hHeat
          (by simpa only [hHalfShape] using hCut)
  have hψ : Measurable ψ := measurable_coldCoverGaussianProfile b.side center (2 * radius) (c / 4) r
  have hMoment := lintegral_canonicalNativeColdArcScore_le_of_closeKernelGeometric b v T α
    hr hrβ hF hF₀ r hψ Q hBridge _ hDegree
  rw [map_canonicalHalfPathMeasure_subperiodPrefix_eq_withDensity b v T r hr hrβ]
  refine (show _ ≤ ENNReal.ofReal (Real.exp (t ^ 2 * M * A + 2 * (t ^ 2 * M) * (t ^ 2 * A) + E + Real.log 2))
    from by simpa only [F, test, canonicalColdArcTotalScore_diameter_eq_count] using hMoment).trans ?_
  apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  dsimp only [E] at hGraphBudget ⊢
  linarith only [hGraphBudget, hLogBudget]

set_option maxHeartbeats 1500000 in
/-- The active quarter-cell pressure forces a negative Laplace bound at
either physical time cut on the concentric half-cells. -/
theorem exists_canonicalNativeColdTrimmedLaplace_of_staticPressure :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Box) (v : Interaction) (T : Temperature),
      0 < interactionPartitionFunction b v T → ∀ {m : ℕ},
      0 < m → ∀ (S : Finset (Child m)) {ε γ : ℝ}, 0 < ε →
      let radius := torusMeshWidth b.side m
      let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
      let U := ⋃ j ∈ S, torusTrimmedMeshCell b.side j (1 / 4)
      T.val * ((b.particles : ℝ) / b.side.val ^ 3) * radius ^ 2 ≤ 4 * γ →
      γ * (S.card : ℝ) * radius ≤ -canonicalStaticFieldPressure b v T
        (inner.indicator (fun _ ↦ (1 : ℝ))) (-(ε / radius ^ 2)) →
      ∃ η : Torus b.side → ℝ, Measurable η ∧ (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∉ U, η x = 0) ∧
        (∫ X, Real.exp (-cutFieldSum b (fun x ↦ η x ^ 2) X) ∂canonicalCutLaw b v T) ≤
          Real.exp (-(S.card : ℝ) * (γ / (2 * (ε + C)) * radius ^ 3)) := by
  obtain ⟨C₁, hC₁, hHard⟩ := exists_canonicalColdTrimmedLaplace_of_staticPressure
  obtain ⟨C₂, hC₂, hBounded⟩ := exists_canonicalBoundedColdTrimmedLaplace_of_staticPressure
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans_le (le_max_left _ _), ?_⟩
  intro b v T hZ m hm S ε γ hε radius inner U hTemp hBarrier
  have hγ : 0 ≤ γ := by
    have h := (show 0 ≤ T.val * ((b.particles : ℝ) / b.side.val ^ 3) * radius ^ 2 by
      exact mul_nonneg (mul_nonneg T.property.le (div_nonneg (Nat.cast_nonneg _)
        (pow_nonneg b.side.property.le _))) (sq_nonneg _)).trans hTemp
    linarith only [h]
  have hExp {D : ℝ} (hD₀ : 0 < D) (hD : D ≤ C) :
      Real.exp (-(S.card : ℝ) * (γ / (2 * (ε + D)) * radius ^ 3)) ≤
        Real.exp (-(S.card : ℝ) * (γ / (2 * (ε + C)) * radius ^ 3)) := by
    have hRadius : 0 ≤ radius := div_nonneg b.side.property.le (Nat.cast_nonneg m)
    have hDenom := mul_le_mul_of_nonneg_left (add_le_add_right hD ε) (by norm_num : (0 : ℝ) ≤ 2)
    have hSlope := div_le_div_of_nonneg_left hγ (mul_pos (by norm_num) (add_pos hε hD₀)) hDenom
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right hSlope (pow_nonneg hRadius _))
      (neg_nonpos.mpr (Nat.cast_nonneg _))
  cases v with
  | hardSphere a =>
    obtain ⟨η, hηm, hη, hU, h⟩ := hHard b a T hZ hm S hε hTemp hBarrier
    exact ⟨η, hηm, hη, hU, h.trans (hExp hC₁ (le_max_left _ _))⟩
  | bounded w =>
    obtain ⟨η, hηm, hη, hU, h⟩ := hBounded b w T hm S hε hTemp hBarrier
    exact ⟨η, hηm, hη, hU, h.trans (hExp hC₂ (le_max_right _ _))⟩

set_option maxHeartbeats 1400000 in
/-- An active quarter-cell density and the shifted sparse-cut estimates
control the actual interacting shortage at the chosen witness sites. -/
theorem exists_eventually_coldNativeWitness_shortage_le_of_shiftedCuts :
    ∃ C : ℝ, 0 < C ∧ ∀ {quotaDensity : ℝ}, 0 < quotaDensity →
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ (b : Box) (v : Interaction) (T : Temperature) {m : ℕ}, 0 < m →
      ∀ (V : Finset GoodSiteWitness.Position) (hValid : ∀ w' ∈ V, ∀ j, w' j < m)
        (regularity clearance : ℝ) (anchorCap visitorCap : ℕ) {ε μ density : ℝ}, 0 < ε →
      let S := subperiodWitnessSites V hValid
      let center := fun i : S ↦ torusMeshCenter b.side i.val
      let radius := torusMeshWidth b.side m
      let r := t * radius ^ 2
      let l := T.val⁻¹ / 2 - r
      let γ := ε * density / 64
      let quota := quotaDensity * radius ^ 3
      1 ≤ radius → (hr : 0 < r) → 0 < l → r * μ ≤ 1 →
      T.val * ((b.particles : ℝ) / b.side.val ^ 3) * radius ^ 2 ≤ 4 * γ →
      3 * quotaDensity ≤ γ / (2 * (ε + C)) → 2 * Real.log 2 ≤ quota →
      0 < interactionPartitionFunction b v T →
      (∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) v T) →
      (∀ j ≤ b.particles, canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j) ≤
        canonicalFreeEnergy (b.withParticles j) v T) →
      sparseProbeQuarterActiveDensity b v T S ε μ density →
      (∀ k ≤ b.particles,
        let B := b.withParticles (b.particles - k)
        ENNReal.ofReal (canonicalShiftedRemovalActivity b v T μ k) *
          (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * t ^ 2 * D) * cutFieldSum B
            (sparseTorusEnvelopeReal b.side radius center) X)) ∂canonicalCutLaw B v T) ≤
              ENNReal.ofReal (Real.exp (quotaDensity / 4 * ((S.card : ℝ) * radius ^ 3)))) →
      canonicalSubperiodLiftedMeasure b v T l hr
        {p | ∀ w' ∈ V, subperiodFineSiteTest (m := m)
          (canonicalSubperiodSiteShortageFailure b r radius regularity clearance anchorCap visitorCap quota) p w'} ≤
        ENNReal.ofReal (3 * Real.exp (-quota)) ^ V.card := by
  obtain ⟨C, hC, hNegative⟩ := exists_canonicalNativeColdTrimmedLaplace_of_staticPressure
  refine ⟨C, hC, ?_⟩
  intro quotaDensity hQuota
  obtain ⟨D, hD, hDiameter⟩ := exists_eventually_coldNativePrefixDiameterMoment_le_sparseCuts hQuota
  refine ⟨D, hD, ?_⟩
  filter_upwards [hDiameter] with t ht
  intro b v T m hm V hValid regularity clearance anchorCap visitorCap ε μ density hε
    S center radius r l γ quota hRadius hr hl hSlope hThermal hReserve hLog hZ hBath hSupport hActive hCut
  let law := canonicalSubperiodLiftedMeasure b v T l hr
  have hClock : l + r = T.val⁻¹ / 2 := sub_add_cancel _ _
  have hrβ : r < T.val⁻¹ / 2 := sub_pos.mp hl
  let _ : IsProbabilityMeasure law := isProbabilityMeasure_canonicalSubperiodLiftedMeasure b v T hl hr hClock hZ
  by_cases hV : V.Nonempty
  · have hCard : S.card = V.card := card_subperiodWitnessSites V hValid
    let _ : Nonempty S := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (hCard.symm ▸ Finset.card_pos.mpr hV)
      exact ⟨⟨i, hi⟩⟩
    let P (j : ℕ) : Prop :=
      let B := b.withParticles j
      ENNReal.ofReal (coldCutSectorFugacityRatio b v T μ j) *
        (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * t ^ 2 * D) * cutFieldSum B
          (sparseTorusEnvelopeReal b.side radius center) X)) ∂canonicalCutLaw B v T) ≤
            ENNReal.ofReal (Real.exp (quotaDensity / 4 * ((S.card : ℝ) * radius ^ 3)))
    have hCut' (j : ℕ) (hj : j ≤ b.particles) : P j := by
      have hk : b.particles - j ≤ b.particles := Nat.sub_le _ _
      have h : P (b.particles - (b.particles - j)) := by
        unfold P
        rw [coldCutSectorFugacityRatio_removed_eq b v T μ hk]
        exact hCut (b.particles - j) hk
      exact Nat.sub_sub_self hj ▸ h
    have hMoment := ht b v T hm S μ hRadius hr hrβ hSlope hLog hZ hBath hCut'
    have hBarrier := sparseProbeQuarter_pressureBarrier b v T hZ hm S hε.le μ density
      (fun j ↦ hSupport j.val (Nat.le_of_lt_succ j.isLt)) hActive
    obtain ⟨η, hηm, hη, hSuppη, hLaplace⟩ := hNegative b v T hZ hm S hε hThermal hBarrier
    refine measure_canonicalSubperiodWitness_shortage_le_of_coldPrefix b v T hl hr hClock hZ hrβ
      hm V hValid regularity clearance quota anchorCap visitorCap le_rfl ?_ ?_
    · refine ⟨η, hηm, hη, hSuppη, hLaplace.trans (Real.exp_le_exp.mpr ?_)⟩
      rw [hCard]
      change -(V.card : ℝ) * (γ / (2 * (ε + C)) * radius ^ 3) ≤ -(3 * ((V.card : ℝ) * quota))
      have h := mul_le_mul_of_nonneg_right hReserve (pow_nonneg (zero_le_one.trans hRadius) 3)
      dsimp only [quota]
      linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg V.card : 0 ≤ (V.card : ℝ))]
    · have hId : quotaDensity * ((S.card : ℝ) * radius ^ 3) = (V.card : ℝ) * quota := by
        rw [hCard]; dsimp only [quota]; ring
      rwa [hId] at hMoment
  · rw [Finset.not_nonempty_iff_eq_empty.mp hV, Finset.card_empty, pow_zero]
    exact prob_le_one


set_option maxHeartbeats 2500000 in
/-- On the actual rounded cold mesh, the shortage field for both interactions
follows from the two physical sparse field estimates. Positive shifted cut
moments come from the ordered cut theorem on the same balanced witness. -/
theorem exists_eventually_coldNativeWitness_shortage_le_of_sparsePressure
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 0 < base) (ζ : ℝ) {gain massDensity ε density : ℝ}
    (hGain : 0 < gain) (hε : 0 < ε) (hDensity : 0 < density)
    (coarseMultiplier : ℝ := 4) :
    ∃ quotaDensity > (0 : ℝ), ∀ {p : ℝ≥0∞}, 0 < p → p ≤ 1 → ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      let f := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let K := densityDilationHealingLength v (hρ i)
      let μ := 108 / rescaledKineticCoefficient * f.scatteringLength
      ∀ mesh : RoundedCondensateMesh (base : ℝ) (coarseMultiplier * K) nominal b.side.val,
        let m := mesh.siteCount
        let R := torusMeshWidth b.side m
        let r := t * R ^ 2
        let l := τ.val⁻¹ / 2 - r
        let u := f.scatteringLength
        let n := base ^ mesh.coarseLevel
        let L := base ^ mesh.fineLevel
        let quota := quotaDensity * R ^ 3
        ∀ (hr : 0 < r) (anchorCap visitorCap : ℕ)
          (V : Finset GoodSiteWitness.Position), BalancedPeriodicSites n L (4 * K / R) ζ V →
          ∀ (hValid : ∀ x ∈ V, ∀ j, x j < m),
          let S := subperiodWitnessSites V hValid
          coldNativeUpperSparsePressureBound b f τ S gain μ massDensity →
          sparseProbeQuarterActiveDensity b f τ S ε μ density →
          canonicalSubperiodLiftedMeasure b f τ l hr
            {x | ∀ z ∈ V, subperiodFineSiteTest (m := m)
              (canonicalSubperiodSiteShortageFailure b r R u (u ^ (1 / 16 : ℝ)) anchorCap visitorCap quota) x z} ≤
            p ^ V.card := by
  let F (i : ℕ) := v.densityDilation (hρ i)
  let temp (i : ℕ) := densityDilationTemperature (hρ i) (T i)
  let K' (i : ℕ) := densityDilationHealingLength v (hρ i)
  let μ' (i : ℕ) := 108 / rescaledKineticCoefficient * (F i).scatteringLength
  obtain ⟨C, hC, hTail⟩ := exists_eventually_coldNativeWitness_shortage_le_of_shiftedCuts
  let γ := ε * density / 64
  let q := γ / (6 * (ε + C))
  have hγ : 0 < γ := div_pos (mul_pos hε hDensity) (by norm_num)
  have hq : 0 < q := div_pos hγ (mul_pos (by norm_num) (add_pos hε hC))
  have hReserve : 3 * q ≤ γ / (2 * (ε + C)) := by
    apply le_of_eq
    dsimp only [q]
    field_simp [(add_pos hε hC).ne']
    norm_num
  obtain ⟨D, hD, hTime⟩ := hTail hq
  obtain ⟨cut, hCut, hCutOrdered⟩ := exists_eventually_canonicalColdSparseCut_of_pressure v ρ T hρ hρ₀ hCold
    (A := 54) (by norm_num) ζ hGain
  let charge (t : ℝ) := 2 * t ^ 2 * D
  have hId : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hCharge : Tendsto charge (𝓝[>] 0) (𝓝 0) := by
    simpa only [charge, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_mul] using
      ((hId.pow 2).const_mul 2).mul_const D
  have hExp : Tendsto (fun t ↦ 2 * Real.exp 1 * charge t * massDensity) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hCharge.const_mul (2 * Real.exp 1)).mul_const massDensity
  have hK := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  have hβ : Tendsto (fun i ↦ (temp i).val⁻¹) atTop atTop :=
    tendsto_nativeInverseTemperature_atTop_of_reducedTemperature_zero ρ T hρ hCold
  have hTemp : Tendsto (fun i ↦ (temp i).val) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inv_inv] using tendsto_inv_atTop_zero.comp hβ
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ le_rfl zero_lt_one hCold
  have hFree := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀ le_rfl zero_lt_one hCold
  have hu : Tendsto (fun i ↦ (F i).scatteringLength) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [F, Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const v.scatteringLength
  have hμ : Tendsto μ' atTop (𝓝 0) := by
    simpa only [μ', mul_zero] using hu.const_mul (108 / rescaledKineticCoefficient)
  have hQuotaRate : Tendsto (fun nominal : ℝ ↦ q * nominal ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).const_mul_atTop hq
  refine ⟨q, hq, ?_⟩
  intro p hp hp₁
  have hpFin : p ≠ ∞ := ne_of_lt (hp₁.trans_lt ENNReal.one_lt_top)
  have hpReal : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpFin
  have hBaseRate : Tendsto (fun nominal : ℝ ↦ 3 * Real.exp (-(q * nominal ^ 3))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hQuotaRate).const_mul 3
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hTime,
    hCharge.eventually_lt_const hCut, hExp.eventually_lt_const (by positivity : 0 < q / 4)]
    with t ht htTail htCut htExp
  filter_upwards [eventually_ge_atTop (1 : ℝ), hQuotaRate.eventually_ge_atTop (2 * Real.log 2),
    hBaseRate.eventually_lt_const hpReal] with nominal hNom hNomLog hNomBase
  let RMax := (base : ℝ) * nominal
  let rMax := t * RMax ^ 2
  have ht₀ : 0 < t := ht
  have hRMax : 0 < RMax := mul_pos (Nat.cast_pos.mpr hBase) (zero_lt_one.trans_le hNom)
  have hRate : Tendsto (fun i ↦ rMax * μ' i) atTop (𝓝 0) := by simpa only [mul_zero] using hμ.const_mul rMax
  have hTempRate : Tendsto (fun i ↦ (temp i).val * 2 * RMax ^ 2) atTop (𝓝 0) := by
    simpa only [zero_mul] using (hTemp.mul_const 2).mul_const (RMax ^ 2)
  filter_upwards [hFree, hPart, hCutOrdered, hRate.eventually_lt_const zero_lt_one,
    hTempRate.eventually_lt_const (by positivity : 0 < 4 * γ),
    hβ.eventually_gt_atTop (max (2 * rMax) (RMax ^ 2)), hK.eventually_ge_atTop ((Real.pi / 2) * RMax)]
    with i hiSupport hiPart hiCut hiSlope hiThermal hiβ hiK
  have hBoxDensity := ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_lt_const
    (by norm_num : (1 : ℝ) < 2)
  have hSide := (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  filter_upwards [hiSupport, hiPart, hiCut, hBoxDensity, hSide.eventually_gt_atTop (4 * K' i)]
    with box hbSupport hbPart hbCut hbDensity hbSide
  intro b f τ K μ mesh m R r l u n L quota hr anchorCap visitorCap V hV hValid S hPressure hActive
  have hm : 0 < m := mesh.siteCount_pos hBase
  have hMesh : m = n * L := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hRound : R ∈ Ico nominal RMax := by
    change torusMeshWidth b.side mesh.siteCount ∈ Ico nominal RMax
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem
  have hR : 1 ≤ R := hNom.trans hRound.1
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hRMaxSq : R ^ 2 ≤ RMax ^ 2 := pow_le_pow_left₀ hR₀.le hRound.2.le 2
  have hrMax : r ≤ rMax := mul_le_mul_of_nonneg_left hRMaxSq ht₀.le
  have hl : 0 < l := by
    change 0 < (temp i).val⁻¹ / 2 - r
    linarith only [((le_max_left (2 * rMax) (RMax ^ 2)).trans_lt hiβ), hrMax]
  have hSlope : r * μ ≤ 1 := (mul_le_mul_of_nonneg_right hrMax (by
    dsimp only [μ, μ']; positivity [rescaledKineticCoefficient_pos, (F i).scatteringLength_pos])).trans hiSlope.le
  have hThermal : τ.val * ((b.particles : ℝ) / b.side.val ^ 3) * R ^ 2 ≤ 4 * γ := calc
    _ ≤ τ.val * 2 * R ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show b.density ≤ 2 from hbDensity.le)
        τ.property.le) (sq_nonneg _)
    _ ≤ τ.val * 2 * RMax ^ 2 := mul_le_mul_of_nonneg_left hRMaxSq (mul_nonneg τ.property.le (by norm_num))
    _ ≤ _ := hiThermal.le
  have hSupport (j : ℕ) (hj : j ≤ b.particles) :
      canonicalFreeEnergy b f τ - μ * ((b.particles : ℝ) - j) ≤ canonicalFreeEnergy (b.withParticles j) f τ := by
    have h := hbSupport (b.particles - j) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj, Nat.cast_sub hj] at h
  have hLog : 2 * Real.log 2 ≤ quota := hNomLog.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hNom) hRound.1 3) hq.le)
  have hTarget : ENNReal.ofReal (3 * Real.exp (-quota)) ≤ p := by
    rw [← ENNReal.ofReal_toReal hpFin]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)).trans hNomBase.le)
    exact neg_le_neg (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hNom) hRound.1 3) hq.le)
  refine le_trans ?_ (pow_le_pow_left' hTarget _)
  have hZ : 0 < interactionPartitionFunction b f τ := (hbPart 0 (Nat.zero_le _)).2.1
  have hBath (j : ℕ) (hj : j ≤ b.particles) : 0 < interactionPartitionFunction (b.withParticles j) f τ := by
    have h := (hbPart (b.particles - j) (Nat.sub_le _ _)).1
    rwa [Nat.sub_sub_self hj] at h
  refine htTail b f τ hm V hValid u (u ^ (1 / 16 : ℝ)) anchorCap visitorCap hε
    hR hr hl hSlope hThermal hReserve hLog hZ hBath hSupport hActive ?_
  intro k hk
  let z (j : S) := torusMeshCenter b.side j.val
  have hS : 0 < Fintype.card S := by
    rw [Fintype.card_coe, card_subperiodWitnessSites]
    exact Finset.card_pos.mpr hV.1
  let e := (Fintype.equivFin S).symm
  have hGrowth := sparseTorusGrowth_subperiodWitnessSites b.side hm hMesh V hV hValid
  have hGrowthFin := (sparseTorusGrowth_reindex b.side z e R (K' i) 54 ζ).2 hGrowth
  have hWide : (Real.pi / 2) * R ≤ K :=
    (mul_le_mul_of_nonneg_left hRound.2.le (by positivity : 0 ≤ Real.pi / 2)).trans hiK
  have hColdR : R ^ 2 ≤ τ.val⁻¹ := hRMaxSq.trans ((le_max_right _ _).trans hiβ.le)
  have hSmall : charge t ≤ cut * min 1 (τ.val⁻¹ / R ^ 2) := by
    rw [min_eq_left ((le_div_iff₀ (sq_pos_of_pos hR₀)).mpr (by simpa only [one_mul] using hColdR)), mul_one]
    exact htCut.le
  have hPFin : τ.val * Real.log (staticFieldMaxSectorRatio b f τ
      (fun x ↦ (gain / ((Real.pi / 2) * R) ^ 2) * sparseTorusEnvelopeReal b.side ((Real.pi / 2) * R) (z ∘ e) x)
      1 μ) ≤ gain / ((Real.pi / 2) * R) ^ 2 * (massDensity * ((S.card : ℝ) * R ^ 3)) := by
    rw [sparseTorusEnvelopeReal_reindex b.side _ z e]
    exact hPressure
  have hCutVal := hbCut hS (z ∘ e) hR₀ hWide hbSide hGrowthFin (by dsimp only [charge]; positivity) hSmall hPFin k hk
  rw [sparseTorusEnvelopeReal_reindex b.side R z e] at hCutVal
  let scale := (S.card : ℝ) * R ^ 3
  have hExponent : 2 * Real.exp 1 * charge t * (massDensity * scale) ≤ q / 4 * scale := calc
    _ = (2 * Real.exp 1 * charge t * massDensity) * scale := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right htExp.le (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hR₀.le _))
  exact hCutVal.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hExponent))


/-- The two physical field estimates on the same balanced witness family of
each rounded cold mesh. The constants are fixed before the ordered limits. -/
def BelowCriticalColdSparsePressures (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) (base : ℕ) (ζ : ℝ) (coarseMultiplier : ℝ := 4) : Prop :=
  ∃ gain massDensity ε density : ℝ, 0 < gain ∧ 0 ≤ massDensity ∧ 0 < ε ∧ 0 < density ∧
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
    let b := scaledBox (hρ i) box
    let f := v.densityDilation (hρ i)
    let τ := densityDilationTemperature (hρ i) (T i)
    let K := densityDilationHealingLength v (hρ i)
    let μ := 108 / rescaledKineticCoefficient * f.scatteringLength
    ∀ mesh : RoundedCondensateMesh (base : ℝ) (coarseMultiplier * K) nominal b.side.val,
      let m := mesh.siteCount
      let R := torusMeshWidth b.side m
      let n := base ^ mesh.coarseLevel
      let L := base ^ mesh.fineLevel
      ∀ (V : Finset GoodSiteWitness.Position), BalancedPeriodicSites n L (4 * K / R) ζ V →
      ∀ hValid : ∀ x ∈ V, ∀ j, x j < m,
      let S := subperiodWitnessSites V hValid
      coldNativeUpperSparsePressureBound b f τ S gain μ massDensity ∧
        sparseProbeQuarterActiveDensity b f τ S ε μ density

set_option maxHeartbeats 1700000 in
/-- The two ordered field estimates supply all four joint physical site
tests for a single fixed quota coefficient and every probability base. -/
theorem belowCriticalColdSubperiodSiteBounds_of_sparsePressures
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 0 < base) {ζ coarseMultiplier : ℝ}
    (hPressure : BelowCriticalColdSparsePressures v ρ T hρ base ζ coarseMultiplier) :
    ∃ a > (0 : ℝ), BelowCriticalColdSubperiodSiteBounds v ρ T hρ base ζ a coarseMultiplier := by
  obtain ⟨gain, massDensity, ε, density, hGain, hMass, hε, hDensity, hFields⟩ := hPressure
  obtain ⟨q, hq, hShortage⟩ := exists_eventually_coldNativeWitness_shortage_le_of_sparsePressure
    v ρ T hρ hρ₀ hCold hBase ζ (massDensity := massDensity) hGain hε hDensity coarseMultiplier
  refine ⟨2 * q, by positivity, ?_⟩
  intro p hp hp₁
  obtain ⟨threshold, hThreshold, hThreshold'⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp (hShortage hp hp₁)
  refine ⟨threshold, hThreshold, ?_⟩
  intro t ht
  obtain ⟨cap, hUpper⟩ := exists_eventually_coldNativeJointSiteBounds_of_sparsePressure
    v ρ T hρ hρ₀ hCold hBase ζ hGain hMass ht.1 hp hp₁ coarseMultiplier
  refine ⟨cap, cap, ?_⟩
  have hLower := hThreshold' ht
  filter_upwards [hFields, hUpper, hLower] with nominal hnFields hnUpper hnLower
  filter_upwards [hnFields, hnUpper, hnLower] with i hiFields hiUpper hiLower
  filter_upwards [hiFields, hiUpper, hiLower] with box hbFields hbUpper hbLower
  intro b f τ K mesh m R r l u hr
  have hMesh : m = base ^ mesh.coarseLevel * base ^ mesh.fineLevel := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hSites := hbUpper mesh hr (q * R ^ 3) (cap nominal) (cap nominal) le_rfl le_rfl
    (fun V hV hValid ↦ (hbFields mesh V hV hValid).1) (by
      intro V hV
      have hValid (w : GoodSiteWitness.Position) (hw : w ∈ V) (j : Axis) : w j < m :=
        hMesh.symm ▸ hV.2.1 w hw j
      have hEst := hbFields mesh V hV hValid
      exact hbLower mesh hr (cap nominal) (cap nominal) V hV hValid hEst.1 hEst.2)
  simpa only [show 2 * q * R ^ 3 / 2 = q * R ^ 3 by ring] using hSites

/-- In the zero reduced-temperature regime the physical endpoint lower
bound follows from the ordered attractive pressure and repulsive density
on the actual rounded meshes. -/
theorem eventually_openCycleEndpointAverage_ge_of_coldSparsePressures
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ atTop (𝓝[>] 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (hζb : (base : ℝ) ^ ζ = 2)
    (hPressure : BelowCriticalColdSparsePressures v ρ T hρ base ζ) :
    ∀ ε > 0, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
      ENNReal.ofReal (ρ i * (idealFraction (ρ i) (T i) - ε)) ≤ openCycleEndpointAverage b v (T i) := by
  obtain ⟨a, ha, hSites⟩ := belowCriticalColdSubperiodSiteBounds_of_sparsePressures v ρ T hρ
    (hρ₀.mono_right nhdsWithin_le_nhds) hCold (by omega) hPressure
  exact eventually_openCycleEndpointAverage_ge_of_coldSiteBounds v ρ T hρ hρ₀ hCold
    hBase hContract hζ hζb ha hSites

end
end BoseEinstein
