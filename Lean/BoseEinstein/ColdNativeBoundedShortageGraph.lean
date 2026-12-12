import BoseEinstein.ColdNativeShortageMesh
import BoseEinstein.ColdNativeBoundedShiftedGraph

/-! The shifted graph bound for the physical diameter losses in bounded repulsion. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical Topology

noncomputable section

set_option maxHeartbeats 2100000 in
/-- The genuine short-prefix diameter count in the trimmed fine mesh has
the exponential moment needed by the joint physical shortage test. A
single shifted sparse-cut estimate controls both ends of every degree. -/
theorem exists_eventually_boundedColdPrefixDiameterMoment_le_sparseCuts {quotaDensity : ℝ}
    (hQuota : 0 < quotaDensity) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ (b : Box) (w : BoundedRepulsion) (T : Temperature) {m : ℕ}, 0 < m →
      ∀ (S : Finset (Child m)) [Nonempty S] (μ : ℝ),
      let center := fun i : S ↦ torusMeshCenter b.side i.val
      let radius := torusMeshWidth b.side m
      let r := t * radius ^ 2
      let U := ⋃ j ∈ S, torusTrimmedMeshCell b.side j (1 / 4)
      let N := (S.card : ℝ) * radius ^ 3
      1 ≤ radius → (hr : 0 < r) → (hrβ : r < T.val⁻¹ / 2) → r * μ ≤ 1 →
      2 * Real.log 2 ≤ quotaDensity * radius ^ 3 →
      (∀ j ≤ b.particles,
        let B := b.withParticles j
        ENNReal.ofReal (coldCutSectorFugacityRatio b (.bounded w) T μ j) *
          (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * t ^ 2 * D) * cutFieldSum B
            (sparseTorusEnvelopeReal b.side radius center) X)) ∂canonicalCutLaw B (.bounded w) T) ≤
              ENNReal.ofReal (Real.exp (quotaDensity / 4 * N))) →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (4 *
        ((canonicalHalfTestedLabels b (coldOutwardDiameterTest b U (radius / 8)) ω).card : ℝ)))
        ∂(canonicalHalfPathMeasure b (.bounded w) T).map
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
  intro b w T m hm S hS μ center radius r U N hRadius hr hrβ hSlope hLog hCut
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
  have hMoment := lintegral_canonicalBoundedColdArcScore_le_shifted_sparseCover b w T α center
    hr hrβ hr (by positivity : 0 < c / 4) (by norm_num : (0 : ℝ) < 1) hr hR₀ hrScale 2 μ Q
    (E := E) (sq_nonneg t) hGraph.1 hM (hCharge hR₀ hSlope) hHeat (by simpa only [hHalfShape] using hCut)
    hF hF₀ hBridge
  rw [map_canonicalHalfPathMeasure_subperiodPrefix_eq_withDensity b (.bounded w) T r hr hrβ]
  refine (show _ ≤ ENNReal.ofReal (Real.exp (t ^ 2 * M * A + 2 * (t ^ 2 * M) * (t ^ 2 * A) + E + Real.log 2))
    from by simpa only [F, test, A, D, hHalfShape, Fintype.card_coe,
      canonicalColdArcTotalScore_diameter_eq_count] using hMoment).trans ?_
  apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  dsimp only [E] at hGraphBudget ⊢
  linarith only [hGraphBudget, hLogBudget]

end
end BoseEinstein
