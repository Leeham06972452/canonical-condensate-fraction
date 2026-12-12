import BoseEinstein.WarmSelectedRoundedWitness

/-! The common translated cap on the actual selected large coarse layout. -/
namespace BoseEinstein

open Filter Set GoodSiteRouting GoodSiteWitness OAI.HardSphere
open scoped Classical Topology

noncomputable section

/-- On a dilute sequence with positive limiting reduced temperature, the
native inverse temperature is eventually below the square healing scale. -/
theorem eventually_nativeInverseTemperature_le_healingLength_sq
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ)) :
    ∀ᶠ i in atTop,
      (densityDilationTemperature (hρ i) (T i)).val⁻¹ ≤ densityDilationHealingLength v (hρ i) ^ 2 := by
  let β := (idealTemperature 1 * θ)⁻¹
  have hβ : 0 < β := inv_pos.mpr (mul_pos (idealTemperature_pos one_pos) hθ)
  have hNative := (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).1
  have hHealing := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  filter_upwards [hNative.eventually_lt_const (show β < 2 * β by linarith),
    hHealing.eventually_ge_atTop (Real.sqrt (2 * β))] with i hTemp hK
  have hSquare := pow_le_pow_left₀ (Real.sqrt_nonneg _) hK 2
  rw [Real.sq_sqrt (show 0 ≤ 2 * β by positivity)] at hSquare
  exact hTemp.le.trans hSquare

set_option maxHeartbeats 2000000 in
/-- The actual rounded coarse references have a uniform six-width cap
whose constant is chosen before the gain and the arm. -/
theorem exists_eventually_warmSelectedQuarterBalancedReferenceCaps_of_occupancy_of_periodBound
    {coarseFactor : ℕ} (hCoarseFactor : 0 < coarseFactor) (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    (hPeriod : ∀ᶠ i in atTop,
      (densityDilationTemperature (hρ i) (T i)).val⁻¹ ≤ densityDilationHealingLength v (hρ i) ^ 2)
    {base : ℕ} (hBase : 0 < base) {ζ mass : ℝ} (hζ : ζ ≤ 1) (hMass : 0 ≤ mass) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ gain : ℝ, 0 ≤ gain → gain ≤ 1 →
      EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ (WarmRoundedQuarterCoarseOccupancy gain mass) →
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
        let b := scaledBox (hρ i) box
        let w := v.densityDilation (hρ i)
        let τ := densityDilationTemperature (hρ i) (T i)
        let K := densityDilationHealingLength v (hρ i)
        let μ := 108 / rescaledKineticCoefficient * w.scatteringLength
        ∀ mesh : RoundedCondensateMesh (base : ℝ) (4 * (coarseFactor : ℝ) * K) nominal b.side.val,
          let m := mesh.siteCount
          let r := torusMeshWidth b.side m
          let n := base ^ mesh.coarseLevel
          let N := base ^ mesh.fineLevel
          let H := torusMeshWidth b.side n
          ∀ (V : Finset GoodSiteWitness.Position), BalancedPeriodicSites n N (4 * K / r) ζ V →
          ∀ hValid : ∀ x ∈ V, ∀ j, x j < m,
          let S := subperiodWitnessSites V hValid
          ∃ C : Finset (Child n), C.Nonempty ∧ ∃ fiber : ℕ, ∃ sites : C × Fin fiber ↪ Child m,
            Finset.univ.map sites = S ∧
            (∀ i q, torusTrimmedMeshCell b.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell b.side i.val) ∧
            Pairwise (fun i j : C ↦ 30 * H ≤
              torusDistance b.side (torusMeshCenter b.side i.val) (torusMeshCenter b.side j.val)) ∧
            WarmQuarterWideDensityCaps b w τ S gain μ (6 * H)
              (fun i : C ↦ torusMeshCenter b.side i.val) A := by
  let β₀ := (idealTemperature 1)⁻¹
  let M := 108 / rescaledKineticCoefficient
  have hβ₀ : 0 < β₀ := inv_pos.mpr (idealTemperature_pos one_pos)
  have hM : 0 ≤ M := div_nonneg (by norm_num) rescaledKineticCoefficient_pos.le
  obtain ⟨A, hA, hCap⟩ :=
    exists_warmQuarterBalancedReferenceCaps_of_occupancy (Nat.mul_pos hCoarseFactor hBase) (M := M) hβ₀ hMass
  refine ⟨A, hA, ?_⟩
  intro gain hGain hGain₁ hOcc
  have hNative := eventually_nativeInverseTemperature_ge_of_reducedTemperature_lt_one ρ T hρ hθ₁ hWarm
  have hHealing := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ hθ₁ hWarm
  have hFree := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀ hθ hθ₁ hWarm
  unfold EventuallyWarmRoundedWitnesses at hOcc
  filter_upwards [hOcc] with nominal hNominal
  filter_upwards [hNominal, hNative, hPeriod, hHealing.eventually_ge_atTop (1 : ℝ),
    hHealing.eventually_ge_atTop ((base : ℝ) * nominal), hPart, hFree]
    with i hiOcc hiβ hiPeriod hiHealing hiScale hiPart hiFree
  have hDensity := ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_lt_const
    (show (1 : ℝ) < 2 by norm_num)
  have hSide := ((tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_gt_atTop
    (4 * densityDilationHealingLength v (hρ i))
  filter_upwards [hiOcc, hDensity, hSide, hiPart, hiFree] with box hbOcc hbDensity hbSide hbPart hbFree
  intro b w τ K μ mesh m r n N H V hV hValid S
  have hMesh : m = n * N := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hH := RoundedCondensateMesh.selectedWarmCoarseWidth b.side hBase mesh
  have hCoarseFactor' : (1 : ℝ) ≤ (coarseFactor : ℝ) := by exact_mod_cast hCoarseFactor
  have hHlo : 4 * K ≤ torusMeshWidth b.side n := by
    have h := mul_le_mul_of_nonneg_right hCoarseFactor' (show 0 ≤ 4 * K by linarith only [hiHealing])
    exact (by linarith only [h] : 4 * K ≤ 4 * (coarseFactor : ℝ) * K).trans hH.1
  have hHhi : torusMeshWidth b.side n ≤ ((coarseFactor * base : ℕ) : ℝ) * (4 * K) :=
    hH.2.le.trans_eq (by ring)
  have hFine : r ≤ K := by
    change torusMeshWidth b.side mesh.siteCount ≤ K
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem.2.le.trans hiScale
  have hZ : 0 < interactionPartitionFunction b w τ := (hbPart 0 (Nat.zero_le _)).2.1
  have hSupport (j : Fin (b.particles + 1)) :
      canonicalFreeEnergy b w τ - μ * ((b.particles : ℝ) - j.val) ≤
        canonicalFreeEnergy (b.withParticles j) w τ := by
    have hj : j.val ≤ b.particles := Nat.le_of_lt_succ j.isLt
    have h := hbFree (b.particles - j.val) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj, Nat.cast_sub hj] at h
  have huK : w.scatteringLength * K ^ 2 = 1 := by
    have hu' := w.scatteringLength_pos
    change w.scatteringLength * (Real.sqrt w.scatteringLength)⁻¹ ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt hu'.le, mul_inv_cancel₀ hu'.ne']
  have hμ : 0 ≤ μ := mul_nonneg hM w.scatteringLength_pos.le
  have hμK : μ * K ^ 2 ≤ M := by
    change (M * w.scatteringLength) * K ^ 2 ≤ M
    rw [mul_assoc, huK, mul_one]
  exact hCap b w τ hZ hMesh (pow_pos hBase _) (pow_pos hBase _) hGain hGain₁ hiHealing
    hiβ hiPeriod hbSide huK hμ hμK hζ (show b.density ≤ 2 from hbDensity.le)
    hHlo hHhi hFine hSupport
    V hV hValid (hbOcc mesh V hV hValid)

/-- Positive reduced-temperature limits eventually have shorter periods than the healing time. -/
theorem exists_eventually_warmSelectedQuarterBalancedReferenceCaps_of_occupancy
    {coarseFactor : ℕ} (hCoarseFactor : 0 < coarseFactor) (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ mass : ℝ} (hζ : ζ ≤ 1) (hMass : 0 ≤ mass) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ gain : ℝ, 0 ≤ gain → gain ≤ 1 →
      EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ (WarmRoundedQuarterCoarseOccupancy gain mass) →
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
        let b := scaledBox (hρ i) box
        let w := v.densityDilation (hρ i)
        let τ := densityDilationTemperature (hρ i) (T i)
        let K := densityDilationHealingLength v (hρ i)
        let μ := 108 / rescaledKineticCoefficient * w.scatteringLength
        ∀ mesh : RoundedCondensateMesh (base : ℝ) (4 * (coarseFactor : ℝ) * K) nominal b.side.val,
          let m := mesh.siteCount
          let r := torusMeshWidth b.side m
          let n := base ^ mesh.coarseLevel
          let N := base ^ mesh.fineLevel
          let H := torusMeshWidth b.side n
          ∀ (V : Finset GoodSiteWitness.Position), BalancedPeriodicSites n N (4 * K / r) ζ V →
          ∀ hValid : ∀ x ∈ V, ∀ j, x j < m,
          let S := subperiodWitnessSites V hValid
          ∃ C : Finset (Child n), C.Nonempty ∧ ∃ fiber : ℕ, ∃ sites : C × Fin fiber ↪ Child m,
            Finset.univ.map sites = S ∧
            (∀ i q, torusTrimmedMeshCell b.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell b.side i.val) ∧
            Pairwise (fun i j : C ↦ 30 * H ≤
              torusDistance b.side (torusMeshCenter b.side i.val) (torusMeshCenter b.side j.val)) ∧
            WarmQuarterWideDensityCaps b w τ S gain μ (6 * H)
              (fun i : C ↦ torusMeshCenter b.side i.val) A := by
  exact exists_eventually_warmSelectedQuarterBalancedReferenceCaps_of_occupancy_of_periodBound hCoarseFactor
    v ρ T hρ hρ₀ hθ.le hθ₁ hWarm (eventually_nativeInverseTemperature_le_healingLength_sq v ρ T hρ hρ₀ hθ hWarm)
      hBase hζ hMass


end
end BoseEinstein
