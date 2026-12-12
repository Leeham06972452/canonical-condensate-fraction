import BoseEinstein.ColdQuarterActiveFineCountsFromExchange
import BoseEinstein.ExchangeCoarseBothInteractionsActualOrdered
import BoseEinstein.WarmQuarterOrderedFineCountsFromNativeExchange

/-! Upper fine counts on the original large rounded cold layout. -/

namespace BoseEinstein

open Filter Set MeasureTheory GoodSiteRouting GoodSiteWitness OAI.HardSphere
open scoped Classical Topology

open private staticFieldSectorExcess_active_quarterField_le from BoseEinstein.WarmQuarterFineCountsFromNativeExchange

noncomputable section

/-- The two old-cut fine estimates for any physical representation of the
selected coarse family and any positive original active sector. -/
def ColdRoundedQuarterActiveFineCounts (W gain r₀ clearance δ : ℝ)
    (b : Box) (v : Interaction) (T : Temperature) (K μ : ℝ) {m : ℕ} (S : Finset (Child m)) : Prop :=
  ∀ {p fiber : ℕ} (coarse : Finset (Child p)) (sites : coarse × Fin fiber ↪ Child m), coarse.Nonempty →
    let H := torusMeshWidth b.side p
    4 * K ≤ H → H ≤ W * K → Finset.univ.map sites = S →
    (∀ i q, torusTrimmedMeshCell b.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell b.side i.val) →
    (Pairwise fun i j : coarse ↦ 30 * H ≤ torusDistance b.side (torusMeshCenter b.side i.val) (torusMeshCenter b.side j.val)) →
    ∀ (j : Fin (b.particles + 1)), 0 < j.val →
    let w := sparseProbeQuarterField b.side S gain
    let η := canonicalStaticFieldTiltedLaw (b.withParticles j) v T w (-1)
    staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j →
    SparseProbeWarmFineCountBudgets b.side coarse (η.map (fun p ↦ p.2.1.1)) r₀ clearance δ

private theorem roundedColdQuarter_size_at_coarseLayout
    (L : SideLength) {m n N p count fiber : ℕ} (hMesh : m = n * N) (hm : 0 < m) {K ζ : ℝ}
    (hK : 0 < K) (hζ : ζ ≤ 1) (V : Finset GoodSiteWitness.Position)
    (hV : BalancedPeriodicSites n N (4 * K / torusMeshWidth L m) ζ V)
    (hValid : ∀ x ∈ V, ∀ j, x j < m) (hSmall : torusMeshWidth L m ≤ K)
    (hWidth : torusMeshWidth L p ≤ (4 * (count : ℝ)) * K) (coarse : Finset (Child p))
    (sites : coarse × Fin fiber ↪ Child m) (hSites : Finset.univ.map sites = subperiodWitnessSites V hValid)
    (hHome : ∀ i q, torusTrimmedMeshCell L (sites (i, q)) (3 / 8) ⊆ torusMeshCell L i.val) :
    ((subperiodWitnessSites V hValid).card : ℝ) * torusMeshWidth L m ≤
      (216 * ((2 * count + 1 : ℕ) : ℝ) ^ 3) * (coarse.card : ℝ) * K := by
  subst m
  exact warmQuarter_siteCount_mul_width_le_of_coarseLayout L (base := count) hm hK hζ V hV hValid hSmall
    hWidth coarse sites hSites hHome

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Unconditional upper fine counts on the original cold layout, with
widths fixed before the gain, nominal scale, and dilution. -/
theorem exists_eventually_coldQuarterActiveFineCounts
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝[>] 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 0 < base) {ζ δ coarseMultiplier : ℝ} (hζ : ζ ≤ 1) (hδ : 0 < δ) :
    ∃ r₀ > (0 : ℝ), ∃ clearance > (0 : ℝ), ∀ {gain : ℝ}, gain ∈ Icc (0 : ℝ) 1 →
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (ColdRoundedQuarterActiveFineCounts (coarseMultiplier * (base : ℝ)) gain r₀ clearance δ) coarseMultiplier := by
  let W := coarseMultiplier * (base : ℝ)
  let count := ⌈W / 4⌉₊
  let C : ℝ := 216 * ((2 * count + 1 : ℕ) : ℝ) ^ 3
  let e := 2 * C / 64
  have he : 0 ≤ e := by dsimp only [e, C]; positivity
  obtain ⟨D, hD, hExchange⟩ := exists_eventually_canonicalCoarseExchangeAuxiliary v ρ T hρ hρ₀ 0
    ⟨le_rfl, zero_lt_one⟩ hCold
  obtain ⟨profile, M, R₀, hMeas, hNonneg, hBound, hSupp, hPos, hProfile⟩ :=
    exists_nativeCoarseExchangeComparisonProfile_of_densityDilation v
  obtain ⟨coarseWidth, fineWidth, r₀, clearance, εu, hCoarse, hFine, hr₀, hClearance, hεu, hCounts⟩ :=
    exists_coldQuarterActiveFineCounts_of_exchange profile hMeas hNonneg hBound hSupp hPos (W := W) hδ zero_lt_one hD he
  refine ⟨r₀, hr₀, clearance, hClearance, ?_⟩
  intro gain hGain
  have hZero := hρ₀.mono_right nhdsWithin_le_nhds
  have hHealing := tendsto_densityDilationHealingLength v ρ hρ hZero
  have hβ := tendsto_nativeInverseTemperature_atTop_of_reducedTemperature_zero ρ T hρ hCold
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hZero le_rfl zero_lt_one hCold
  have hFree := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hZero le_rfl zero_lt_one hCold
  have hu : Tendsto (fun i ↦ (v.densityDilation (hρ i)).scatteringLength) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hZero
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using h.mul_const v.scatteringLength
  unfold EventuallyColdRoundedWitnesses
  apply Eventually.of_forall
  intro nominal
  filter_upwards [hβ.eventually_ge_atTop rescaledKineticCoefficient, hHealing.eventually_ge_atTop (1 : ℝ),
    hHealing.eventually_ge_atTop ((base : ℝ) * nominal), hu.eventually_le_const hεu, hPart, hFree,
    hExchange coarseWidth hCoarse, hExchange fineWidth hFine]
    with i hiβ hiK hiScale hiU hiPart hiFree hiCoarse hiFine
  have hDensity := ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_lt_const
    (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hiPart, hiFree, hiCoarse, hiFine, hDensity] with box hbPart hbFree hbCoarse hbFine hbDensity
  intro b v' τ K μ mesh m r n N V hV hValid
  let S := subperiodWitnessSites V hValid
  have hZ : 0 < interactionPartitionFunction b v' τ := (hbPart 0 (Nat.zero_le _)).2.1
  have hβ' : 1 ≤ τ.val⁻¹ / rescaledKineticCoefficient := (one_le_div rescaledKineticCoefficient_pos).2 hiβ
  have hSupport (j : Fin (b.particles + 1)) :
      canonicalFreeEnergy b v' τ - μ * ((b.particles : ℝ) - j.val) ≤ canonicalFreeEnergy (b.withParticles j) v' τ := by
    have hj : j.val ≤ b.particles := Nat.le_of_lt_succ j.isLt
    have h := hbFree (b.particles - j.val) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj, Nat.cast_sub hj] at h
  have huK : v'.scatteringLength * K ^ 2 = 1 := by
    change v'.scatteringLength * (Real.sqrt v'.scatteringLength)⁻¹ ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt v'.scatteringLength_pos.le, mul_inv_cancel₀ v'.scatteringLength_pos.ne']
  have hScale : v'.scatteringLength * K ^ 3 = K := by rw [pow_succ, ← mul_assoc, huK, one_mul]
  have hMesh : m = n * N := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hm : 0 < m := mesh.siteCount_pos hBase
  have hWidth : r ≤ K := by
    change torusMeshWidth b.side mesh.siteCount ≤ K
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem.2.le.trans hiScale
  change ColdRoundedQuarterActiveFineCounts W gain r₀ clearance δ b v' τ K μ S
  intro p fiber coarse sites hC H hHlo hHhi hSites hHome hSep j hj w η hActive
  have hHhi' : H ≤ (4 * (count : ℝ)) * K := by
    have hc : W ≤ 4 * (count : ℝ) := by have := Nat.le_ceil (W / 4); linarith
    exact hHhi.trans (mul_le_mul_of_nonneg_right hc (zero_le_one.trans hiK))
  have hSize : (S.card : ℝ) * r ≤ C * (coarse.card : ℝ) * K :=
    roundedColdQuarter_size_at_coarseLayout b.side (count := count) hMesh hm (zero_lt_one.trans_le hiK)
      hζ V hV hValid hWidth hHhi' coarse sites hSites hHome
  have hField : staticFieldSectorExcess b v' τ w (-1) μ j ≤ e * (coarse.card : ℝ) * K := by
    refine (staticFieldSectorExcess_active_quarterField_le b v' τ hm S hGain.1 μ j hZ (hSupport j) hActive).trans ?_
    have hDensity₀ : 0 ≤ b.density := div_nonneg (Nat.cast_nonneg _) b.volume_pos.le
    have hSize₀ : 0 ≤ (S.card : ℝ) * r := mul_nonneg (Nat.cast_nonneg _) (div_nonneg b.side.property.le (Nat.cast_nonneg _))
    have hCharge : gain * b.density ≤ 2 := (mul_le_of_le_one_left hDensity₀ hGain.2).trans hbDensity.le
    have hBound := (mul_le_mul_of_nonneg_right hCharge hSize₀).trans
      (mul_le_mul_of_nonneg_left hSize (by norm_num : (0 : ℝ) ≤ 2))
    dsimp only [e]
    linarith only [hBound]
  exact hCounts b v' τ hiU hβ' hiK hScale (hProfile (hρ i)) hZ hGain.1 hSupport hbCoarse hbFine S coarse
    hC hHlo hHhi hSep j hj hActive hField

end
end BoseEinstein
