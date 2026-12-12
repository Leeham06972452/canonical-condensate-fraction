import BoseEinstein.SparseProbeHardSphereColdQuarterOrderedBound
import BoseEinstein.ExchangeCoarseBothInteractionsActualOrdered
import BoseEinstein.WarmSelectedQuarterActiveSurfaceExcess

/-! # Actual hard-sphere quarter-field reference caps in the cold limit -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness OAI.HardSphere
open scoped Classical ENNReal Topology

noncomputable section

/-- The uniform translated density cap on the selected coarse layout,
with the actual repulsive field and all physical sectors. -/
def HardSphereColdQuarterRoundedCaps (A₀ W ε A : ℝ)
    (full : Box) (v : Interaction) (T : Temperature) (K μ : ℝ) {m : ℕ} (S : Finset (Child m)) : Prop :=
  match v with
  | .bounded _ => False
  | .hardSphere a =>
    ∀ {n fiber : ℕ} (coarse : Finset (Child n)) (sites : coarse × Fin fiber ↪ Child m),
      coarse.Nonempty →
      let H := torusMeshWidth full.side n
      A₀ * K ≤ H → H ≤ W * K → Finset.univ.map sites = S →
      (∀ i q, torusTrimmedMeshCell full.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell full.side i.val) →
      (Pairwise fun i j : coarse ↦ 30 * H ≤
        torusDistance full.side (torusMeshCenter full.side i.val) (torusMeshCenter full.side j.val)) →
      SparseProbeQuarterWideDensityCaps full a T S ε μ (6 * H)
        (fun i : coarse ↦ localTorusPositionProject full.side (sparseProbeWarmCoarseOrigin full.side i.val)) A

private theorem coldQuarter_siteCount_le_selected_of_growth
    (L : SideLength) {m n N p widthBase : ℕ} (hMesh : m = n * N) (hm : 0 < m) {K ζ : ℝ} (hK : 0 < K)
    (V : Finset GoodSiteWitness.Position)
    (hV : BalancedPeriodicSites n N (4 * K / torusMeshWidth L m) ζ V)
    (hValid : ∀ x ∈ V, ∀ j, x j < m) (hζ : ζ ≤ 1)
    (hrK : torusMeshWidth L m ≤ K) (hWidth : torusMeshWidth L p ≤ (4 * (widthBase : ℝ)) * K)
    (coarse : Finset (Child p)) {fiber : ℕ} (sites : coarse × Fin fiber ↪ Child m)
    (hSites : Finset.univ.map sites = subperiodWitnessSites V hValid)
    (hHome : ∀ i q, torusTrimmedMeshCell L (sites (i, q)) (3 / 8) ⊆ torusMeshCell L i.val) :
    ((subperiodWitnessSites V hValid).card : ℝ) ≤
      (Fintype.card coarse : ℝ) * (((2 * widthBase + 1 : ℕ) : ℝ) ^ 3 * 216) *
        (K / torusMeshWidth L m) ^ (1 : ℝ) := by
  subst m
  have hCount := warmQuarter_siteCount_le_growth_of_coarseLayout L hm hK V hV hValid hrK hWidth
    coarse sites hSites hHome
  let r := torusMeshWidth L (n * N)
  have hr : 0 < r := div_pos L.property (Nat.cast_pos.mpr hm)
  have hScale : 1 ≤ 4 * K / r := by
    apply (le_div_iff₀ hr).2
    rw [one_mul]
    linarith only [hrK, hK]
  have hPow := Real.rpow_le_rpow_of_exponent_le hScale hζ
  refine hCount.trans ?_
  rw [Fintype.card_coe, Real.rpow_one]
  rw [Real.rpow_one] at hPow
  let c := (((2 * widthBase + 1 : ℕ) : ℝ) ^ 3)
  calc
    _ = (c * 54 * (coarse.card : ℝ)) * (4 * K / r) ^ ζ := by dsimp only [c, r]; ring
    _ ≤ (c * 54 * (coarse.card : ℝ)) * (4 * K / r) :=
      mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = _ := by dsimp only [c, r]; ring

set_option maxHeartbeats 4900000 in
/-- The actual coarse comparison auxiliary supplies the hard-sphere
reference caps on every selected cold layout. The cap is fixed before
choosing the gain and is independent of the subperiod branch condition. -/
theorem exists_ordered_hardSphereColdQuarterCaps
    (a : SideLength) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝[>] 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor) (hBase : 0 < base)
    {ζ : ℝ} (hζ : ζ ≤ 1) :
    ∃ A ≥ (0 : ℝ), ∀ ε ∈ Icc (0 : ℝ) 1,
      EventuallyColdSelectedRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ
        (HardSphereColdQuarterRoundedCaps (4 * (coarseFactor : ℝ))
          (4 * ((coarseFactor * base : ℕ) : ℝ)) ε A) := by
  let v := Interaction.hardSphere a
  let W := 4 * ((coarseFactor * base : ℕ) : ℝ)
  let M := 108 / rescaledKineticCoefficient
  let C := (((2 * (coarseFactor * base) + 1 : ℕ) : ℝ) ^ 3 * 216)
  have hM : 0 ≤ M := div_nonneg (by norm_num) rescaledKineticCoefficient_pos.le
  have hρzero : Tendsto ρ atTop (𝓝 0) := hρ₀.mono_right nhdsWithin_le_nhds
  obtain ⟨D, hD, hNative⟩ := exists_eventually_nativeRoundedFields v ρ T hρ hρ₀ 0
    ⟨le_rfl, zero_lt_one⟩ hCold base ζ (4 * (coarseFactor : ℝ))
  obtain ⟨l₀, u₀, A, hl₀, hl₁, hu₀, hA, hCap⟩ :=
    exists_hardSphereQuarter_balanced_wideDensityCaps_of_comparisonAuxiliary (6 * W)
      (β₀ := 1) (R := 2) (C := C) (ε₀ := 1) (ν := 1) one_pos hD hM
      (by norm_num) (by dsimp only [C]; positivity) zero_le_one le_rfl
  refine ⟨A, hA, fun ε hε ↦ ?_⟩
  let uSmall := min u₀ (min ((l₀ / 2) ^ 2) (l₀ / 2))
  have huSmall : 0 < uSmall := lt_min hu₀ (lt_min (by positivity) (half_pos hl₀))
  have hAux : EventuallyColdSelectedRoundedWitnesses coarseFactor v ρ T hρ base ζ
      (fun b w τ K μ _ S ↦ ColdRoundedWitnessNativeAuxiliary D l₀ ε b w τ K μ S ∧
        WarmRoundedQuarterNativeAuxiliary D l₀ ε b w τ K μ S) :=
    hNative l₀ ⟨hl₀, hl₁.le⟩ ε
  have hK := tendsto_densityDilationHealingLength v ρ hρ hρzero
  have hβ := tendsto_nativeInverseTemperature_atTop_of_reducedTemperature_zero ρ T hρ hCold
  have hu : Tendsto (fun i ↦ (v.densityDilation (hρ i)).scatteringLength) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρzero
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const v.scatteringLength
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρzero le_rfl zero_lt_one hCold
  have hFree := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρzero
    le_rfl zero_lt_one hCold
  unfold EventuallyColdSelectedRoundedWitnesses EventuallyWarmRoundedWitnesses at hAux ⊢
  filter_upwards [hAux] with nominal hnAux
  filter_upwards [hnAux, hPart, hFree, hK.eventually_ge_atTop (1 : ℝ),
    hK.eventually_ge_atTop ((base : ℝ) * nominal), hβ.eventually_ge_atTop (max 1 rescaledKineticCoefficient),
    hu.eventually_lt_const huSmall] with i hiAux hiPart hiFree hiK hiFine hiβ hiU
  have hSide := ((tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_gt_atTop
    (4 * densityDilationHealingLength v (hρ i))
  have hDensity := ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_lt_const
    (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [hiAux, hiPart, hiFree, hSide, hDensity] with box hbAux hbPart hbFree hbSide hbDensity
  intro b w τ K μ mesh m r n N V hV hValid
  let S := subperiodWitnessSites V hValid
  let a' : SideLength := ⟨w.scatteringLength, w.scatteringLength_pos⟩
  have hw : w = .hardSphere a' := rfl
  have hm : 0 < m := mesh.siteCount_pos hBase
  have hrK : r ≤ K := by
    change torusMeshWidth b.side mesh.siteCount ≤ K
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem.2.le.trans hiFine
  have hMesh : m = n * N := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hZ : 0 < interactionPartitionFunction b (.hardSphere a') τ := (hbPart 0 (Nat.zero_le _)).2.1
  have haK : a'.val * K ^ 2 = 1 := by
    change w.scatteringLength * (Real.sqrt w.scatteringLength)⁻¹ ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt w.scatteringLength_pos.le, mul_inv_cancel₀ w.scatteringLength_pos.ne']
  have hμ : 0 ≤ μ := mul_nonneg hM w.scatteringLength_pos.le
  have hμK : μ * K ^ 2 ≤ M := by
    change (M * a'.val) * K ^ 2 ≤ M
    rw [mul_assoc, haK, mul_one]
  have hSupport (j : Fin (b.particles + 1)) : canonicalFreeEnergy b (.hardSphere a') τ -
      μ * ((b.particles : ℝ) - j.val) ≤ canonicalFreeEnergy (b.withParticles j) (.hardSphere a') τ := by
    have hj : j.val ≤ b.particles := Nat.le_of_lt_succ j.isLt
    have h := hbFree (b.particles - j.val) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj, Nat.cast_sub hj] at h
  have haSmall : a'.val ≤ uSmall := hiU.le
  have ha₀ := haSmall.trans (min_le_left _ _)
  have haMesh := haSmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haRange : a'.val / 2 ≤ l₀ / 4 := by
    have h := haSmall.trans (show uSmall ≤ l₀ / 2 from (min_le_right _ _).trans (min_le_right _ _))
    linarith only [h]
  have hβForm : 1 ≤ τ.val⁻¹ / rescaledKineticCoefficient :=
    (le_div_iff₀ rescaledKineticCoefficient_pos).2 (by simpa only [one_mul] using (le_max_right _ _).trans hiβ)
  have hAuxExact : WarmRoundedQuarterNativeAuxiliary D l₀ ε b (.hardSphere a') τ K μ S := (hbAux mesh V hV hValid).2
  obtain ⟨grid, hGrid, hGridLo, hGridHi, hCompare⟩ := hAuxExact
  let _ : NeZero grid := ⟨hGrid.ne'⟩
  let L := coldExchangeAuxiliarySide K (zero_lt_one.trans_le hiK)
  have hAuxSide : coldExchangeAuxiliarySide (max 1 K)
      (zero_lt_one.trans_le (le_max_left 1 K)) = L := by
    apply Subtype.ext
    change 24 * max 1 K = 24 * K
    rw [max_eq_right hiK]
  change HardSphereColdQuarterRoundedCaps (4 * (coarseFactor : ℝ)) W ε A b (.hardSphere a') τ K μ S
  intro p fiber coarse sites hCoarse H hHlo hHhi hSites hHome hSep
  let _ : Nonempty coarse := ⟨⟨hCoarse.choose, hCoarse.choose_spec⟩⟩
  let ref (i : coarse) := localTorusPositionProject b.side (sparseProbeWarmCoarseOrigin b.side i.val)
  have hH : 4 * K ≤ H := by
    have hCoarse : (1 : ℝ) ≤ coarseFactor := Nat.one_le_cast.mpr hCoarseFactor
    have hK₀ : 0 ≤ K := zero_le_one.trans hiK
    have h := mul_le_mul_of_nonneg_right hCoarse (show 0 ≤ 4 * K by positivity)
    exact (by linarith only [h] : 4 * K ≤ 4 * (coarseFactor : ℝ) * K).trans hHlo
  have hSeparated : Pairwise fun i j : coarse ↦
      2 * torusMeshWidth b.side grid < torusDistance b.side (ref i) (ref j) := by
    intro i' j' hij
    exact (show 2 * torusMeshWidth b.side grid < 30 * H by linarith only [hGridHi, hH, hiK]).trans_le (hSep hij)
  have hCard := coldQuarter_siteCount_le_selected_of_growth b.side hMesh hm
    (zero_lt_one.trans_le hiK) V hV hValid hζ hrK hHhi coarse sites hSites hHome
  have hWide := hCap b a' L τ hZ hm S rfl a'.property ha₀ haMesh haRange le_rfl
    ((le_max_left _ _).trans hiβ) hβForm hbSide hiK hGridLo hGridHi haK hμ hμK hε.1 hε.2
    hbDensity.le hrK hSupport ref hSeparated hCard
    (by
      intro j U hj hE
      simpa only [hAuxSide] using hCompare j U hj hE)
  have hRadius : 6 * H ≤ 6 * W * K := by linarith only [hHhi]
  exact ⟨fun j center hCenter ↦ hWide.1 j center (fun i ↦ (hCenter i).trans hRadius),
    fun j probe z hProbe hNear ↦ hWide.2 j probe z hProbe (fun i x hx ↦ (hNear i x hx).trans hRadius)⟩

end
end BoseEinstein
