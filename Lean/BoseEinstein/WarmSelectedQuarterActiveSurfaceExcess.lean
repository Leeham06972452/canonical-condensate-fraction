import BoseEinstein.WarmSelectedQuarterPhysicalPressure

/-! The vanishing surface cost of the original selected active quarter field. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness
open scoped Classical Topology

open private torusMeshCenter_mem_threeEighths from BoseEinstein.WarmQuarterArbitraryCoarseEnergy
open private staticFieldSectorExcess_active_quarterField_le from BoseEinstein.WarmQuarterFineCountsFromNativeExchange

noncomputable section

set_option maxHeartbeats 2400000 in
/-- The exact native sparse witness controls the size of any balanced
physical layout covering it, even when its coarse mesh is different. -/
theorem warmQuarter_siteCount_le_growth_of_coarseLayout
    (L : SideLength) {n N p base : ℕ} (hm : 0 < n * N) {K ζ : ℝ} (hK : 0 < K)
    (V : Finset GoodSiteWitness.Position)
    (hV : BalancedPeriodicSites n N (4 * K / torusMeshWidth L (n * N)) ζ V)
    (hValid : ∀ x ∈ V, ∀ j, x j < n * N)
    (hSmall : torusMeshWidth L (n * N) ≤ K) (hWidth : torusMeshWidth L p ≤ (4 * (base : ℝ)) * K)
    (coarse : Finset (Child p)) {fiber : ℕ} (sites : coarse × Fin fiber ↪ Child (n * N))
    (hSites : Finset.univ.map sites = subperiodWitnessSites V hValid)
    (hHome : ∀ i q, torusTrimmedMeshCell L (sites (i, q)) (3 / 8) ⊆ torusMeshCell L i.val) :
    ((subperiodWitnessSites V hValid).card : ℝ) ≤
      ((2 * base + 1 : ℕ) : ℝ) ^ 3 * (54 * (4 * K / torusMeshWidth L (n * N)) ^ ζ) * (coarse.card : ℝ) := by
  classical
  let r := torusMeshWidth L (n * N)
  let R := 4 * K / r
  let S := subperiodWitnessSites V hValid
  let M : ℝ := ((2 * base + 1 : ℕ) : ℝ) ^ 3
  have hr : 0 < r := div_pos L.property (Nat.cast_pos.mpr hm)
  have hR : 1 ≤ R := by
    apply (le_div_iff₀ hr).mpr
    rw [one_mul]
    linarith only [hSmall, hK]
  have hGrowth (center : Axis → ℝ) :
      ((V.filter (PeriodicBox (n * N) center R)).card : ℝ) ≤ 54 * R ^ ζ :=
    hV.2.2.2.2 center R hR le_rfl
  by_cases hC : coarse.Nonempty
  swap
  · have he : coarse = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
    have hEmpty : Fintype.card (coarse × Fin fiber) = 0 := by simp [he]
    have hS : S.card = 0 := by dsimp only [S]; rw [← hSites, Finset.card_map, Finset.card_univ, hEmpty]
    change (S.card : ℝ) ≤ _
    rw [hS, Nat.cast_zero, he, Finset.card_empty, Nat.cast_zero, mul_zero]
  let c : coarse := ⟨hC.choose, hC.choose_spec⟩
  let code (j : Child (n * N)) : GoodSiteWitness.Position := fun d ↦ (j d).val
  have hCode : Function.Injective code := fun i j h ↦ funext fun d ↦ Fin.ext (congrFun h d)
  let g (q : Fin fiber) := code (sites (c, q))
  have hg : Function.Injective g := fun q q' h ↦
    congrArg Prod.snd (sites.injective (hCode h))
  let center : Axis → ℝ := fun d ↦ localTorusPositionLift L (torusMeshCenter L c.val) d / r - 1 / 2
  have hMem (q : Fin fiber) : g q ∈ V.filter (PeriodicBox (n * N) center ((base : ℝ) * R)) := by
    have hVsite : sites (c, q) ∈ subperiodWitnessSites V hValid := by
      rw [← hSites]
      exact Finset.mem_map_of_mem sites (Finset.mem_univ _)
    dsimp only [subperiodWitnessSites] at hVsite
    obtain ⟨x, hx, hSite⟩ := Finset.mem_map.mp hVsite
    have hxV := x.property
    have hCode' : x.val = g q := by
      funext d
      exact congrArg (fun i : Child (n * N) ↦ (i d).val) hSite
    have hIn := hHome c q (torusMeshCenter_mem_threeEighths L hm (sites (c, q)))
    have hDist := sparseField_torusMeshCell_dist_center_le L (Nat.zero_lt_of_lt (c.val 0).isLt) c.val hIn
    have hBox := periodicBox_of_torusDistance_torusMeshCenter_le L hm _ (sites (c, q)) (hDist.trans hWidth)
    have hR' : (4 * (base : ℝ)) * K / r = (base : ℝ) * R := by dsimp only [R]; ring
    rw [hR'] at hBox
    exact Finset.mem_filter.mpr ⟨hCode' ▸ hxV, hBox⟩
  have hFib : (fiber : ℝ) ≤ M * (54 * R ^ ζ) := by
    have h := Finset.card_le_card_of_injOn (s := Finset.univ) g (fun q _ ↦ hMem q) hg.injOn
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact (by exact_mod_cast h : (fiber : ℝ) ≤ ((V.filter (PeriodicBox (n * N) center ((base : ℝ) * R))).card : ℝ)).trans
      (card_periodicBox_le_of_uniform_radius V (zero_lt_one.trans_le hR) hGrowth center)
  have hEq : (S.card : ℝ) = (coarse.card : ℝ) * (fiber : ℝ) := by
    dsimp only [S]
    rw [← hSites, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.cast_mul]
  change (S.card : ℝ) ≤ M * (54 * R ^ ζ) * (coarse.card : ℝ)
  rw [hEq, mul_comm (coarse.card : ℝ) (fiber : ℝ)]
  exact mul_le_mul_of_nonneg_right hFib (Nat.cast_nonneg _)

/-- At an actual maximizing quarter-field sector the free-energy defect,
divided by the total healing surface scale, is bounded by the sparse
growth power. This applies to every admissible layout of the same probes. -/
theorem warmQuarter_activeExcess_div_surface_le (b : Box) (v : Interaction) (T : Temperature)
    {n N p widthBase : ℕ} (hm : 0 < n * N) {K ζ : ℝ} (hK : 0 < K)
    (V : Finset GoodSiteWitness.Position)
    (hV : BalancedPeriodicSites n N (4 * K / torusMeshWidth b.side (n * N)) ζ V)
    (hValid : ∀ x ∈ V, ∀ j, x j < n * N)
    (hSmall : torusMeshWidth b.side (n * N) ≤ K)
    (hWidth : torusMeshWidth b.side p ≤ (4 * (widthBase : ℝ)) * K)
    (C : Finset (Child p)) (hC : C.Nonempty) {fiber : ℕ} (sites : C × Fin fiber ↪ Child (n * N))
    (hSites : Finset.univ.map sites = subperiodWitnessSites V hValid)
    (hHome : ∀ i q, torusTrimmedMeshCell b.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell b.side i.val)
    {gain μ : ℝ} (hGain : gain ∈ Icc (0 : ℝ) 1) (hDensity : b.density ≤ 2)
    (j : Fin (b.particles + 1)) (hZ : 0 < interactionPartitionFunction b v T)
    (hSupport : canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤
      canonicalFreeEnergy (b.withParticles j) v T) :
    let r := torusMeshWidth b.side (n * N)
    let S := subperiodWitnessSites V hValid
    let w := sparseProbeQuarterField b.side S gain
    staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j →
    let E := staticFieldSectorExcess b v T w (-1) μ j
    0 ≤ E ∧ E / ((C.card : ℝ) * K) ≤
      (((2 * widthBase + 1 : ℕ) : ℝ) ^ 3 * (54 * (4 : ℝ) ^ ζ) / 32) * (r / K) ^ (1 - ζ) := by
  intro r S w hActive E
  let M : ℝ := ((2 * widthBase + 1 : ℕ) : ℝ) ^ 3
  have hr : 0 < r := div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hVolume : 0 < (C.card : ℝ) * K := mul_pos (Nat.cast_pos.mpr hC.card_pos) hK
  have hCount : (S.card : ℝ) ≤ M * (54 * (4 * K / r) ^ ζ) * (C.card : ℝ) :=
    warmQuarter_siteCount_le_growth_of_coarseLayout b.side hm hK V hV hValid hSmall hWidth C sites hSites hHome
  have hw := sparseProbeQuarterField_measurable b.side S gain
  have hw₀ := sparseProbeQuarterField_nonneg b.side S hGain.1
  have hwAbs (x : Torus b.side) : |w x| ≤ gain / r ^ 2 :=
    (abs_of_nonneg (hw₀ x)).trans_le (sparseProbeQuarterField_le b.side S hGain.1 x)
  have hNonneg := (staticFieldSectorExcess_le_of_active b v T hw hw₀ hwAbs zero_le_one μ j hZ hSupport hActive).1
  refine ⟨hNonneg, (div_le_iff₀ hVolume).mpr ?_⟩
  have hE := staticFieldSectorExcess_active_quarterField_le b v T hm S hGain.1 μ j hZ hSupport hActive
  have hDensity₀ : 0 ≤ b.density := div_nonneg (Nat.cast_nonneg _) b.volume_pos.le
  have hCharge := (mul_le_of_le_one_left hDensity₀ hGain.2).trans hDensity
  have hPow : (4 * K / r) ^ ζ = (4 : ℝ) ^ ζ * (K / r) ^ ζ := by
    rw [mul_div_assoc, Real.mul_rpow (by norm_num) (div_nonneg hK.le hr.le)]
  have hRatio : (r / K) ^ (1 - ζ) = (r / K) * (K / r) ^ ζ := by
    rw [Real.rpow_sub (div_pos hr hK), Real.rpow_one, Real.div_rpow hr.le hK.le, Real.div_rpow hK.le hr.le]
    field_simp [(Real.rpow_pos_of_pos hr ζ).ne', (Real.rpow_pos_of_pos hK ζ).ne']
  calc
    E ≤ gain * b.density * (S.card : ℝ) * r / 64 := hE
    _ ≤ 2 * (S.card : ℝ) * r / 64 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCharge (Nat.cast_nonneg _)) hr.le) (by norm_num)
    _ ≤ 2 * (M * (54 * (4 * K / r) ^ ζ) * (C.card : ℝ)) * r / 64 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCount (by norm_num)) hr.le) (by norm_num)
    _ = (M * (54 * (4 : ℝ) ^ ζ) / 32) * (r / K) ^ (1 - ζ) * ((C.card : ℝ) * K) := by
      rw [hPow, hRatio]
      field_simp [hK.ne']
      ring

/-- Uniform active-sector surface budget on the selected large layouts. -/
def WarmSelectedQuarterActiveSurfaceBudget (A W gain budget : ℝ)
    (b : Box) (v : Interaction) (T : Temperature) (K μ : ℝ) {m : ℕ} (S : Finset (Child m)) : Prop :=
  ∀ {p fiber : ℕ} (coarse : Finset (Child p)) (sites : coarse × Fin fiber ↪ Child m), coarse.Nonempty →
    let H := torusMeshWidth b.side p
    A * K ≤ H → H ≤ W * K → Finset.univ.map sites = S →
    (∀ i q, torusTrimmedMeshCell b.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell b.side i.val) →
    ∀ (j : Fin (b.particles + 1)),
    let w := sparseProbeQuarterField b.side S gain
    staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j →
    let E := staticFieldSectorExcess b v T w (-1) μ j
    0 ≤ E ∧ E ≤ budget * ((coarse.card : ℝ) * K)

set_option maxHeartbeats 2300000 in
/-- For every fixed surface-energy tolerance, the actual maximizing
quarter-field Gibbs state spends at most that tolerance after the ordered
limits. The selected coarse scale is fixed before choosing the tolerance. -/
theorem eventually_warmSelectedQuarterActiveSurfaceBudget
    (coarseFactor : ℕ) (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ gain budget : ℝ} (hζ : ζ < 1)
    (hGain : gain ∈ Icc (0 : ℝ) 1) (hBudget : 0 < budget) :
    EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
      (WarmSelectedQuarterActiveSurfaceBudget (4 * (coarseFactor : ℝ))
        (4 * ((coarseFactor * base : ℕ) : ℝ)) gain budget) := by
  let M : ℝ := ((2 * (coarseFactor * base) + 1 : ℕ) : ℝ) ^ 3 * (54 * (4 : ℝ) ^ ζ) / 32
  have hExp : 0 < 1 - ζ := sub_pos.mpr hζ
  have hLimit : Tendsto (fun x : ℝ ↦ M * x ^ (1 - ζ)) (𝓝 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 _ (.inr hExp.le)).tendsto.const_mul M)
    simpa only [Real.zero_rpow hExp.ne', mul_zero] using h
  obtain ⟨q, hq, hClose⟩ :=
    Metric.mem_nhds_iff.mp (hLimit.eventually_lt_const hBudget)
  have hHealing := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  have hFree := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  unfold EventuallyWarmRoundedWitnesses
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with nominal hNominal
  filter_upwards [hHealing.eventually_ge_atTop (1 : ℝ),
    hHealing.eventually_ge_atTop ((base : ℝ) * nominal),
    hHealing.eventually_ge_atTop ((base : ℝ) * nominal / q), hPart, hFree]
    with i hiK hiR hiQ hiPart hiFree
  have hDensity := ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_lt_const
    (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hiPart, hiFree, hDensity] with box hbPart hbFree hbDensity
  intro b w τ K μ mesh m r n N V hV hValid
  let S := subperiodWitnessSites V hValid
  have hZ : 0 < interactionPartitionFunction b w τ := (hbPart 0 (Nat.zero_le _)).2.1
  have hSupport (j : Fin (b.particles + 1)) :
      canonicalFreeEnergy b w τ - μ * ((b.particles : ℝ) - j.val) ≤
        canonicalFreeEnergy (b.withParticles j) w τ := by
    have hj : j.val ≤ b.particles := Nat.le_of_lt_succ j.isLt
    have h := hbFree (b.particles - j.val) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj, Nat.cast_sub hj] at h
  have hMesh : m = n * N := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hK : 0 < K := zero_lt_one.trans_le hiK
  have hFine : r ∈ Ico nominal ((base : ℝ) * nominal) := by
    change torusMeshWidth b.side mesh.siteCount ∈ _
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem
  have hRatio : r / K ∈ Metric.ball 0 q := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (zero_le_one.trans (hNominal.trans hFine.1)) hK.le)]
    apply (div_lt_iff₀ hK).mpr
    exact hFine.2.trans_le (by
      have h := (div_le_iff₀ hq).mp hiQ
      simpa only [mul_comm] using h)
  have hBound : M * (r / K) ^ (1 - ζ) ≤ budget := (hClose hRatio).le
  have hm : 0 < m := mesh.siteCount_pos hBase
  clear_value m n N
  subst m
  intro p fiber C sites hC H hHlo hHhi hSites hHome j field hj E
  have h := warmQuarter_activeExcess_div_surface_le b w τ hm hK V hV hValid (hFine.2.le.trans hiR)
    hHhi C hC sites hSites hHome hGain hbDensity.le j hZ (hSupport j) hj
  have hVol : 0 < (C.card : ℝ) * K := mul_pos (Nat.cast_pos.mpr hC.card_pos) hK
  exact ⟨h.1, (div_le_iff₀ hVol).mp (h.2.trans hBound)⟩

end
end BoseEinstein
