import BoseEinstein.WarmSelectedRoundedWitness
import BoseEinstein.WarmQuarterFineCountsFromNativeExchange

/-! Native fine tests on the large selected coarse layout. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness
open scoped Classical Topology
open private staticFieldSectorExcess_active_quarterField_le from BoseEinstein.WarmQuarterFineCountsFromNativeExchange

noncomputable section

/-- The coarse filling floor on every admissible layout of the original
maximizing quarter-field law. -/
def WarmSelectedQuarterActiveCoarseFilling (A W gain δ thermal : ℝ)
    (b : Box) (v : Interaction) (T : Temperature) (K μ : ℝ) {m : ℕ} (S : Finset (Child m)) : Prop :=
  ∀ {p fiber : ℕ} (coarse : Finset (Child p)) (sites : coarse × Fin fiber ↪ Child m), coarse.Nonempty →
    let H := torusMeshWidth b.side p
    4 * K ≤ H → A * K ≤ H → H ≤ W * K → Finset.univ.map sites = S →
    (∀ i q, torusTrimmedMeshCell b.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell b.side i.val) →
    (Pairwise fun i j : coarse ↦ 30 * H ≤ torusDistance b.side
      (torusMeshCenter b.side i.val) (torusMeshCenter b.side j.val)) →
    ∀ (j : Fin (b.particles + 1)),
    let w := sparseProbeQuarterField b.side S gain
    let B := b.withParticles j
    let η := canonicalStaticFieldTiltedLaw B v T w (-1)
    staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j →
    (thermal + δ / 2) * ((coarse.card : ℝ) * H ^ 3) ≤
      ∫ x, canonicalTerminalCount B (exchangeCoarseMeshRegion b.side coarse) (fun _ ↦ univ) x ∂η

/-- The two exact fine count budgets with the active count floor at the selected scale. -/
def WarmSelectedQuarterFineCountsAndFilling (r₀ A W gain δ thermal clearance : ℝ)
    (b : Box) (v : Interaction) (T : Temperature) (K μ : ℝ) {m : ℕ} (S : Finset (Child m)) : Prop :=
  ∀ {p fiber : ℕ} (coarse : Finset (Child p)) (sites : coarse × Fin fiber ↪ Child m), coarse.Nonempty →
    let H := torusMeshWidth b.side p
    4 * K ≤ H → A * K ≤ H → H ≤ W * K → Finset.univ.map sites = S →
    (∀ i q, torusTrimmedMeshCell b.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell b.side i.val) →
    (Pairwise fun i j : coarse ↦ 30 * H ≤ torusDistance b.side
      (torusMeshCenter b.side i.val) (torusMeshCenter b.side j.val)) →
    ∀ (j : Fin (b.particles + 1)),
    let w := sparseProbeQuarterField b.side S gain
    let B := b.withParticles j
    let η := canonicalStaticFieldTiltedLaw B v T w (-1)
    staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j →
    ((thermal + δ / 2) * ((coarse.card : ℝ) * H ^ 3) ≤
      ∫ x, canonicalTerminalCount B (exchangeCoarseMeshRegion b.side coarse) (fun _ ↦ univ) x ∂η) ∧
      SparseProbeWarmFineCountBudgets b.side coarse (η.map (fun x ↦ x.2.1.1)) r₀ clearance δ

set_option maxHeartbeats 2600000 in
/-- Choose two exchange widths and one exact warm fine refinement. The
coarse upper input is supplied by the first exchange width, independently
of the healing mesh used by the second one. -/
theorem exists_warmSelectedQuarterFineCountsAndFilling_of_canonicalExchange
    {base : ℕ} (f : ℝ → ℝ) (hf : Measurable f) (hf₀ : ∀ r, 0 ≤ f r)
    {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x))
    {A₀ δ β₀ D thermal : ℝ} (hδ : 0 < δ) (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hThermal : 0 ≤ thermal) :
    ∃ coarseWidth fineWidth r₀ clearance εu : ℝ,
      0 < coarseWidth ∧ coarseWidth < 1 ∧ 0 < fineWidth ∧ fineWidth ≤ 1 ∧
      0 < r₀ ∧ 0 < clearance ∧ 0 < εu ∧
      ∀ (b : Box) (v : Interaction) (T : Temperature) {K μ gain ζ : ℝ},
        let u := v.scatteringLength
        u ≤ εu → β₀ ≤ T.val⁻¹ / rescaledKineticCoefficient → 1 ≤ K → u * K ^ 3 = K →
        LocalTorusComparisonProfile (nativeCoarseAuxiliaryInteraction v) f u R₀ →
        0 < interactionPartitionFunction b v T → b.density ≤ 2 → 0 ≤ gain → gain ≤ 1 → ζ ≤ 1 →
        (∀ j : Fin (b.particles + 1),
          canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤
            canonicalFreeEnergy (b.withParticles j) v T) →
        CanonicalCoarseExchangeAuxiliary D coarseWidth b v T K μ →
        CanonicalCoarseExchangeAuxiliary D fineWidth b v T K μ →
        ∀ {m n N : ℕ} (_hMesh : m = n * N) (_hm : 0 < m) (V : Finset GoodSiteWitness.Position),
          BalancedPeriodicSites n N (4 * K / torusMeshWidth b.side m) ζ V →
          ∀ hValid : ∀ x ∈ V, ∀ j, x j < m,
          torusMeshWidth b.side m ≤ K →
          let S := subperiodWitnessSites V hValid
          WarmSelectedQuarterActiveCoarseFilling A₀ (4 * (base : ℝ)) gain δ thermal b v T K μ S →
          WarmSelectedQuarterFineCountsAndFilling r₀ A₀ (4 * (base : ℝ)) gain δ thermal clearance b v T K μ S := by
  obtain ⟨coarseWidth, Dcoarse, uCoarse, hc, hc₁, hDcoarse, huCoarse, hCount⟩ :=
    exists_canonicalExchangeCoarseUpper_of_auxiliary f hf hf₀ hM hSupp hPos hβ₀ hD
  let C : ℝ := 216 * ((2 * base + 1 : ℕ) : ℝ) ^ 3
  let E₀ := 2 * C / 64
  have hE₀ : 0 ≤ E₀ := by dsimp only [E₀, C]; positivity
  obtain ⟨fineWidth, r₀, clearance, uFine, hl, hl₁, hr₀, hClear, huFine, hMicro⟩ :=
    exists_sparseProbeWarm_activeFineCountBudgets_of_nativeExchange f hf hf₀ hM hSupp hPos
      (W := 4 * (base : ℝ)) (e := E₀) hδ hβ₀ hD hDcoarse hE₀
  let safe (w : ℝ) := min ((w / 2) ^ 2) (w / (4 * max 1 R₀))
  let εu := min (min uCoarse uFine) (min (safe coarseWidth) (safe fineWidth))
  have hDen : 0 < 4 * max 1 R₀ := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))
  have hSafe {w : ℝ} (hw : 0 < w) : 0 < safe w :=
    lt_min (sq_pos_of_pos (half_pos hw)) (div_pos hw hDen)
  refine ⟨coarseWidth, fineWidth, r₀, clearance, εu, hc, hc₁, hl, hl₁, hr₀, hClear,
    lt_min (lt_min huCoarse huFine) (lt_min (hSafe hc) (hSafe hl)), ?_⟩
  intro b v T K μ gain ζ u hSmall hβ hK hScale hProfile hZ hDensity hGain hGain₁ hζ hSupport
    hCoarseAux hFineAux m n N hMesh hm V hV hValid hFineWidth S hFill
  subst m
  have hu : 0 < u := v.scatteringLength_pos
  have hCoarse : u ≤ safe coarseWidth := hSmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hFine : u ≤ safe fineWidth := hSmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hRange {w : ℝ} (hw : u ≤ safe w) : u * R₀ ≤ w / 4 := by
    have h := (le_div_iff₀ hDen).mp (hw.trans (min_le_right _ _))
    have hm := mul_le_mul_of_nonneg_left (le_max_right 1 R₀) hu.le
    linarith only [h, hm, show u * (4 * max 1 R₀) = 4 * (u * max 1 R₀) by ring]
  have hUpper : CanonicalExchangeCoarseUpper Dcoarse b v T K μ :=
    hCount b v T
      (hSmall.trans ((min_le_left _ _).trans (min_le_left _ _))) (hCoarse.trans (min_le_left _ _))
      (hRange hCoarse) hβ hK hScale hProfile hSupport hCoarseAux
  let A := coldExchangeAuxiliarySide K (zero_lt_one.trans_le hK)
  let vAux := nativeCoarseAuxiliaryInteraction v
  obtain ⟨m, hm₀, hWidth, hWidth', hFineAux⟩ := hFineAux.exists_standardGrid hK
  let _ : NeZero m := ⟨hm₀.ne'⟩
  have hBoth {p fiber : ℕ} (coarse : Finset (Child p)) (sites : coarse × Fin fiber ↪ Child (n * N))
      (hC : coarse.Nonempty) (hHlo : 4 * K ≤ torusMeshWidth b.side p)
      (hSelected : A₀ * K ≤ torusMeshWidth b.side p)
      (hHhi : torusMeshWidth b.side p ≤ (4 * (base : ℝ)) * K)
      (hSites : Finset.univ.map sites = S)
      (hHome : ∀ i q, torusTrimmedMeshCell b.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell b.side i.val)
      (hSep : Pairwise fun i j : coarse ↦ 30 * torusMeshWidth b.side p ≤
        torusDistance b.side (torusMeshCenter b.side i.val) (torusMeshCenter b.side j.val))
      (j : Fin (b.particles + 1)) :
      let w := sparseProbeQuarterField b.side S gain
      let B := b.withParticles j
      let η := canonicalStaticFieldTiltedLaw B v T w (-1)
      staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j →
      ((thermal + δ / 2) * ((coarse.card : ℝ) * torusMeshWidth b.side p ^ 3) ≤
        ∫ x, canonicalTerminalCount B (exchangeCoarseMeshRegion b.side coarse) (fun _ ↦ univ) x ∂η) ∧
        SparseProbeWarmFineCountBudgets b.side coarse (η.map (fun x ↦ x.2.1.1)) r₀ clearance δ := by
    intro w B η hActive
    have hLower := hFill coarse sites hC hHlo hSelected hHhi hSites hHome hSep j hActive
    have hV₀ : 0 < (coarse.card : ℝ) * torusMeshWidth b.side p ^ 3 :=
      mul_pos (Nat.cast_pos.mpr hC.card_pos) (pow_pos (by linarith only [hK, hHlo]) 3)
    have hj := sparseProbeWarm_positiveSector_of_positive_count b j _ η
      ((mul_pos (by linarith only [hThermal, hδ]) hV₀).trans_le hLower)
    have hSites' := warmQuarter_siteCount_mul_width_le_of_coarseLayout b.side hm
      (zero_lt_one.trans_le hK) hζ V hV hValid hFineWidth hHhi coarse sites hSites hHome
    have hDensity₀ : 0 ≤ b.density := div_nonneg (Nat.cast_nonneg _) b.volume_pos.le
    have hField : 0 ≤ (S.card : ℝ) * torusMeshWidth b.side (n * N) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg b.side.property.le (Nat.cast_nonneg _))
    have hBudget : staticFieldSectorExcess b v T w (-1) μ j ≤ E₀ * (coarse.card : ℝ) * K := by
      refine (staticFieldSectorExcess_active_quarterField_le b v T hm S hGain μ j hZ (hSupport j) hActive).trans ?_
      have hCharge : gain * b.density ≤ 2 :=
        (mul_le_of_le_one_left hDensity₀ hGain₁).trans hDensity
      have h := (mul_le_mul_of_nonneg_right hCharge hField).trans
        (mul_le_mul_of_nonneg_left hSites' (by norm_num : (0 : ℝ) ≤ 2))
      dsimp only [E₀, C]
      linarith only [h]
    refine ⟨hLower, hMicro b A v vAux T S coarse rfl hu
      (hSmall.trans ((min_le_left _ _).trans (min_le_right _ _))) (hFine.trans (min_le_left _ _))
      (hRange hFine) hβ hK hWidth hWidth' hScale hHlo hHhi hSep hGain hProfile hZ
      j hActive (hSupport j) hBudget ?_ ?_⟩
    · intro U hU s
      have h := hUpper hm₀ hWidth hWidth' j hj U s
      change staticFieldSectorExcess b v T w (-1) μ j = U.canonicalExchangeExcess T μ at hU
      rwa [hU]
    · intro U hU hn s hs
      have hS : s.Nonempty := Finset.card_pos.mp (hC.card_pos.trans_le hs)
      have h := hFineAux j hj U hn s hS
      change staticFieldSectorExcess b v T w (-1) μ j = U.canonicalExchangeExcess T μ at hU
      rwa [hU]
  intro p fiber
  exact hBoth (p := p) (fiber := fiber)

set_option maxHeartbeats 2300000 in
/-- Choose the exact warm fine test parameters before the gain and the
three ordered limits. The only field-specific input is the original active
coarse count floor. -/
theorem exists_eventually_warmSelectedQuarterFineCountsAndFilling_of_canonicalExchange_of_reducedTemperatureLimit
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (coarseFactor : ℕ) (hBase : 0 < base) {ζ δ D : ℝ} (hζ : ζ ≤ 1) (hδ : 0 < δ) (hD : 0 ≤ D)
    (hExchange : EventuallyNativeCoarseExchange D v ρ T hρ) :
    ∃ r₀ > (0 : ℝ), ∃ clearance > (0 : ℝ), ∀ {gain : ℝ}, gain ∈ Icc (0 : ℝ) 1 →
      EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
        (WarmSelectedQuarterActiveCoarseFilling (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain δ (θ ^ (3 / 2 : ℝ))) →
      EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
        (WarmSelectedQuarterFineCountsAndFilling r₀ (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance) := by
  let β₀ := (idealTemperature 1)⁻¹ / rescaledKineticCoefficient
  have hβ₀ : 0 < β₀ := div_pos (inv_pos.mpr (idealTemperature_pos one_pos)) rescaledKineticCoefficient_pos
  have hThermal : 0 ≤ θ ^ (3 / 2 : ℝ) := Real.rpow_nonneg hθ _
  obtain ⟨f, M, R₀, hMeas, hNonneg, hBound, hSupp, hPos, hProfile⟩ :=
    exists_nativeCoarseExchangeComparisonProfile_of_densityDilation v
  obtain ⟨coarseWidth, fineWidth, r₀, clearance, εu, hCoarse, hCoarse₁, hFine, hFine₁,
      hr₀, hClearance, hεu, hCounts⟩ :=
    exists_warmSelectedQuarterFineCountsAndFilling_of_canonicalExchange
      (base := coarseFactor * base) (A₀ := 4 * (coarseFactor : ℝ))
      f hMeas hNonneg hBound hSupp hPos hδ hβ₀ hD hThermal
  refine ⟨r₀, hr₀, clearance, hClearance, ?_⟩
  intro gain hGain hFill
  have hNative := eventually_nativeInverseTemperature_ge_of_reducedTemperature_lt_one ρ T hρ hθ₁ hWarm
  have hHealing := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ hθ₁ hWarm
  have hFree := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀ hθ hθ₁ hWarm
  have hu : Tendsto (fun i ↦ (v.densityDilation (hρ i)).scatteringLength) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const v.scatteringLength
  unfold EventuallyWarmRoundedWitnesses at hFill ⊢
  filter_upwards [hFill] with nominal hNominal
  filter_upwards [hNominal, hNative,
    hHealing.eventually_ge_atTop (1 : ℝ), hHealing.eventually_ge_atTop ((base : ℝ) * nominal),
    hu.eventually_le_const hεu, hPart, hFree, hExchange hCoarse hCoarse₁.le, hExchange hFine hFine₁]
    with i hiFill hiβ hiHealing hiScale hiSmall hiPart hiFree hiCoarse hiFine
  have hDensity := ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_lt_const
    (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hiFill, hiPart, hiFree, hiCoarse, hiFine, hDensity]
    with box hbFill hbPart hbFree hbCoarse hbFine hbDensity
  intro b w τ K μ mesh m r n N V hV hValid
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
  have hScale : w.scatteringLength * K ^ 3 = K := by rw [pow_succ, ← mul_assoc, huK, one_mul]
  have hMesh : m = n * N := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hWidth : r ≤ K := by
    change torusMeshWidth b.side mesh.siteCount ≤ K
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem.2.le.trans hiScale
  intro p fiber
  exact hCounts b w τ hiSmall (div_le_div_of_nonneg_right hiβ rescaledKineticCoefficient_pos.le)
    hiHealing hScale (hProfile (hρ i)) hZ hbDensity.le hGain.1 hGain.2 hζ hSupport hbCoarse hbFine
    hMesh (mesh.siteCount_pos hBase) V hV hValid hWidth (hbFill mesh V hV hValid) (p := p) (fiber := fiber)

/-- Specialization to positive limiting reduced temperature. -/
theorem exists_eventually_warmSelectedQuarterFineCountsAndFilling_of_canonicalExchange
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (coarseFactor : ℕ) (hBase : 0 < base) {ζ δ D : ℝ} (hζ : ζ ≤ 1) (hδ : 0 < δ) (hD : 0 ≤ D)
    (hExchange : EventuallyNativeCoarseExchange D v ρ T hρ) :
    ∃ r₀ > (0 : ℝ), ∃ clearance > (0 : ℝ), ∀ {gain : ℝ}, gain ∈ Icc (0 : ℝ) 1 →
      EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
        (WarmSelectedQuarterActiveCoarseFilling (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain δ (θ ^ (3 / 2 : ℝ))) →
      EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
        (WarmSelectedQuarterFineCountsAndFilling r₀ (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance) :=
  exists_eventually_warmSelectedQuarterFineCountsAndFilling_of_canonicalExchange_of_reducedTemperatureLimit v ρ T hρ hρ₀ hθ.le hθ₁ hWarm coarseFactor hBase hζ hδ hD hExchange

end
end BoseEinstein
