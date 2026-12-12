import BoseEinstein.SparseProbeHardSphereColdQuarterOrderedCaps
import BoseEinstein.SparseProbeColdQuarterClippedCutLoss

/-! # The hard-sphere cold subperiod reduction to filling and fine counts -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness OAI.HardSphere
open scoped Classical ENNReal Topology

noncomputable section

/-- The measured coarse filling and the two fine occupancy tests in a
maximizing sector of the exact selected quarter field. -/
def HardSphereColdQuarterRoundedFillFine (A₀ W ε δ r₀ clearance : ℝ)
    (full : Box) (v : Interaction) (T : Temperature) (K μ : ℝ) {m : ℕ} (S : Finset (Child m)) : Prop :=
  ∀ {n fiber : ℕ} (coarse : Finset (Child n)) (sites : coarse × Fin fiber ↪ Child m),
    coarse.Nonempty →
    let H := torusMeshWidth full.side n
    A₀ * K ≤ H → H ≤ W * K → Finset.univ.map sites = S →
    (∀ i q, torusTrimmedMeshCell full.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell full.side i.val) →
    (Pairwise fun i j : coarse ↦ 30 * H ≤
      torusDistance full.side (torusMeshCenter full.side i.val) (torusMeshCenter full.side j.val)) →
    let w := sparseProbeQuarterField full.side S ε
    ∃ j : Fin (full.particles + 1),
      let B := full.withParticles j
      let V := (coarse.card : ℝ) * H ^ 3
      let η := canonicalStaticFieldTiltedLaw B v T w (-1)
      staticFieldMaxSectorRatio full v T w (-1) μ = staticFieldSectorRatio full v T w (-1) μ j ∧
      ENNReal.ofReal (δ * V) ≤ (∫⁻ x in ⋃ i : coarse, torusMeshCell full.side i.val,
        canonicalStaticFieldCutOneBodyDensity B v T w (-1) x) ∧
      SparseProbeWarmFineCountBudgets full.side coarse (η.map (fun p ↦ p.2.1.1)) r₀ clearance δ

set_option maxHeartbeats 3200000 in
/-- Coarse filling gives a non-vacuum active sector. The counted shifted
fine cells then give the stationary loss for exactly its clipped gate. -/
theorem exists_hardSphereColdQuarterRoundedData_of_fillFine
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ cap : ℕ, ∀ (full : Box) (a : SideLength) (T : Temperature) (K μ : ℝ) {m : ℕ}
      (S : Finset (Child m)) {A₀ W ε δ A clearance : ℝ},
      4 ≤ A₀ → 1 ≤ K → 0 ≤ ε → 0 < δ →
      0 < interactionPartitionFunction full (.hardSphere a) T →
      HardSphereColdQuarterRoundedCaps A₀ W ε A full (.hardSphere a) T K μ S →
      HardSphereColdQuarterRoundedFillFine A₀ W ε δ r₀ clearance full (.hardSphere a) T K μ S →
      HardSphereColdQuarterRoundedData A₀ W ε δ A clearance cap full (.hardSphere a) T K μ S := by
  obtain ⟨cap, hClipped⟩ := exists_sparseProbeColdQuarter_clippedCutLoss_of_fineCounts hr₀
  refine ⟨cap, ?_⟩
  intro full a T K μ m S A₀ W ε δ A clearance hA₀ hK hε hδ hZ hCap hData
    n fiber coarse sites hNonempty H hHlo hHhi hSites hHome hSep
  have hH : 1 ≤ H := by
    have h := mul_le_mul_of_nonneg_right hA₀ (zero_le_one.trans hK)
    linarith only [h, hHlo, hK]
  have hH₀ := zero_lt_one.trans_le hH
  obtain ⟨j, hActive, hFill, hFine⟩ := hData coarse sites hNonempty hHlo hHhi hSites hHome hSep
  let v := Interaction.hardSphere a
  let B := full.withParticles j
  let w := sparseProbeQuarterField full.side S ε
  have hCard : 0 < (coarse.card : ℝ) := Nat.cast_pos.mpr hNonempty.card_pos
  have hLower : 0 < δ * ((coarse.card : ℝ) * H ^ 3) := mul_pos hδ (mul_pos hCard (pow_pos hH₀ 3))
  have hj₀ : 0 < j.val := by
    by_contra! h
    have hEmpty : B.particles = 0 := Nat.eq_zero_of_le_zero h
    have hZero := canonicalStaticFieldCutOneBodyDensity_eq_zero_of_particles_eq_zero hEmpty v T w (-1)
    change ENNReal.ofReal (δ * ((coarse.card : ℝ) * H ^ 3)) ≤
      ∫⁻ x in ⋃ i : coarse, torusMeshCell full.side i.val, canonicalStaticFieldCutOneBodyDensity B v T w (-1) x at hFill
    rw [hZero] at hFill
    simp only [Pi.zero_apply, lintegral_zero] at hFill
    exact ((ENNReal.ofReal_pos.mpr hLower).not_ge hFill).elim
  have hZB : 0 < interactionPartitionFunction B v T :=
    wholePeriod_partition_pos_withParticles_le full v T hZ (Nat.le_of_lt_succ j.isLt)
  have hw : Measurable w := sparseProbeQuarterField_measurable full.side S ε
  have hwAbs (x : Torus full.side) : |w x| ≤ ε / (torusMeshWidth full.side m) ^ 2 := by
    rw [abs_of_nonneg (sparseProbeQuarterField_nonneg full.side S hε x)]
    exact sparseProbeQuarterField_le full.side S hε x
  obtain ⟨fine, hf, hGap, hCount⟩ := hClipped B v T coarse hZB hw hwAbs hH hSep hFine cap le_rfl
  have hPrev : j.val - 1 + 1 = j.val := Nat.sub_add_cancel hj₀
  have hPrevBound : j.val - 1 + 1 ≤ full.particles := hPrev.symm ▸ Nat.le_of_lt_succ j.isLt
  have hjEq : (⟨j.val - 1 + 1, Nat.lt_succ_of_le hPrevBound⟩ : Fin (full.particles + 1)) = j :=
    Fin.ext hPrev
  have hCap' := hCap coarse sites hNonempty hHlo hHhi hSites hHome hSep
  unfold HardSphereColdQuarterSelectedInput
  refine ⟨by simpa only [hSites] using hCap', j.val - 1, hPrevBound, fine, hf, hGap, ?_⟩
  simp only [hSites]
  let P (k : Fin (full.particles + 1)) : Prop :=
    let B' := full.withParticles k
    let U := sparseProbeColdQuarterAnchorCell full.side H (fun (i : coarse) ↦ sparseProbeWarmCoarseOrigin full.side i.val)
    let F (i : sparseProbeWarmFineAnchorCells full.side (n := fine) coarse) := halfShiftedTorusMeshCell full.side i.val.1 i.val.2
    staticFieldMaxSectorRatio full v T w (-1) μ = staticFieldSectorRatio full v T w (-1) μ k ∧
      ENNReal.ofReal (δ * ((coarse.card : ℝ) * H ^ 3)) ≤
        (∫⁻ x in ⋃ i : coarse, torusMeshCell full.side i.val, canonicalStaticFieldCutOneBodyDensity B' v T w (-1) x) ∧
      2 * (∫⁻ p, ENNReal.ofReal (quarterAnchorCutLoss B' U F cap p.2.1.1)
        ∂canonicalStaticFieldTiltedLaw B' v T w (-1)) ≤ ENNReal.ofReal (δ / 6 * ((coarse.card : ℝ) * H ^ 3))
  change P ⟨j.val - 1 + 1, Nat.lt_succ_of_le hPrevBound⟩
  rw [hjEq]
  exact ⟨hActive, hFill, hCount⟩

set_option maxHeartbeats 4200000 in
/-- The selected hard-sphere subperiod barrier requires only the native
coarse filling and two fine occupancy counts in one maximizing sector.
The auxiliary wide cap and all path costs are supplied on the same layout. -/
theorem exists_ordered_hardSphereColdQuarter_pressure_of_fillFine
    (a : SideLength) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝[>] 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor) (hBase : 0 < base)
    {ζ δ r₀ clearance armLimit : ℝ} (hζ : ζ < 1) (hδ : 0 < δ) (hr₀ : 0 < r₀) (hClear : 0 < clearance)
    (hArmLimit : 0 < armLimit) :
    ∃ arm ∈ Ioc (0 : ℝ) armLimit, ∃ εMax > (0 : ℝ), ∃ density > (0 : ℝ),
    ∀ {ε : ℝ}, 0 < ε → ε ≤ εMax →
    EventuallyColdSelectedRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ
      (fun full v τ K μ _ S ↦
        4 * arm ≤ v.scatteringLength * τ.val⁻¹ →
          HardSphereColdQuarterRoundedFillFine (4 * (coarseFactor : ℝ))
            (4 * ((coarseFactor * base : ℕ) : ℝ)) ε δ r₀ clearance full v τ K μ S) →
    EventuallyColdSelectedRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ
      (fun full v τ _ μ m S ↦
        4 * arm ≤ v.scatteringLength * τ.val⁻¹ →
        let r := torusMeshWidth full.side m
        let inner := coldProbeHalfRegion full.side S (torusMeshCenter full.side) (r / 4)
        sparseProbeQuarterActiveDensity full v τ S ε μ density ∧
        (ε * density / 64) * (S.card : ℝ) * r ≤
          -canonicalStaticFieldPressure full v τ (inner.indicator (fun _ ↦ (1 : ℝ))) (-(ε / r ^ 2))) := by
  have hρzero := hρ₀.mono_right nhdsWithin_le_nhds
  obtain ⟨A, hA, hCaps⟩ := exists_ordered_hardSphereColdQuarterCaps a ρ T hρ hρ₀ hCold hCoarseFactor hBase hζ.le
  obtain ⟨cap, hFill⟩ := exists_hardSphereColdQuarterRoundedData_of_fillFine hr₀
  obtain ⟨arm, hArm, εRaw, hεRaw, density, hDensity, hPressure⟩ :=
    exists_ordered_hardSphereColdQuarter_pressure_of_selectedData a ρ T hρ hρzero hCold hCoarseFactor hBase
      hζ hδ hA hClear hArmLimit cap
  refine ⟨arm, hArm, min εRaw 1, lt_min hεRaw one_pos, density, hDensity, ?_⟩
  intro ε hε hSmall hInput
  apply hPressure hε (hSmall.trans (min_le_left _ _))
  have hCap := hCaps ε ⟨hε.le, hSmall.trans (min_le_right _ _)⟩
  have hK := tendsto_densityDilationHealingLength (.hardSphere a) ρ hρ hρzero
  have hZ := (eventually_volumeThenDilute ρ).1
    (eventually_scaledBox_partition_pos_volumeThenDilute (.hardSphere a) ρ hρ T hρzero)
  unfold EventuallyColdSelectedRoundedWitnesses EventuallyWarmRoundedWitnesses at hInput hCap ⊢
  filter_upwards [hInput, hCap] with nominal hnInput hnCap
  filter_upwards [hnInput, hnCap, hZ, hK.eventually_ge_atTop (1 : ℝ)] with i hiInput hiCap hiZ hiK
  filter_upwards [hiInput, hiCap, hiZ] with box hbInput hbCap hbZ
  intro b w τ K μ mesh m r n N V hV hValid hPeriod
  let S := subperiodWitnessSites V hValid
  let a' : SideLength := ⟨w.scatteringLength, w.scatteringLength_pos⟩
  have hw : w = .hardSphere a' := rfl
  have hA₀ : (4 : ℝ) ≤ 4 * (coarseFactor : ℝ) := by
    have h : (1 : ℝ) ≤ coarseFactor := Nat.one_le_cast.mpr hCoarseFactor
    linarith only [h]
  rw [hw]
  intro p fiber coarse sites hC H hHlo hHhi hSites hHome hSep
  exact hFill b a' τ K μ S hA₀ hiK hε.le hδ hbZ (hbCap mesh V hV hValid) (hbInput mesh V hV hValid hPeriod)
    coarse sites hC hHlo hHhi hSites hHome hSep

end
end BoseEinstein
