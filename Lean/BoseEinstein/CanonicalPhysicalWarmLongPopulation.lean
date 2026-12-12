import BoseEinstein.CanonicalPhysicalWarmPopulationUniform
import BoseEinstein.CanonicalTerminalShortCycleRounded
import BoseEinstein.CanonicalDilationTerminalReadout
import BoseEinstein.CanonicalPhysicalRemovalSupportingLine
import BoseEinstein.BelowCriticalEndpoint

/-! # Subtracting the actual short-cycle terminal population in density units -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

noncomputable section

/-- At the same cutoff, the long-cycle population differs from its target
by at most the total-count error and the actual physical short-cycle error. -/
theorem canonicalWarmLongPopulationDeviation_le_total_add_short (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {ρ : ℝ} (hρ : 0 < ρ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (site : Fin 3 → Fin m) (cell : Fin 3 → Fin n) {w : ℝ} (hw : 0 ≤ w) (hw₁ : w < 1 / 2)
    (P : ℕ) (thermal : ℝ) :
    let B := scaledBox hρ b
    let u := v.densityDilation hρ
    let τ := densityDilationTemperature hρ T
    let Q := torusTerminalCube B.side site w cell
    let V := (volume : Measure (Torus B.side)).real Q
    (∫ p, |((canonicalTerminalLongLabels B Q P p).card : ℝ) / V - (1 - thermal)| ∂canonicalLoopMeasure B u τ) ≤
      canonicalSubperiodTerminalCountDeviation B u τ Q 1 +
      canonicalTerminalShortDensityError b v T (torusTerminalCube b.side site w cell) P ρ thermal := by
  intro B u τ Q V
  let s := densityDilationScale hρ
  let A := canonicalKineticDilationAmplitude s
  have hNative : 0 < interactionPartitionFunction B u τ := by
    have hT : τ = ⟨A.val * T.val, mul_pos A.property T.property⟩ := Subtype.ext (densityDilationTemperature_val hρ T)
    dsimp only [B]
    rw [← canonicalDilationBox_density b hρ, hT]
    exact (interactionPartitionFunction_canonicalDilation b v T s).symm ▸ hZ
  let μ := canonicalLoopMeasure B u τ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure B u τ hNative
  let total (p : CanonicalLoopSample B) := canonicalTerminalCount B Q (fun _ ↦ univ) p
  let short (p : CanonicalLoopSample B) := canonicalTerminalCount B Q
    (fun j ↦ {σ | (Finset.univ.filter (σ.SameCycle j)).card ≤ P}) p
  let long (p : CanonicalLoopSample B) := ((canonicalTerminalLongLabels B Q P p).card : ℝ)
  have hMeasure : MeasurableSet Q := measurableSet_torusTerminalCube _ _ _ _
  have hTotal : Integrable (fun p ↦ |total p / V - 1|) μ :=
    (((canonicalTerminalCount_integrable B Q hMeasure _ μ).div_const V).sub (integrable_const _)).abs
  have hShort : Integrable (fun p ↦ |short p / V - thermal|) μ :=
    (((canonicalTerminalCount_integrable B Q hMeasure _ μ).div_const V).sub (integrable_const _)).abs
  have hLong : Integrable (fun p ↦ |long p / V - (1 - thermal)|) μ :=
    (((canonicalTerminalLongLabels_integrable B hMeasure P μ).div_const V).sub (integrable_const _)).abs
  have hBand : terminalCycleBand B P P = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have h := Finset.mem_filter.mp hj
    exact (not_lt_of_ge h.2) ((Finset.mem_range.mp h.1).trans_le (min_le_right _ _))
  have hPoint (p : CanonicalLoopSample B) :
      |long p / V - (1 - thermal)| ≤ |total p / V - 1| + |short p / V - thermal| := by
    have h := canonicalTerminalLongLabels_count_partition B Q (P := P) (Q := P) le_rfl p
    simp only [canonicalTerminalBandCount, hBand, Finset.sum_empty, add_zero] at h
    change long p + short p = total p at h
    rw [← h]
    rw [show long p / V - (1 - thermal) =
      ((long p + short p) / V - 1) - (short p / V - thermal) by ring]
    exact abs_sub _ _
  have hInt := integral_mono hLong (hTotal.add hShort) hPoint
  simp only [Pi.add_apply] at hInt
  rw [integral_add hTotal hShort] at hInt
  have hRead := integral_abs_canonicalTerminalCount_densityDilation_cube b v T hZ hρ hm hn site cell hw hw₁
    (fun j ↦ {σ | (Finset.univ.filter (σ.SameCycle j)).card ≤ P}) thermal
  change (∫ p, |short p / V - thermal| ∂μ) = _ at hRead
  rw [hRead] at hInt
  exact hInt

private theorem torusTerminalCubeWidth_scaledBox (b : Box) {ρ : ℝ} (hρ : 0 < ρ) (m n : ℕ) (w : ℝ) :
    torusTerminalCubeWidth (scaledBox hρ b).side m n w = torusTerminalCubeWidth b.side m n w / densityLength ρ := by
  rw [← canonicalDilationBox_density b hρ]
  change torusTerminalCubeWidth (canonicalDilationSide b.side (densityDilationScale hρ)) m n w = _
  rw [torusTerminalCubeWidth_canonicalDilation]
  exact inv_mul_eq_div _ _

set_option maxHeartbeats 1750000 in
/-- The actual warm long-cycle terminal population converges in absolute
mean to the ideal condensate fraction for a selected family of rounded cells. -/
theorem eventually_canonicalWarmLongPopulationDeviation_rounded_from_physical
    {σ : Type*} {large : Filter σ} (v : Interaction) (ρ : ℕ → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) (T : ℕ → Temperature) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    (m n : σ → ℕ → Box → ℕ) (hm : ∀ s i b, 0 < m s i b) (hn : ∀ s i b, 0 < n s i b)
    (site : ∀ s i b, Fin 3 → Fin (m s i b)) (cell : ∀ s i b, Fin 3 → Fin (n s i b))
    (R : σ → ℝ) (hR₀ : ∀ s, 0 < R s) (hR : Tendsto R large atTop)
    {t₀ base : ℝ} (ht₀ : 0 < t₀) (hbase : 0 < base) (hTrim : t₀ ^ (1 / 4 : ℝ) < 1 / 2) :
    let B (p : ℕ × Box) := scaledBox (hρ p.1) p.2
    let r (s : σ) (p : ℕ × Box) := torusMeshWidth (B p).side (m s p.1 p.2)
    let w := t₀ ^ (1 / 4 : ℝ)
    let a (s : σ) (p : ℕ × Box) := torusTerminalCubeWidth (B p).side (m s p.1 p.2) (n s p.1 p.2) w
    (∀ s, ∀ᶠ p in volumeThenDilute atTop ρ,
      R s ≤ r s p ∧ r s p ≤ base * R s ∧ t₀ ^ 2 * r s p / 4 ≤ a s p ∧ 2 * a s p ≤ t₀ ^ 2 * r s p) →
    ∀ ε > 0, ∀ᶠ s in large, ∀ᶠ p in volumeThenDilute atTop ρ,
      let Q := torusTerminalCube (B p).side (site s p.1 p.2) w (cell s p.1 p.2)
      let P := MarkedSegment.halfPieces ⌊t₀ * (r s p) ^ 2 / scaledInverseTemperature (ρ p.1) (T p.1)⌋₊
      (∫ ω, |((canonicalTerminalLongLabels (B p) Q P ω).card : ℝ) /
        (volume : Measure (Torus (B p).side)).real Q - (1 - θ ^ (3 / 2 : ℝ))|
        ∂canonicalLoopMeasure (B p) (v.densityDilation (hρ p.1)) (densityDilationTemperature (hρ p.1) (T p.1))) < ε := by
  intro B r w a hGeometry ε hε
  let βlim := (4 * Real.pi) / (idealTemperature 1 * θ)
  have hβlim : 0 < βlim := div_pos (mul_pos (by norm_num) Real.pi_pos) (mul_pos (idealTemperature_pos one_pos) hθ)
  have hBeta := (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).2
  have hThermal : zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)) = θ ^ (3 / 2 : ℝ) := by
    have hVar := (((Real.continuousAt_rpow_const βlim (-(3 / 2 : ℝ)) (Or.inl hβlim.ne')).tendsto.comp hBeta).const_mul
      zetaThreeHalves)
    change Tendsto (fun i ↦ zetaThreeHalves * scaledInverseTemperature (ρ i) (T i) ^ (-(3 / 2 : ℝ))) atTop
      (𝓝 (zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)))) at hVar
    exact tendsto_nhds_unique hVar (tendsto_idealDensities_of_reducedTemperature ρ T hρ hWarm).1
  have hBelow : zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)) ≤ 1 :=
    hThermal ▸ (Real.rpow_lt_one hθ.le hθ₁ (by norm_num : 0 < (3 / 2 : ℝ))).le
  let δ := t₀ ^ 2 / 4
  let lo (s : σ) := δ * R s
  let hi (s : σ) := t₀ ^ 2 * (base * R s) / 2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hLo : Tendsto lo large atTop := Tendsto.const_mul_atTop hδ hR
  have hWidths : ∀ s, ∀ᶠ p in volumeThenDilute atTop ρ, a s p ∈ Icc (lo s) (hi s) := by
    intro s
    filter_upwards [hGeometry s] with p hp
    obtain ⟨hRlo, hRhi, hlo, hhi⟩ := hp
    constructor
    · exact (show lo s ≤ t₀ ^ 2 * r s p / 4 by
        dsimp only [lo, δ]; linarith only [mul_le_mul_of_nonneg_left hRlo (sq_nonneg t₀)]).trans hlo
    · exact (show a s p ≤ t₀ ^ 2 * r s p / 2 by linarith only [hhi]).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRhi (sq_nonneg t₀)) (by norm_num))
  have hCube (s : σ) : ∀ᶠ p in volumeThenDilute atTop ρ,
      δ * R s ≤ torusTerminalCubeWidth p.2.side (m s p.1 p.2) (n s p.1 p.2) w / densityLength (ρ p.1) := by
    filter_upwards [hWidths s] with p hp
    rw [← torusTerminalCubeWidth_scaledBox p.2 (hρ p.1)]
    exact hp.1
  have hRounded (s : σ) : ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
      R s ≤ r s (i, b) ∧ r s (i, b) ≤ base * R s := by
    refine (eventually_volumeThenDilute ρ (p := fun p ↦ R s ≤ r s p ∧ r s p ≤ base * R s)).1 ?_
    exact (hGeometry s).mono fun _ hp ↦ ⟨hp.1, hp.2.1⟩
  have hw₀ : 0 ≤ w := Real.rpow_nonneg ht₀.le _
  let μ (i : ℕ) := canonicalRemovalSlope v (ρ i) (T i)
  have hRate := tendsto_inv_temperature_mul_canonicalRemovalSlope v ρ T hρ hρ₀ hθ hWarm
  have hRemoval := eventually_canonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  have hSupport (M : ℕ) : ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i), ∀ k ≤ min b.particles (2 * M),
      canonicalFreeEnergy b v (T i) - μ i * k ≤ canonicalFreeEnergy (b.withParticles (b.particles - k)) v (T i) := by
    filter_upwards [hRemoval] with i hi
    exact hi.mono fun b hb k hk ↦ hb k (hk.trans (min_le_left _ _))
  have hShort := eventually_canonicalTerminalShortDensityError_wholePeriod_thermal v ρ hρ hρ₀ T μ
    m n hm hn site cell (fun _ _ _ ↦ w) (fun _ _ _ ↦ hw₀) (fun _ _ _ ↦ hTrim)
    R (fun s i b ↦ r s (i, b)) hR₀ hR hβlim ht₀ hδ hbase hBelow hCube hRounded hBeta hRate hSupport (ε / 2) (half_pos hε)
  have hTotal := eventually_belowCriticalWarmTerminalPopulationDeviation_uniformWidth v ρ T hρ hρ₀ hθ hθ₁
    hWarm lo hi hLo (half_pos hε)
  have hSide := tendsto_scaledBox_side_volumeThenDilute atTop ρ hρ
  have hPhysZ := (tendsto_nhdsWithin_iff.2 ⟨hρ₀, Eventually.of_forall hρ⟩).eventually (eventually_canonical_partition_pos v)
  have hZ : ∀ᶠ p in volumeThenDilute atTop ρ, 0 < interactionPartitionFunction p.2 v (T p.1) :=
    (eventually_volumeThenDilute ρ).2 (hPhysZ.mono fun i hi ↦ hi.mono fun b hb ↦ hb (T i))
  filter_upwards [hTotal, hShort] with s hTotalS hShortS
  let cutoff (p : ℕ × Box) := MarkedSegment.halfPieces ⌊t₀ * (r s p) ^ 2 / scaledInverseTemperature (ρ p.1) (T p.1)⌋₊
  let shortError (p : ℕ × Box) := canonicalTerminalShortDensityError p.2 v (T p.1)
    (torusTerminalCube p.2.side (site s p.1 p.2) w (cell s p.1 p.2)) (cutoff p) (ρ p.1)
    (zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)))
  change ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i), shortError (i, b) < ε / 2 at hShortS
  have hShortPairs := (eventually_volumeThenDilute ρ (p := fun p ↦ shortError p < ε / 2)).2 hShortS
  filter_upwards [hTotalS, hShortPairs, hWidths s,
    hSide.eventually_ge_atTop (hi s), hZ] with p hTotalP hShortP hp hSideP hZP
  have hLong := canonicalWarmLongPopulationDeviation_le_total_add_short p.2 v (T p.1) hZP (hρ p.1)
    (hm s p.1 p.2) (hn s p.1 p.2) (site s p.1 p.2) (cell s p.1 p.2) hw₀ hTrim (cutoff p) (θ ^ (3 / 2 : ℝ))
  have hTranslate := canonicalSubperiodTerminalCountDeviation_terminalCube_eq_zero (B p) (v.densityDilation (hρ p.1))
    (densityDilationTemperature (hρ p.1) (T p.1)) (hm s p.1 p.2) (hn s p.1 p.2)
    (site s p.1 p.2) (cell s p.1 p.2) hw₀ hTrim (hp.2.trans hSideP) 1
  have hNative := hTranslate.le.trans (hTotalP (a s p) hp)
  dsimp only [shortError] at hShortP
  rw [hThermal] at hShortP
  have hSum := add_lt_add_of_le_of_lt hNative hShortP
  rw [show ε / 2 + ε / 2 = ε by ring] at hSum
  dsimp only at hLong
  exact hLong.trans_lt hSum

end
end BoseEinstein
