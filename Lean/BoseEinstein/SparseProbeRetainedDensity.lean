import BoseEinstein.CanonicalTerminalLongCycleMass
import BoseEinstein.LongProbeShortThermalLimit
import BoseEinstein.SparseFieldTiltedStationarity

/-! The retained phase-zero count, healing-time scales, and balanced-probe density in Lemma 7. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped Topology ENNReal
open private canonicalTerminalCount_shortCycle_eq_sum from BoseEinstein.CanonicalTerminalShortCycleMean

noncomputable section

/-- In the many-period case each movable arm consists of this many periods. -/
def sparseProbeArmPeriods (u β τ : ℝ) : ℕ := ⌊τ / (u * β)⌋₊

/-- The many-period duration is the manuscript's `β floor(τ K² / β)` with `K² = 1/u`. -/
theorem sparseProbeArmPeriods_duration_bounds {u β τ : ℝ}
    (hu : 0 < u) (hβ : 0 < β) (hτ : 0 < τ) (hSmall : u * β ≤ τ / 2) :
    τ / (2 * u) ≤ β * sparseProbeArmPeriods u β τ ∧
      β * sparseProbeArmPeriods u β τ ≤ τ / u := by
  let q := τ / (u * β)
  let p := sparseProbeArmPeriods u β τ
  have hq : 0 < q := div_pos hτ (mul_pos hu hβ)
  have hqId : β * q = τ / u := by
    dsimp only [q]
    field_simp
  have hβ' : β ≤ τ / (2 * u) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hSmall]
  have hfloor : (p : ℝ) ≤ q := Nat.floor_le hq.le
  have hceil : q < (p : ℝ) + 1 := Nat.lt_floor_add_one q
  have hlo := mul_lt_mul_of_pos_left hceil hβ
  have hhi := mul_le_mul_of_nonneg_left hfloor hβ.le
  rw [hqId] at hlo hhi
  constructor
  · have hhalf : τ / u = 2 * (τ / (2 * u)) := by ring
    linarith only [hlo, hhalf, hβ']
  · exact hhi

/-- The number of excluded lengths tends to infinity when a period is short
compared to healing time. In particular every fixed thermal length is excluded. -/
theorem tendsto_sparseProbeShortCutoff_atTop {ι : Type*} {F : Filter ι}
    {u β : ι → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hPos : ∀ᶠ i in F, 0 < u i * β i) (hRate : Tendsto (fun i ↦ u i * β i) F (𝓝 0)) :
    Tendsto (fun i ↦ 2 * sparseProbeArmPeriods (u i) (β i) τ) F atTop := by
  apply tendsto_atTop.mpr
  intro n
  have hThreshold : 0 < τ / ((n : ℝ) + 1) := by positivity
  filter_upwards [hPos, hRate.eventually_lt_const hThreshold] with i hPosi hi
  have hFloor : n ≤ sparseProbeArmPeriods (u i) (β i) τ := by
    apply Nat.le_floor
    have h := (lt_div_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).mp hi
    apply (le_div_iff₀ hPosi).mpr
    nlinarith only [h, hPosi]
  omega

/-- When a period is at least `c₀` healing times, two arms of duration
`τ/u` fit strictly inside the half-period and no root is excluded. -/
theorem sparseProbeSinglePeriod_duration_lt {u β τ c₀ : ℝ}
    (hu : 0 < u) (hRate : c₀ ≤ u * β) (hτ : 4 * τ < c₀) :
    2 * (τ / u) < β / 2 := by
  have h : (4 * τ) / u < β := (div_lt_iff₀ hu).mpr (hτ.trans_le (mul_comm u β ▸ hRate))
  rw [mul_div_assoc] at h
  linarith only [h]

/-- The healing-time bounds give the two uniform coarse-width ratios used
in the Gaussian comparison, for every allowed rounding of `H`. -/
theorem sparseProbe_duration_coarseBounds {u H l τ A C₀ : ℝ}
    (hu : 0 < u) (hA : 0 < A) (hτ : 0 < τ)
    (hH : H ∈ Icc (A / Real.sqrt u) (C₀ * A / Real.sqrt u))
    (hl : l ∈ Icc (τ / (2 * u)) (τ / u)) :
    τ / (2 * (C₀ * A) ^ 2) * H ^ 2 ≤ l ∧ l ≤ τ / A ^ 2 * H ^ 2 := by
  have hs := Real.sqrt_pos.2 hu
  have hlo : 0 < H := (div_pos hA hs).trans_le hH.1
  have hhi : 0 < C₀ * A := (div_pos_iff_of_pos_right hs).mp (hlo.trans_le hH.2)
  have hC₀ : C₀ ≠ 0 := (mul_ne_zero_iff.mp hhi.ne').1
  have hL := pow_le_pow_left₀ (div_nonneg hA.le hs.le) hH.1 2
  have hU := pow_le_pow_left₀ hlo.le hH.2 2
  rw [div_pow, Real.sq_sqrt hu.le] at hL hU
  constructor
  · refine (mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ τ / (2 * (C₀ * A) ^ 2))).trans ?_
    convert hl.1 using 1
    field_simp [hC₀]
  · refine hl.2.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ τ / A ^ 2))
    apply le_of_eq
    field_simp

/-- The two sets of roots at phase zero partition the coarse-region count
under any finite law on the canonical samples, in particular the tilted law. -/
theorem sparseProbe_integral_retained_add_short (b : Box) {C : Set (Torus b.side)}
    (hC : MeasurableSet C) (Q : ℕ) (μ : Measure (CanonicalLoopSample b)) [IsFiniteMeasure μ] :
    (∫ p, ((canonicalTerminalLongLabels b C Q p).card : ℝ) ∂μ) +
        (∫ p, canonicalTerminalCount b C (fun j ↦ {σ | rootedCycleLength σ j ≤ Q}) p ∂μ) =
      ∫ p, canonicalTerminalCount b C (fun _ ↦ univ) p ∂μ := by
  rw [← integral_add (canonicalTerminalLongLabels_integrable b hC Q μ)
    (canonicalTerminalCount_integrable b C hC _ μ)]
  apply integral_congr_ae
  filter_upwards with p
  have h := canonicalTerminalLongLabels_count_partition b C (P := Q) (Q := Q) le_rfl p
  have hBand : terminalCycleBand b Q Q = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    exact (not_lt_of_ge (Finset.mem_filter.mp hn).2) <|
      (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).trans_le (min_le_right _ _)
  simpa only [Pi.add_apply, ← rootedCycleLength_eq_card_sameCycle, canonicalTerminalBandCount,
    hBand, Finset.sum_empty, add_zero] using h

/-- Choosing cutoff zero retains every phase-zero vertex in the one-period case. -/
theorem sparseProbe_retained_zero_eq_all (b : Box) (C : Set (Torus b.side))
    (p : CanonicalLoopSample b) :
    ((canonicalTerminalLongLabels b C 0 p).card : ℝ) =
      canonicalTerminalCount b C (fun _ ↦ univ) p := by
  rw [canonicalTerminalLongLabels_card_eq]
  congr 1
  funext j
  ext σ
  simp only [mem_ofPred_eq, mem_univ, iff_true]
  rw [rootedCycleLength_eq_card_sameCycle, Finset.card_pos]
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl _ _⟩⟩

/-- The total phase-zero count in any measurable region agrees with the
same region tested at the stationary common cut of the physical tilted law. -/
theorem integral_sparseProbe_totalRoots_eq_cut (b : Box) (v : Interaction) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    (hZ : 0 < interactionPartitionFunction b v T) (s : ℝ)
    {C : Set (Torus b.side)} (hC : MeasurableSet C) :
    (∫ p, canonicalTerminalCount b C (fun _ ↦ univ) p ∂canonicalStaticFieldTiltedLaw b v T f s) =
      ∫ p, ∑ j : Fin b.particles, C.indicator (1 : Torus b.side → ℝ) (p.2.1.1 j)
        ∂canonicalStaticFieldTiltedLaw b v T f s := by
  let μ := canonicalStaticFieldTiltedLaw b v T f s
  let g (x : Configuration b) := ∑ j : Fin b.particles, C.indicator (1 : Torus b.side → ℝ) (x j)
  have hg : Measurable g := Finset.measurable_sum _ (fun j _ ↦
    (measurable_const.indicator hC).comp (measurable_pi_apply j))
  have hHalf : Measurable (fun p : CanonicalLoopSample b ↦ canonicalLoopHalfPath b T false p 1) :=
    (continuous_eval_const (1 : Time)).measurable.comp (measurable_canonicalLoopHalfPath b T false)
  have hEnd : ∀ᵐ p ∂μ, canonicalLoopHalfPath b T false p 1 = p.2.1.2 := by
    have h := canonicalLoopHalfPath_endpoints_ae b v T false
    simp only [Bool.false_eq_true, ite_false] at h
    have hAC : μ ≪ canonicalLoopMeasure b v T := withDensity_absolutelyContinuous _ _
    exact hAC.ae_le (h.mono fun _ hp ↦ congrArg Prod.snd hp)
  change (∫ p, canonicalTerminalCount b C (fun _ ↦ univ) p ∂μ) = ∫ p, g p.2.1.1 ∂μ
  calc
    _ = ∫ p, g p.2.1.2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with p
      simp only [canonicalTerminalCount, preimage_univ, inter_univ, g]
      apply Finset.sum_congr rfl
      intro j _
      rfl
    _ = ∫ p, g (canonicalLoopHalfPath b T false p 1) ∂μ := integral_congr_ae (hEnd.mono fun _ hp ↦ (congrArg g hp).symm)
    _ = _ := by
      rw [← integral_map_of_stronglyMeasurable hHalf hg.stronglyMeasurable,
        map_canonicalStaticFieldTiltedLaw_phase_eq_cut b v T hf hM hZ s false 1,
        integral_map_of_stronglyMeasurable measurable_snd.fst.fst hg.stronglyMeasurable]

/-- Each restored length at most `P` is disjoint from the retained long roots
when `P ≤ Q`. Their integrated sum is bounded by the full physical count. -/
theorem integral_sparseProbe_retained_add_restored_le (b : Box) {D : Set (Torus b.side)}
    (hD : MeasurableSet D) {P Q : ℕ} (hPQ : P ≤ Q)
    (μ : Measure (CanonicalLoopSample b)) [IsFiniteMeasure μ] :
    (∫ p, ((canonicalTerminalLongLabels b D Q p).card : ℝ) ∂μ) +
        (∑ k ∈ Finset.range P, ∫ p, canonicalTerminalCount b D (fun j ↦ {σ | rootedCycleLength σ j = k + 1}) p ∂μ) ≤
      ∫ p, canonicalTerminalCount b D (fun _ ↦ univ) p ∂μ := by
  let f (k : ℕ) := canonicalTerminalCount b D (fun j ↦ {σ | rootedCycleLength σ j = k + 1})
  have hf (k : ℕ) : Integrable (f k) μ := canonicalTerminalCount_integrable b D hD _ μ
  have hComp (p : CanonicalLoopSample b) :
      ∑ k ∈ Finset.range P, f k p ≤ canonicalTerminalCount b D (fun j ↦ {σ | rootedCycleLength σ j ≤ Q}) p := by
    rw [canonicalTerminalCount_shortCycle_eq_sum]
    have hZero (k : ℕ) (hk : b.particles ≤ k) : f k p = 0 := by
      unfold f canonicalTerminalCount
      apply Finset.sum_eq_zero
      intro j _
      have hLen := rootedCycleLength_le p.1 j
      have hLen' : rootedCycleLength p.1 j ≠ k + 1 := by omega
      simp [Set.indicator, hLen']
    have hP : Finset.range (min b.particles P) ⊆ Finset.range P := Finset.range_mono (min_le_right _ _)
    have hSum : ∑ k ∈ Finset.range (min b.particles P), f k p = ∑ k ∈ Finset.range P, f k p := by
      refine Finset.sum_subset hP (fun k hk hNot ↦ hZero k ?_)
      rw [Finset.mem_range, lt_min_iff, not_and, not_lt] at hNot
      have hkP := Finset.mem_range.mp hk
      omega
    rw [← hSum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_min_left _ hPQ))
      (fun k _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) p)
  rw [← sparseProbe_integral_retained_add_short b hD Q μ]
  apply add_le_add_right
  rw [← integral_finsetSum _ (fun k _ ↦ hf k)]
  exact integral_mono (integrable_finsetSum _ (fun k _ ↦ hf k))
    (canonicalTerminalCount_integrable b D hD _ μ) hComp

/-- Subtracting the short-root estimate leaves at least `δ/3` roots per unit
coarse volume whenever the error per unit volume is at most `δ/6`. -/
theorem sparseProbe_retainedMass_ge {thermal δ error W total short retained : ℝ}
    (hW : 0 ≤ W) (hTotal : (thermal + δ / 2) * W ≤ total)
    (hShort : short ≤ (thermal + error) * W) (hSplit : retained + short = total)
    (hError : error ≤ δ / 6) : δ / 3 * W ≤ retained := by
  linarith only [hTotal, hShort, hSplit, mul_le_mul_of_nonneg_right hError hW]

/-- At inverse temperatures tending to infinity the thermal density vanishes,
even in the many-period regime. -/
theorem tendsto_sparseProbe_thermalDensity_zero {ι : Type*} {F : Filter ι}
    {β : ι → ℝ} (hβ : Tendsto β F atTop) :
    Tendsto (fun i ↦ zetaThreeHalves * β i ^ (-(3 / 2 : ℝ))) F (𝓝 0) := by
  simpa only [Function.comp_def, mul_zero] using
    ((tendsto_rpow_neg_atTop (show 0 < (3 / 2 : ℝ) by norm_num)).comp hβ).const_mul zetaThreeHalves

/-- The one-period hypothesis forces diverging inverse temperature in the dilute limit. -/
theorem tendsto_sparseProbe_inverseTemperature_atTop {ι : Type*} {F : Filter ι}
    {u β : ι → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hu : Tendsto u F (𝓝 0)) (hPos : ∀ᶠ i in F, 0 < u i)
    (hRate : ∀ᶠ i in F, c₀ ≤ u i * β i) : Tendsto β F atTop := by
  apply tendsto_atTop.mpr
  intro B
  have hThreshold : 0 < c₀ / (max 0 B + 1) := by positivity
  filter_upwards [hu.eventually_lt_const hThreshold, hPos, hRate] with i hui hPosi hRatei
  have h := (lt_div_iff₀ (show 0 < max 0 B + 1 by positivity)).mp hui
  have hscaled : B * u i ≤ c₀ := by
    have := mul_le_mul_of_nonneg_right (le_max_right 0 B) hPosi.le
    nlinarith only [this, h, hPosi]
  exact (le_of_mul_le_mul_left (by nlinarith only [hscaled, hRatei]) hPosi)

/-- In the many-period case the discarded short-root bound is the tilted torus
heat-return sum, with heat time `kβ/(4π)` in the native normalization. -/
def sparseProbeShortRootDensity (L : SideLength) (u β τ B : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 * sparseProbeArmPeriods u β τ),
    Real.exp ((B * (u * β)) * ((k : ℝ) + 1)) *
      (freeTorusHeatKernel L (((k + 1 : ℕ) : ℝ) * (β / (4 * Real.pi))) 0 0).toReal

/-- The physical coarse filling estimate and the short-cycle removal bound
give the retained count in the successive box and dilute limits. -/
theorem eventually_sparseProbe_retainedMass_ge_manyPeriod
    {ι σ : Type*} {dilute : Filter ι} {box : Filter σ}
    (b : ι → σ → Box) (u β : ι → ℝ) {τ B βmin δ : ℝ}
    (hτ : 0 < τ) (hB : 0 ≤ B) (hβmin : 0 < βmin) (hδ : 0 < δ)
    (hβpos : ∀ i, 0 < β i) (hβ : ∀ᶠ i in dilute, βmin ≤ β i)
    (hPos : ∀ᶠ i in dilute, 0 < u i * β i)
    (hRate : Tendsto (fun i ↦ u i * β i) dilute (𝓝 0))
    (hSide : ∀ i, Tendsto (fun s ↦ (b i s).side.val ^ 2 * (4 * Real.pi / β i)) box atTop)
    (C : (i : ι) → (s : σ) → Set (Torus (b i s).side))
    (hC : ∀ i s, MeasurableSet (C i s))
    (μ : (i : ι) → (s : σ) → Measure (CanonicalLoopSample (b i s)))
    (hFinite : ∀ i s, IsFiniteMeasure (μ i s))
    (hCoarse : ∀ᶠ i in dilute, ∀ᶠ s in box,
      (zetaThreeHalves * β i ^ (-(3 / 2 : ℝ)) + δ / 2) * volume.real (C i s) ≤
        ∫ p, canonicalTerminalCount (b i s) (C i s) (fun _ ↦ univ) p ∂μ i s)
    (hShort : ∀ᶠ i in dilute, ∀ᶠ s in box,
      (∫ p, canonicalTerminalCount (b i s) (C i s)
        (fun j ↦ {σ | rootedCycleLength σ j ≤ 2 * sparseProbeArmPeriods (u i) (β i) τ}) p ∂μ i s) ≤
        sparseProbeShortRootDensity (b i s).side (u i) (β i) τ B * volume.real (C i s)) :
    ∀ᶠ i in dilute, ∀ᶠ s in box, δ / 3 * volume.real (C i s) ≤
      ∫ p, ((canonicalTerminalLongLabels (b i s) (C i s)
        (2 * sparseProbeArmPeriods (u i) (β i) τ) p).card : ℝ) ∂μ i s := by
  have hThermal := eventually_longProbe_shortThermalError_physical_successive
    (fun i s ↦ (b i s).side) u β hτ hB hβmin hβpos hβ hPos hRate hSide (show 0 < δ / 6 by positivity)
  filter_upwards [hCoarse, hShort, hThermal] with i hCoarsei hShorti hThermali
  filter_upwards [hCoarsei, hShorti, hThermali] with s hCoarses hShorts hThermals
  let _ := hFinite i s
  have hSplit := sparseProbe_integral_retained_add_short (b i s) (hC i s)
    (2 * sparseProbeArmPeriods (u i) (β i) τ) (μ i s)
  have hErr : sparseProbeShortRootDensity (b i s).side (u i) (β i) τ B -
      zetaThreeHalves * β i ^ (-(3 / 2 : ℝ)) ≤ δ / 6 := (abs_lt.mp hThermals).2.le
  refine sparseProbe_retainedMass_ge measureReal_nonneg hCoarses (hShorts.trans ?_) hSplit hErr
  rw [add_sub_cancel]

/-- In the single-period case the entire physical coarse count is retained. -/
theorem sparseProbe_retainedMass_ge_onePeriod (b : Box) (C : Set (Torus b.side))
    (μ : Measure (CanonicalLoopSample b)) {thermal δ : ℝ} (hThermal : 0 ≤ thermal)
    (hCoarse : (thermal + δ / 2) * volume.real C ≤
      ∫ p, canonicalTerminalCount b C (fun _ ↦ univ) p ∂μ) :
    δ / 2 * volume.real C ≤ ∫ p, ((canonicalTerminalLongLabels b C 0 p).card : ℝ) ∂μ := by
  simp_rw [sparseProbe_retained_zero_eq_all]
  exact (mul_le_mul_of_nonneg_right (by linarith only [hThermal]) measureReal_nonneg).trans hCoarse

/-- The retained-root budget loses at most the discarded count and the mean
proposal loss, since `(1 - p)₊ ≥ 1 - p` on each surviving old root. -/
theorem sparseProbe_survivingMass_ge {δ W retained discarded error surviving : ℝ}
    (hRetained : δ / 3 * W ≤ retained)
    (hBudget : discarded + error ≤ δ / 6 * W)
    (hSurviving : retained - discarded - error ≤ surviving) :
    δ / 6 * W ≤ surviving := by
  linarith only [hRetained, hBudget, hSurviving]

/-- Index one probe per coarse cube by `k`. Integrate the rerooting comparison
for each such choice, then sum over all choices. This gives the uniform
positive coefficient `c δ/6` times the full balanced probe volume. -/
theorem sparseProbe_balancedProbeMass_ge {h m₁ : ℕ} {c δ H r probeSide mass : ℝ}
    (hc : 0 ≤ c) (hH : 0 < H) (surviving probeMass : Fin m₁ → ℝ)
    (hSurviving : ∀ k, δ / 6 * ((h : ℝ) * H ^ 3) ≤ surviving k)
    (hReplant : ∀ k, c * ((probeSide * r) ^ 3 / H ^ 3) * surviving k ≤ probeMass k)
    (hProbeSide : 0 ≤ probeSide * r) (hAdd : ∑ k, probeMass k ≤ mass) :
    (c * (δ / 6)) * ((h * m₁ : ℕ) * (probeSide * r) ^ 3) ≤ mass := by
  have hOne (k : Fin m₁) : (c * (δ / 6)) * ((h : ℝ) * (probeSide * r) ^ 3) ≤ probeMass k := by
    calc
      _ = (c * ((probeSide * r) ^ 3 / H ^ 3)) * (δ / 6 * ((h : ℝ) * H ^ 3)) := by
        field_simp
      _ ≤ (c * ((probeSide * r) ^ 3 / H ^ 3)) * surviving k :=
        mul_le_mul_of_nonneg_left (hSurviving k) (by positivity)
      _ ≤ _ := hReplant k
  refine le_trans ?_ ((Finset.sum_le_sum (fun k _ ↦ hOne k)).trans hAdd)
  simp only [Nat.cast_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- A positive eventual count per unit volume gives a positive lower limit
of the normalized count. The upper bound ensures the real `liminf` exists. -/
theorem sparseProbe_massDensity_liminf_pos {ι : Type*} {F : Filter ι} [F.NeBot]
    {a : ℝ} (ha : 0 < a) {vol mass : ι → ℝ}
    (hVol : ∀ᶠ i in F, 0 < vol i) (hMass : ∀ᶠ i in F, a * vol i ≤ mass i)
    (hUpper : ∃ M, ∀ᶠ i in F, mass i / vol i ≤ M) :
    0 < liminf (fun i ↦ mass i / vol i) F := by
  obtain ⟨_, hM⟩ := hUpper
  refine ha.trans_le (le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le F hM) ?_)
  filter_upwards [hVol, hMass] with i hVi hMi
  exact (le_div_iff₀ hVi).mpr hMi

/-- If inverse temperature diverges, a uniform retained-path margin alone
dominates the thermal density with half that margin to spare. -/
theorem eventually_sparseProbe_density_ge_of_inverseTemperature_atTop
    {ι σ : Type*} {dilute : Filter ι} {box : Filter σ}
    {β : ι → ℝ} (hβ : Tendsto β dilute atTop) {a₁ : ℝ} (ha₁ : 0 < a₁)
    {vol mass : ι → σ → ℝ} (hVol : ∀ᶠ i in dilute, ∀ᶠ s in box, 0 ≤ vol i s)
    (hMass : ∀ᶠ i in dilute, ∀ᶠ s in box, a₁ * vol i s ≤ mass i s) :
    ∀ᶠ i in dilute, ∀ᶠ s in box,
      (zetaThreeHalves * β i ^ (-(3 / 2 : ℝ)) + a₁ / 2) * vol i s ≤ mass i s := by
  filter_upwards [hVol, hMass,
    (tendsto_sparseProbe_thermalDensity_zero hβ).eventually_lt_const (half_pos ha₁)] with i hVi hMi hTi
  filter_upwards [hVi, hMi] with s hV hM
  exact (mul_le_mul_of_nonneg_right (by linarith only [hTi]) hV).trans hM

/-- For bounded inverse temperature, finitely many restored cycle lengths
recover the thermal part. `hAdd` uses their disjointness from the retained
cycles, which holds for every fixed length range once the cutoff diverges. -/
theorem eventually_sparseProbe_density_ge_of_inverseTemperature_tendsto
    {ι σ : Type*} {dilute : Filter ι} {box : Filter σ}
    {β : ι → ℝ} {βlimit a₁ : ℝ} (hβlimit : 0 < βlimit) (hβ : Tendsto β dilute (𝓝 βlimit))
    (ha₁ : 0 < a₁) {Q : ι → ℕ} (hQ : Tendsto Q dilute atTop)
    {vol retained mass : ι → σ → ℝ} {restored : ι → σ → ℕ → ℝ}
    (hVol : ∀ᶠ i in dilute, ∀ᶠ s in box, 0 ≤ vol i s)
    (hRetained : ∀ᶠ i in dilute, ∀ᶠ s in box, a₁ * vol i s ≤ retained i s)
    (hFixed : ∀ k ε, 0 < ε → ∀ᶠ i in dilute, ∀ᶠ s in box,
      (idealCycleCoefficient βlimit k - ε) * vol i s ≤ restored i s k)
    (hAdd : ∀ᶠ i in dilute, ∀ᶠ s in box, ∀ P ≤ Q i,
      retained i s + ∑ k ∈ Finset.range P, restored i s k ≤ mass i s) :
    ∀ᶠ i in dilute, ∀ᶠ s in box,
      (zetaThreeHalves * β i ^ (-(3 / 2 : ℝ)) + a₁ / 2) * vol i s ≤ mass i s := by
  let thermalLimit := zetaThreeHalves * βlimit ^ (-(3 / 2 : ℝ))
  obtain ⟨P, hP⟩ := ((tendsto_sum_idealCycleCoefficient hβlimit).eventually_const_lt
    (show thermalLimit - a₁ / 8 < thermalLimit by linarith only [ha₁])).exists
  let ε := a₁ / (4 * ((P : ℝ) + 1))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hεP : (P : ℝ) * ε ≤ a₁ / 4 := by
    dsimp only [ε]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [ha₁]
  have hFixed' : ∀ᶠ i in dilute, ∀ᶠ s in box, ∀ k ∈ Finset.range P,
      (idealCycleCoefficient βlimit k - ε) * vol i s ≤ restored i s k := by
    simp_rw [eventually_all_finset]
    intro k _
    exact hFixed k ε hε
  have hThermal : Tendsto (fun i ↦ zetaThreeHalves * β i ^ (-(3 / 2 : ℝ))) dilute (𝓝 thermalLimit) :=
    (hβ.rpow_const (Or.inl hβlimit.ne')).const_mul _
  have hDiff := hThermal.eventually_lt_const (show thermalLimit < thermalLimit + a₁ / 8 by linarith only [ha₁])
  filter_upwards [hVol, hRetained, hFixed', hAdd, (tendsto_atTop.mp hQ) P, hDiff]
    with i hVi hRi hFi hAi hQi hDi
  filter_upwards [hVi, hRi, hFi, hAi] with s hVs hRs hFs hAs
  have hSum := Finset.sum_le_sum hFs
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hSum
  have hBound : zetaThreeHalves * β i ^ (-(3 / 2 : ℝ)) + a₁ / 2 ≤
      a₁ + ((∑ k ∈ Finset.range P, idealCycleCoefficient βlimit k) - (P : ℝ) * ε) := by
    linarith only [hP, hεP, hDi]
  calc
    _ ≤ (a₁ + ((∑ k ∈ Finset.range P, idealCycleCoefficient βlimit k) - (P : ℝ) * ε)) * vol i s :=
      mul_le_mul_of_nonneg_right hBound hVs
    _ ≤ retained i s + ∑ k ∈ Finset.range P, restored i s k := by
      rw [add_mul]
      exact add_le_add hRs hSum
    _ ≤ _ := hAs P hQi

end
end BoseEinstein
