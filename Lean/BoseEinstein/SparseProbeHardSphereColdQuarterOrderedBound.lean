import BoseEinstein.SparseProbeHardSphereColdQuarterDiscard
import BoseEinstein.SparseProbeHardSphereColdQuarterBathBudget
import BoseEinstein.SparseProbeHardSphereColdQuarterDensity
import BoseEinstein.SparseProbeColdQuarterContactScales

/-! # Selected hard-sphere quarter density at a physical subperiod clock -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking OpenArmFreezeContext
open scoped Classical ENNReal Topology

open private canonicalStaticFieldLoopMeasure_scale from BoseEinstein.SparseFieldTiltedStationarity

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

/-- The remaining measured inputs on every represented coarse layout at
the selected scale. The stationary count uses the same clipped charts and
shifted fine cells as the old-root gate. -/
def HardSphereColdQuarterSelectedInput (ε δ A clearance : ℝ) (cap : ℕ)
    (full : Box) (a : SideLength) (T : Temperature) (μ : ℝ) {m n fiber : ℕ}
    (coarse : Finset (Child n)) (sites : coarse × Fin fiber ↪ Child m) : Prop :=
  let H := torusMeshWidth full.side n
  let S := Finset.univ.map sites
  let w := sparseProbeQuarterField full.side S ε
  let v := Interaction.hardSphere a
  let origin (i : coarse) := sparseProbeWarmCoarseOrigin full.side i.val
  let V := (coarse.card : ℝ) * H ^ 3
  SparseProbeQuarterWideDensityCaps full a T S ε μ (6 * H)
      (fun i : coarse ↦ localTorusPositionProject full.side (origin i)) A ∧
  ∃ (previous : ℕ) (hj : previous + 1 ≤ full.particles) (fine : ℕ), 0 < fine ∧
    4 * clearance < torusMeshWidth full.side fine / 2 ∧
    let j : Fin (full.particles + 1) := ⟨previous + 1, Nat.lt_succ_of_le hj⟩
    let B := full.withParticles j
    let U := sparseProbeColdQuarterAnchorCell full.side H origin
    let F (i : sparseProbeWarmFineAnchorCells full.side (n := fine) coarse) :=
      halfShiftedTorusMeshCell full.side i.val.1 i.val.2
    staticFieldMaxSectorRatio full v T w (-1) μ = staticFieldSectorRatio full v T w (-1) μ j ∧
    ENNReal.ofReal (δ * V) ≤ (∫⁻ x in ⋃ i : coarse, torusMeshCell full.side i.val,
      canonicalStaticFieldCutOneBodyDensity B v T w (-1) x) ∧
    2 * (∫⁻ p, ENNReal.ofReal (quarterAnchorCutLoss B U F cap p.2.1.1)
      ∂canonicalStaticFieldTiltedLaw B v T w (-1)) ≤ ENNReal.ofReal (δ / 6 * V)

/-- The two equivalent quarter-field expressions select the same sector. -/
private theorem activeSector_quarterField_indicator (full : Box) (v : Interaction) (T : Temperature)
    {m : ℕ} (S : Finset (Child m)) (ε μ : ℝ) (j : Fin (full.particles + 1)) :
    let r := torusMeshWidth full.side m
    let f := (coldProbeHalfRegion full.side S (torusMeshCenter full.side) (r / 4)).indicator (fun _ ↦ (1 : ℝ))
    let w := sparseProbeQuarterField full.side S ε
    staticFieldMaxSectorRatio full v T w (-1) μ = staticFieldSectorRatio full v T w (-1) μ j →
    staticFieldMaxSectorRatio full v T f (-(ε / r ^ 2)) μ =
      staticFieldSectorRatio full v T f (-(ε / r ^ 2)) μ j := by
  intro r f w hj
  have h (k : ℕ) :
      canonicalStaticFieldLoopMeasure (full.withParticles k) v T w (-1) =
        canonicalStaticFieldLoopMeasure (full.withParticles k) v T f (-(ε / r ^ 2)) := by
    change canonicalStaticFieldLoopMeasure (full.withParticles k) v T
      (sparseProbeQuarterField full.side S ε) (-1) = _
    rw [sparseProbeQuarterField_eq_mul_indicator]
    simpa only [neg_neg] using
      canonicalStaticFieldLoopMeasure_scale (full.withParticles k) v T f (-(ε / r ^ 2))
  simpa only [staticFieldMaxSectorRatio, staticFieldSectorRatio, h] using hj

set_option maxHeartbeats 7500000 in
/-- The selected hard-sphere quarter inputs yield positive active density.
The coarse chart controls the two geometric losses. The short arm is
chosen on the healing clock, and sparse growth still stops at four healing
lengths. -/
theorem exists_hardSphereColdQuarter_density_of_selectedInputs
    {A₀ W A Mμ δ clearance ζ armLimit : ℝ} (hA₀ : 4 ≤ A₀) (hW : A₀ ≤ W) (hA : 0 ≤ A)
    (hArmLimit : 0 < armLimit)
    (hMμ : 0 ≤ Mμ) (hδ : 0 < δ) (hClear : 0 < clearance) (hζ : ζ < 1) (cap : ℕ) :
    ∃ arm ∈ Ioc (0 : ℝ) armLimit, ∃ εMax > (0 : ℝ), ∃ density > (0 : ℝ), ∃ Kmin > (0 : ℝ), ∃ uMax > (0 : ℝ),
    ∀ {ε : ℝ}, 0 < ε → ε ≤ εMax →
    ∀ (full : Box) (a : SideLength) (T : Temperature) {m n fiber : ℕ},
      0 < interactionPartitionFunction full (.hardSphere a) T →
      (hm : 0 < m) → (hn : 0 < n) →
      ∀ (coarse : Finset (Child n)), coarse.Nonempty →
      ∀ (sites : coarse × Fin fiber ↪ Child m) {K μ : ℝ},
      let H := torusMeshWidth full.side n
      let r := torusMeshWidth full.side m
      let S := Finset.univ.map sites
      Kmin ≤ K → a.val ≤ uMax → a.val * K ^ 2 = 1 →
      0 ≤ μ → μ ≤ Mμ → μ * K ^ 2 ≤ Mμ →
      4 * arm ≤ a.val * T.val⁻¹ → 6 * H < full.side.val →
      A₀ * K ≤ H → H ≤ W * K → r ≤ K →
      (∀ i q, torusTrimmedMeshCell full.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell full.side i.val) →
      SparseTorusGrowth full.side (fun i : S ↦ torusMeshCenter full.side i.val) r K 54 ζ →
      HardSphereColdQuarterSelectedInput ε δ A clearance cap full a T μ coarse sites →
      sparseProbeQuarterActiveDensity full (.hardSphere a) T S ε μ density := by
  have hA₀' : 0 < A₀ := by linarith only [hA₀]
  have hW' : 0 < W := hA₀'.trans_le hW
  let stay := min clearance (1 / 4)
  let tolerance := δ / (8 * (5 * (1 : ℝ)) ^ 3 * ((cap : ℝ) + 1))
  have hStay : 0 < stay := lt_min hClear (by norm_num)
  have hTolerance : 0 < tolerance := by dsimp only [tolerance]; positivity
  obtain ⟨D, hD, hDiscard⟩ := exists_hardSphereColdQuarter_nativeDiscardBudget hMμ hA hδ
  obtain ⟨C, hC, K₀, hK₀, hContact⟩ := exists_hardSphereColdQuarter_retainedBathBudget hMμ
    (show (0 : ℝ) ≤ 1 by norm_num)
  obtain ⟨duration, hDuration, hScales⟩ :=
    exists_coldQuarterContactScales hC hA hStay hStay hTolerance hK₀
  obtain ⟨K₁, hK₁, hBath⟩ := hContact (duration / 2) (half_pos hDuration.1)
  obtain ⟨arm₀, hArm₀, hCutoff⟩ := hScales hK₁
  let arm := min armLimit (min arm₀ (min 1 (1 / (D ^ 2 + 1))))
  have hArm : 0 < arm := lt_min hArmLimit (lt_min hArm₀ (lt_min one_pos (by positivity)))
  have hArm₁ : arm ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hArmCap : arm ≤ arm₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hArmD : D ^ 2 * arm ≤ 1 := by
    have h' : arm ≤ 1 / (D ^ 2 + 1) :=
      (min_le_right armLimit _).trans ((min_le_right arm₀ _).trans (min_le_right (1 : ℝ) _))
    have h := (le_div_iff₀ (by positivity : 0 < D ^ 2 + 1)).1 h'
    nlinarith only [h, hArm.le]
  let Kmin := max 1 (3 * W / arm)
  let uMax := min (1 / 4) (min clearance (Real.sqrt (duration / 2)))
  have hKmin : 0 < Kmin := zero_lt_one.trans_le (le_max_left _ _)
  have huMax : 0 < uMax := lt_min (by norm_num)
    (lt_min hClear (Real.sqrt_pos.2 (half_pos hDuration.1)))
  let lower := arm / W ^ 2
  let upper := arm / A₀ ^ 2
  have hLower : 0 < lower := div_pos hArm (sq_pos_of_pos hW')
  have hUpper : 0 < upper := div_pos hArm (sq_pos_of_pos hA₀')
  obtain ⟨density, εMax, hDensity, hεMax, hGain⟩ :=
    exists_sparseProbeQuarterActiveDensity_hardSphere_of_coarseLosses (C := 54) (by norm_num)
      hζ hLower hUpper hδ
  refine ⟨arm, ⟨hArm, min_le_left _ _⟩, εMax, hεMax, density, hDensity, Kmin, hKmin, uMax, huMax, ?_⟩
  intro ε hε hGainMax full a T m n fiber hZ hm hn coarse hCoarse sites K μ H r S hK hu huK hμ hμmax hμK
    hPeriod hBox hHlo hHhi hrK hHome hGrowth hInputs
  let _ : Nonempty coarse := ⟨⟨hCoarse.choose, hCoarse.choose_spec⟩⟩
  obtain ⟨home, hHomeLabel, hCopies⟩ := exists_coldQuarterHome_of_sites sites
  obtain ⟨hWide, previous, hj, fine, hf, hFine, hActive, hSource, hStationary⟩ := hInputs
  let v := Interaction.hardSphere a
  let j : Fin (full.particles + 1) := ⟨previous + 1, Nat.lt_succ_of_le hj⟩
  let b := full.withParticles j
  let w := sparseProbeQuarterField full.side S ε
  let t := arm * K ^ 2
  let l := T.val⁻¹ / 2 - t
  let gap := a.val + stay + stay
  let reach := D * Real.sqrt t
  have hK₁ : 1 ≤ K := (le_max_left _ _).trans hK
  have hK₀ : 0 < K := zero_lt_one.trans_le hK₁
  have hH : 1 ≤ H := by
    have h := mul_le_mul_of_nonneg_right hA₀ hK₀.le
    linarith only [h, hHlo, hK₁]
  have hH₀ := zero_lt_one.trans_le hH
  have ht : 0 < t := mul_pos hArm (sq_pos_of_pos hK₀)
  have hTPeriod : 4 * t ≤ T.val⁻¹ := by
    apply (mul_le_mul_iff_right₀ a.property).mp
    calc
      a.val * (4 * t) = (4 * arm) * (a.val * K ^ 2) := by dsimp only [t]; ring
      _ = 4 * arm := by rw [huK, mul_one]
      _ ≤ _ := hPeriod
  have hl : 0 < l := by dsimp only [l]; linarith only [hTPeriod, ht]
  have hClock : l + t = T.val⁻¹ / 2 := sub_add_cancel _ _
  have hT₀ : t ≤ K ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hArm₁
  have hSpeed : 3 * H ≤ t := by
    have hScaled := (div_le_iff₀ hArm).mp ((le_max_right _ _).trans hK)
    have hk := mul_le_mul_of_nonneg_right hScaled hK₀.le
    dsimp only [t]
    nlinarith only [hk, hHhi]
  have ht₁ : 1 ≤ t := by linarith only [hSpeed, hH]
  have hβ : 1 ≤ T.val⁻¹ := by linarith only [hTPeriod, ht₁]
  have hSide : 8 * t ≤ full.side.val ^ 2 := by
    have hBound : 4 * K ≤ H := (mul_le_mul_of_nonneg_right hA₀ hK₀.le).trans hHlo
    have hSquare := pow_le_pow_left₀ (show 0 ≤ 6 * H by positivity) hBox.le 2
    have hKSquare := pow_le_pow_left₀ (show 0 ≤ 4 * K by positivity) hBound 2
    nlinarith only [hSquare, hKSquare, hT₀, sq_nonneg K]
  have hu₁ : a.val ≤ 1 / 4 := hu.trans (min_le_left _ _)
  have huClear : a.val ≤ clearance := hu.trans ((min_le_right _ _).trans (min_le_left _ _))
  have huDuration : a.val ^ 2 ≤ duration / 2 := by
    have h := hu.trans ((min_le_right _ _).trans (min_le_right _ _))
    simpa only [Real.sq_sqrt (half_pos hDuration.1).le] using
      pow_le_pow_left₀ a.property.le h 2
  have hMesh : 8 * a.val ^ 2 ≤ t := by
    have h := pow_le_pow_left₀ a.property.le hu₁ 2
    nlinarith only [h, ht₁]
  have hReach : reach ≤ H := by
    have hSq : (D * Real.sqrt arm) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hArm.le, one_pow]
      exact hArmD
    have hCoef := (pow_le_pow_iff_left₀ (by positivity : 0 ≤ D * Real.sqrt arm) zero_le_one (by decide)).1 hSq
    change D * Real.sqrt (arm * K ^ 2) ≤ H
    rw [Real.sqrt_mul hArm.le, Real.sqrt_sq hK₀.le, ← mul_assoc]
    have hFour : K ≤ A₀ * K := le_mul_of_one_le_left hK₀.le (by linarith only [hA₀])
    exact ((mul_le_mul_of_nonneg_right hCoef hK₀.le).trans_eq (one_mul _)).trans (hFour.trans hHlo)
  have hGap : gap < torusMeshWidth full.side fine / 2 := by
    have hSmall := min_le_left clearance (1 / 4)
    dsimp only [gap]
    linarith only [hFine, huClear, hSmall, hClear]
  have haTime : a.val * t = arm := by
    dsimp only [t]
    rw [mul_left_comm, huK, mul_one]
  have hμTime : μ * t ≤ Mμ := by
    calc
      _ = arm * (μ * K ^ 2) := by dsimp only [t]; ring
      _ ≤ Mμ := (mul_le_of_le_one_left (by positivity) hArm₁).trans hμK
  obtain ⟨cutoff, hCutoff₀, hDurationEq, hCover, hToleranceUse⟩ :=
    hCutoff a.property huDuration (hDuration.2.trans (by linarith only [ht₁])) hMesh
      (haTime.trans_le hArmCap)
  have hShort : t * (cutoff : ℝ) ≤ 1 / 4 := hDurationEq.trans_le hDuration.2
  have hStaySmall : stay + a.val ≤ 1 := by
    have hs := min_le_right clearance (1 / 4)
    linarith only [hs, hu₁]
  let pass := fun τ σ root (_ : Child m) ↦ coldQuarterNativeAnchorPass b coarse reach gap cap τ σ root
  let source : QuarterRetainedOldTest b (m := m) :=
    fun _ _ root i ↦ staticProbeRootProbeIndicator b root (torusMeshCell b.side (home i).val)
  let kept : QuarterRetainedOldTest b (m := m) := fun τ σ root i ↦ (pass τ σ root i).indicator (source τ σ root i)
  have hCut := hDiscard full a T hZ hn hf hj S coarse home fiber (by
    intro i
    rw [← Fintype.card_fin fiber]
    convert hCopies i using 1
    congr 1
    ext j
    simp only [Finset.mem_filter, S]) hε.le hμ hμTime hl ht hClock ht₁ hTPeriod hSide hReach hGap
      hActive hWide cap hStationary
  have hZA := wholePeriod_partition_pos_withParticles_le full v T hZ ((Nat.le_succ previous).trans hj)
  have hZB := wholePeriod_partition_pos_withParticles_le full v T hZ hj
  let origin (i : coarse) := sparseProbeWarmCoarseOrigin full.side i.val
  let lossRate := ENNReal.ofReal (C * (Real.sqrt (2 * t * (cutoff : ℝ)) / stay) ^ 3) +
    (ENNReal.ofReal (1 + 2 * A) * ENNReal.ofReal (4 * Real.pi * 3 ^ 3)) *
      (ENNReal.ofReal (Real.sqrt (t * (cutoff : ℝ)) / (stay / 2)) * K₀) +
    ENNReal.ofReal (2 * a.val * t) * (ENNReal.ofReal (1 + 2 * A) * K₁)
  have hKeptMeas (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (i : Child m) :
      Measurable (kept τ σ root i) :=
    (measurable_staticProbeRootProbeIndicator b root (measurableSet_torusMeshCell b.side _)).indicator
      (measurableSet_coldQuarterNativeAnchorPass b coarse reach gap cap τ σ root)
  have hPassSource (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (i : Child m)
      (p : SubperiodFrozenMarkSample b (Frozen root)) (h : kept τ σ root i p ≠ 0) :
      p ∈ pass τ σ root i ∧ p.1.2 ⟨root, by simp⟩ ∈ torusMeshCell b.side (home i).val := by
    have hMem : p ∈ pass τ σ root i := by
      by_contra hi
      exact h (indicator_of_notMem hi _)
    refine ⟨hMem, ?_⟩
    by_contra hi
    exact h ((indicator_of_mem hMem _).trans (indicator_of_notMem hi _))
  have hBath' := hBath full a T hm hj sites hε.le hμmax hA hβ (by
    linarith only [hSide, ht₁]) hZ hZA hZB hl ht hClock a.property (hu₁.trans (by norm_num))
    hMesh hH hSpeed hBox (by rw [mul_one]) hStay hStay hStaySmall origin hWide cap cutoff hCutoff₀ hShort
    hCover (by
      intro k z hz i d
      have hIn : z + sparseProbeMeshCoreShift full.side (sites (i, k)) ∈
          torusTrimmedMeshCell full.side (sites (i, k)) (3 / 8) := by
        rw [torusTrimmedMeshCell_eq_sparseProbeShiftedCore full.side hm _ (by norm_num)]
        change z + sparseProbeMeshCoreShift full.side (sites (i, k)) -
          sparseProbeMeshCoreShift full.side (sites (i, k)) ∈
            torusTrimmedMeshCell full.side (fun _ ↦ ⟨0, hm⟩) (3 / 8)
        rwa [add_sub_cancel_right]
      exact sparseProbeWarmCoarseOrigin_target full.side i.val le_rfl (hHome i k hIn) d)
    kept (fun τ σ root i ↦ hKeptMeas τ σ root (sites i)) (by
      intro τ σ root i p
      exact (indicator_le_self' (fun _ _ ↦ zero_le) _).trans (indicator_le (fun _ _ ↦ le_rfl) _)) (by
      intro τ σ root i k p sample hNonzero
      obtain ⟨hPass, hOld⟩ := hPassSource τ σ root (sites (i, k)) sample hNonzero
      have hOld' : sample.1.2 ⟨root, by simp⟩ ∈ torusMeshCell b.side i.val := by
        simpa only [hHomeLabel] using hOld
      exact ⟨hPass.2, (coldQuarterAnchor_chart_and_replant b τ σ root hn i.val (sites (i, k))
        hReach (hHome i k) hPass.1 hOld').1⟩)
  have hLoss := hardSphereColdQuarter_activeBathLoss_le_supply full a T hZ sites j ht hε.le hH₀.le
    hH₀ one_pos (by rw [one_mul]) hδ cap lossRate hActive hToleranceUse kept hBath'
  have hTLower : lower * H ^ 2 ≤ t := calc
    _ ≤ lower * (W * K) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH₀.le hHhi 2) hLower.le
    _ = _ := by dsimp only [lower, t]; field_simp [hW'.ne']
  have hTUpper : t ≤ upper * H ^ 2 := calc
    _ = upper * (A₀ * K) ^ 2 := by dsimp only [upper, t]; field_simp [hA₀'.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hHlo 2) hUpper.le
  rw [sparseProbeQuarterField_eq_mul_indicator] at hSource hCut hLoss
  exact hGain full a T hZ hm S hε.le hGainMax hl ht hClock hrK
    (show 4 * K < full.side.val by
      have h := mul_le_mul_of_nonneg_right hA₀ hK₀.le
      linarith only [h, hHlo, hBox, hH₀]) (hT₀.trans (by nlinarith only [sq_nonneg K]))
    hH₀ hTLower hTUpper (by linarith only [hSide, ht]) hGrowth j
      (activeSector_quarterField_indicator full v T S ε μ j hActive) home
      (fun i ↦ torusMeshCell b.side i.val) (fun _ ↦ measurableSet_torusMeshCell _ _)
      (fun _ _ hne ↦ pairwise_disjoint_torusMeshCell b.side hn (fun h ↦ hne (Subtype.ext h)))
      fiber (by
        intro i
        rw [← Fintype.card_fin fiber]
        exact hCopies i)
      pass (fun τ σ root _ _ ↦ measurableSet_coldQuarterNativeAnchorPass b coarse reach gap cap τ σ root)
      (by
        intro τ σ root i hi p hp hOld x hx d
        obtain ⟨⟨k, q⟩, _, rfl⟩ := Finset.mem_map.mp hi
        rw [hHomeLabel] at hOld
        exact (coldQuarterAnchor_chart_and_replant b τ σ root hn k.val (sites (k, q))
          hReach (hHome k q) hp.1 hOld).2 x hx d)
      (by simpa only [Fintype.card_coe, mul_assoc] using hSource) hCut hLoss

/-- The geometric and measured inputs at the selected coarse width of a
native balanced witness. -/
def HardSphereColdQuarterRoundedData (A₀ W ε δ A clearance : ℝ) (cap : ℕ)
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
      HardSphereColdQuarterSelectedInput ε δ A clearance cap full a T μ coarse sites

/-- Selected meshes at zero limiting reduced temperature retain the same
four-healing-length growth condition as the original rounded witnesses. -/
abbrev EventuallyColdSelectedRoundedWitnesses := EventuallyWarmRoundedWitnesses

set_option maxHeartbeats 4900000 in
/-- In the subperiod branch, the measured selected inputs give the
repulsive pressure barrier on the actual balanced rounded witnesses.
The branch condition is pointwise, so it can be combined with a
complementary physical clock using the same field strength. -/
theorem exists_ordered_hardSphereColdQuarter_pressure_of_selectedData
    (a : SideLength) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor) (hBase : 0 < base)
    {ζ δ A clearance armLimit : ℝ} (hζ : ζ < 1) (hδ : 0 < δ) (hA : 0 ≤ A) (hClear : 0 < clearance)
    (hArmLimit : 0 < armLimit) (cap : ℕ) :
    ∃ arm ∈ Ioc (0 : ℝ) armLimit, ∃ εMax > (0 : ℝ), ∃ density > (0 : ℝ),
    ∀ {ε : ℝ}, 0 < ε → ε ≤ εMax →
    EventuallyColdSelectedRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ
      (fun full v τ K μ _ S ↦
        4 * arm ≤ v.scatteringLength * τ.val⁻¹ →
          HardSphereColdQuarterRoundedData (4 * (coarseFactor : ℝ))
            (4 * ((coarseFactor * base : ℕ) : ℝ)) ε δ A clearance cap full v τ K μ S) →
    EventuallyColdSelectedRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ
      (fun full v τ _ μ m S ↦
        4 * arm ≤ v.scatteringLength * τ.val⁻¹ →
        let r := torusMeshWidth full.side m
        let inner := coldProbeHalfRegion full.side S (torusMeshCenter full.side) (r / 4)
        sparseProbeQuarterActiveDensity full v τ S ε μ density ∧
        (ε * density / 64) * (S.card : ℝ) * r ≤
          -canonicalStaticFieldPressure full v τ (inner.indicator (fun _ ↦ (1 : ℝ))) (-(ε / r ^ 2))) := by
  let A₀ := 4 * (coarseFactor : ℝ)
  let W := 4 * ((coarseFactor * base : ℕ) : ℝ)
  let M := 108 / rescaledKineticCoefficient
  have hM : 0 ≤ M := div_nonneg (by norm_num) rescaledKineticCoefficient_pos.le
  have hA₀ : 4 ≤ A₀ := by
    have h : (1 : ℝ) ≤ coarseFactor := Nat.one_le_cast.mpr hCoarseFactor
    dsimp only [A₀]
    linarith only [h]
  have hW : A₀ ≤ W := by
    have h : coarseFactor ≤ coarseFactor * base := Nat.le_mul_of_pos_right _ hBase
    dsimp only [A₀, W]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num)
  obtain ⟨arm, hArm, εMax, hεMax, density, hDensity, Kmin, hKmin, uMax, huMax, hDensityFinite⟩ :=
    exists_hardSphereColdQuarter_density_of_selectedInputs hA₀ hW hA hArmLimit hM hδ hClear hζ cap
  refine ⟨arm, hArm, εMax, hεMax, density, hDensity, ?_⟩
  intro ε hε hSmall hInput
  let v := Interaction.hardSphere a
  have hK := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  have hu : Tendsto (fun i ↦ (v.densityDilation (hρ i)).scatteringLength) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const v.scatteringLength
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ le_rfl zero_lt_one hCold
  have hFree := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀
    le_rfl zero_lt_one hCold
  unfold EventuallyColdSelectedRoundedWitnesses EventuallyWarmRoundedWitnesses at hInput ⊢
  filter_upwards [hInput] with nominal hnInput
  filter_upwards [hnInput, hPart, hFree, hK.eventually_ge_atTop Kmin,
    hK.eventually_ge_atTop ((base : ℝ) * nominal), hu.eventually_lt_const (lt_min huMax one_pos)]
    with i hiInput hiPart hiFree hiK hiFine hiU
  have hSide := ((tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_gt_atTop
    (6 * (W * densityDilationHealingLength v (hρ i)))
  filter_upwards [hiInput, hiPart, hiFree, hSide] with box hbInput hbPart hbFree hbSide
  intro b w τ K μ mesh m r n N V hV hValid hPeriod r' inner
  let S := subperiodWitnessSites V hValid
  let a' : SideLength := ⟨w.scatteringLength, w.scatteringLength_pos⟩
  have hw : w = .hardSphere a' := rfl
  have hm : 0 < m := mesh.siteCount_pos hBase
  have hn : 0 < n := pow_pos hBase _
  have hMesh : m = n * N := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hChart := mesh.selectedWarmCoarseWidth b.side hBase
  have hrK : r ≤ K := by
    change torusMeshWidth b.side mesh.siteCount ≤ K
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem.2.le.trans hiFine
  have hZ : 0 < interactionPartitionFunction b w τ := (hbPart 0 (Nat.zero_le _)).2.1
  have huK : w.scatteringLength * K ^ 2 = 1 := by
    change w.scatteringLength * (Real.sqrt w.scatteringLength)⁻¹ ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt w.scatteringLength_pos.le, mul_inv_cancel₀ w.scatteringLength_pos.ne']
  have hμ : 0 ≤ μ := mul_nonneg hM w.scatteringLength_pos.le
  have hμM : μ ≤ M := mul_le_of_le_one_right hM (hiU.le.trans (min_le_right _ _))
  have hμK : μ * K ^ 2 ≤ M := by
    change (M * w.scatteringLength) * K ^ 2 ≤ M
    rw [mul_assoc, huK, mul_one]
  have hData : HardSphereColdQuarterRoundedData A₀ W ε δ A clearance cap b (.hardSphere a') τ K μ S := by
    rw [← hw]
    exact hbInput mesh V hV hValid hPeriod
  obtain ⟨coarse, hCoarse, fiber, sites, hSites, hHome, hSep⟩ :=
    exists_warmSelectedRoundedLayout b.side hBase mesh V hV hValid
  have hWideData := hData coarse sites hCoarse hChart.1 hChart.2.le hSites hHome hSep
  have hGrowth := sparseTorusGrowth_subperiodWitnessSites b.side hm hMesh V hV hValid
  have hGrowth' : SparseTorusGrowth b.side (fun i : (Finset.univ.map sites) ↦ torusMeshCenter b.side i.val)
      r K 54 ζ := by
    rw [hSites]
    exact hGrowth
  have hHSZ : 0 < interactionPartitionFunction b (.hardSphere a') τ := hZ
  have hSmallRadius : a'.val ≤ uMax := hiU.le.trans (min_le_left _ _)
  have hChartRoom : 6 * torusMeshWidth b.side n < b.side.val := by
    have h := mul_le_mul_of_nonneg_left hChart.2.le (by norm_num : (0 : ℝ) ≤ 6)
    exact h.trans_lt hbSide
  have hActive := hDensityFinite hε hSmall b a' τ hHSZ hm hn coarse hCoarse sites
    hiK hSmallRadius huK hμ hμM hμK hPeriod hChartRoom hChart.1 hChart.2.le hrK hHome hGrowth' hWideData
  rw [hSites, ← hw] at hActive
  refine ⟨hActive, sparseProbeQuarter_pressureBarrier b w τ hZ hm S hε.le μ density ?_ hActive⟩
  intro j
  have hj : j.val ≤ b.particles := Nat.le_of_lt_succ j.isLt
  have h := hbFree (b.particles - j.val) (Nat.sub_le _ _)
  rwa [Nat.sub_sub_self hj, Nat.cast_sub hj] at h

end
end BoseEinstein
