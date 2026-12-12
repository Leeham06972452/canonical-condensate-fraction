import BoseEinstein.SparseProbeBoundedColdQuarterCoarseReadout
import BoseEinstein.SparseProbeBoundedColdQuarterContactAbsorb
import BoseEinstein.SparseProbeBoundedQuarterCoarseDensity

/-! Positive bounded cold quarter density from the original coarse filling. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped ENNReal Classical

open private canonicalStaticFieldLoopMeasure_scale from BoseEinstein.SparseFieldTiltedStationarity

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exact physical fine counts and wide cap, together with the bounded
active coarse filling floor, give positive cold quarter density. -/
theorem exists_sparseProbeBoundedColdQuarterActiveDensity_of_physicalFilling
    {C : ℝ≥0∞} (hC : C ≠ ∞) {ζ W A Mμ R₀ δ r₀ clearance fractionCap : ℝ}
    (hζ : ζ < 1) (hW : 4 ≤ W) (hA : 0 ≤ A) (hMμ : 0 ≤ Mμ) (hR₀ : 0 ≤ R₀)
    (hδ : 0 < δ) (hr₀ : 0 < r₀) (hClearance : 0 < clearance) (hFractionCap : 0 < fractionCap) :
    ∃ fraction duration ε₀ density : ℝ, 0 < fraction ∧ fraction ≤ 1 ∧ fraction ≤ fractionCap ∧ 0 < duration ∧ 0 < ε₀ ∧ 0 < density ∧
    ∀ {Q : Type*} [Fintype Q] (full : Box) (a : BoundedRepulsion) (T : Temperature)
      {n p m : ℕ} (_hn : 0 < n) (_hp : 0 < p) (hm : m + 1 ≤ full.particles) (coarse : Finset (Child p)) [Nonempty coarse]
      (sites : coarse × Q ↪ Child n) {ε μ K u : ℝ},
      0 ≤ ε → ε ≤ ε₀ → 0 ≤ μ → 1 ≤ K → 0 < u → u ≤ 1 / 2 → u ^ 2 ≤ duration / 2 →
      a.range ≤ u * R₀ → a.range ≤ clearance → a.range ≤ 1 / 2 →
      let t := fraction * K ^ 2
      1 ≤ t → duration ≤ t → 8 * u ^ 2 ≤ t → u * t ≤ fraction → μ * t ≤ Mμ → 4 * t ≤ T.val⁻¹ →
      let H := torusMeshWidth full.side p
      let S := Finset.univ.map sites
      4 * K ≤ H → H ≤ W * K → 3 * H ≤ t → 6 * H < full.side.val → torusMeshWidth full.side n ≤ K →
      (∀ i q, torusTrimmedMeshCell full.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell full.side i.val) →
      (Pairwise fun i j : coarse ↦ 30 * H ≤ torusDistance full.side (torusMeshCenter full.side i.val) (torusMeshCenter full.side j.val)) →
      SparseTorusGrowth full.side (fun i : S ↦ torusMeshCenter full.side i.val) (torusMeshWidth full.side n) K C ζ →
      BoundedQuarterWideDensityCaps full a T S ε μ (6 * H) (fun i : coarse ↦ torusMeshCenter full.side i.val) A →
      let w := sparseProbeQuarterField full.side S ε
      let j : Fin (full.particles + 1) := ⟨m + 1, Nat.lt_succ_of_le hm⟩
      let v := Interaction.bounded a
      let b := full.withParticles j
      let law := canonicalStaticFieldTiltedLaw b v T w (-1)
      staticFieldMaxSectorRatio full v T w (-1) μ = staticFieldSectorRatio full v T w (-1) μ j →
      SparseProbeWarmFineCountBudgets full.side coarse (law.map (fun x ↦ x.2.1.1)) r₀ clearance δ →
      δ * ((coarse.card : ℝ) * H ^ 3) ≤
        (∫ x, canonicalTerminalCount b (exchangeCoarseMeshRegion b.side coarse) (fun _ ↦ univ) x ∂law) →
      sparseProbeQuarterActiveDensity full v T S ε μ density := by
  obtain ⟨M, cutoff, hCutoff, hDiscard⟩ := exists_sparseProbeBoundedColdQuarter_discard_of_fineCounts hr₀ hA hMμ hδ
  let stay := min clearance (1 / 4)
  let η := δ / (8 * (5 * (1 : ℝ)) ^ 3 * (M + 1))
  have hStay : 0 < stay := lt_min hClearance (by norm_num)
  have hEta : 0 < η := by dsimp only [η]; positivity
  obtain ⟨duration, hd, arm, hArm, hBath⟩ := exists_sparseProbeBoundedColdQuarter_contactMean_small hMμ hR₀ hA hStay hStay hEta
  let f₀ := min arm (min 1 (16 / (cutoff ^ 2 + 1)))
  let fraction := min fractionCap f₀
  have hFraction : 0 < fraction := lt_min hFractionCap (lt_min hArm (lt_min zero_lt_one (by positivity)))
  have hFracCap : fraction ≤ fractionCap := min_le_left _ _
  have hFrac₀ : fraction ≤ f₀ := min_le_right _ _
  have hFraction₁ : fraction ≤ 1 := hFrac₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hFracReach : fraction ≤ 16 / (cutoff ^ 2 + 1) := hFrac₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hFracArm : fraction ≤ arm := hFrac₀.trans (min_le_left _ _)
  have hW₀ : 0 < W := (by norm_num : (0 : ℝ) < 4).trans_le hW
  obtain ⟨density, ε₀, hDensity, hε₀, hDensityGain⟩ := exists_sparseProbeQuarterActiveDensity_bounded_of_coarseLosses
    hC hζ (div_pos hFraction (sq_pos_of_pos hW₀)) (div_pos hFraction (by norm_num : (0 : ℝ) < 16)) hδ
  refine ⟨fraction, duration, ε₀, density, hFraction, hFraction₁, hFracCap, hd.1, hε₀, hDensity, ?_⟩
  intro Q _ full a T n p m hn hp hm coarse _ sites ε μ K u hε hε₀' hμ hK hu hu₁ huDuration hRange hRangeClear
    hRangeHalf t ht₁ htDuration htMesh huArm hμt hPeriod H S hHlo hHhi hHSpeed hBox hFineWidth hHomeCell hSep hGrowth
    hWide w j v b law hActive hFine hFilling
  let l := T.val⁻¹ / 2 - t
  let gap := a.range + stay + stay
  let origin (i : coarse) := sparseProbeWarmCoarseOrigin full.side i.val
  have ht : 0 < t := zero_lt_one.trans_le ht₁
  have hl : 0 < l := by dsimp only [l]; linarith only [ht, hPeriod]
  have hClock : l + t = T.val⁻¹ / 2 := sub_add_cancel _ _
  have hH : 1 ≤ H := by linarith only [hK, hHlo]
  have hRoom : 8 * t ≤ full.side.val ^ 2 := by
    have htK : t ≤ K ^ 2 := mul_le_of_le_one_left (sq_nonneg K) hFraction₁
    have hSide : 24 * K ≤ full.side.val := by linarith only [hHlo, hBox]
    have hSideSq := pow_le_pow_left₀ (show 0 ≤ 24 * K by positivity) hSide 2
    nlinarith only [hSideSq, htK, sq_nonneg K]
  have hSideK : 4 * K < full.side.val := by linarith only [hHlo, hBox, hH]
  have hSquare : cutoff ^ 2 * fraction ≤ 16 := by
    have h := (le_div_iff₀ (by positivity : 0 < cutoff ^ 2 + 1)).mp hFracReach
    nlinarith only [h, hFraction]
  have hReach₁ : cutoff * Real.sqrt fraction ≤ 4 := by
    have hSq : (cutoff * Real.sqrt fraction) ^ 2 ≤ 4 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hFraction.le]
      norm_num
      exact hSquare
    nlinarith only [hSq]
  have hReach : cutoff * Real.sqrt t ≤ H := by
    change cutoff * Real.sqrt (fraction * K ^ 2) ≤ H
    rw [Real.sqrt_mul hFraction.le, Real.sqrt_sq (zero_le_one.trans hK), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hReach₁ (zero_le_one.trans hK)).trans hHlo
  have hGap : gap ≤ 4 * clearance := by
    have h := min_le_left clearance (1 / 4)
    dsimp only [gap, stay]
    linarith only [hRangeClear, h, hClearance]
  have hClearRange : stay + a.range ≤ 1 := by
    have h := min_le_right clearance (1 / 4)
    dsimp only [stay]
    linarith only [hRangeHalf, h]
  have hMu : μ ≤ Mμ := (le_mul_of_one_le_right hμ ht₁).trans hμt
  have hβ : 1 ≤ T.val⁻¹ := by linarith only [ht₁, hPeriod]
  have hL₂ : 2 ≤ full.side.val ^ 2 := by linarith only [hRoom, ht₁]
  obtain ⟨home, hHome, hCopies⟩ := exists_coldQuarterHome_of_sites sites
  let pass (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (_ : Child n) :=
    sparseProbeBoundedColdQuarterPass b coarse t cutoff gap M τ σ root
  let D (i : coarse) := torusMeshCell full.side i.val
  let source : QuarterRetainedOldTest b (m := n) := fun _ _ root i ↦ staticProbeRootProbeIndicator b root (D (home i))
  let kept : QuarterRetainedOldTest b (m := n) := fun τ σ root i ↦ (pass τ σ root i).indicator (source τ σ root i)
  have hD (i : coarse) : MeasurableSet (D i) := measurableSet_torusMeshCell full.side i.val
  have hDisj : Pairwise (fun i k ↦ Disjoint (D i) (D k)) := fun i k hne ↦
    pairwise_disjoint_torusMeshCell full.side hp (fun heq ↦ hne (Subtype.ext heq))
  have hPass (τ σ root i) : MeasurableSet (pass τ σ root i) :=
    measurableSet_sparseProbeBoundedColdQuarterPass b coarse t cutoff gap M τ σ root
  have hOld (τ σ root h) : Measurable (kept τ σ root (sites h)) :=
    (measurable_staticProbeRootProbeIndicator b root (hD (home (sites h)))).indicator (hPass τ σ root (sites h))
  have hOne (τ σ root h sample) : kept τ σ root (sites h) sample ≤ 1 := by
    exact (indicator_le_self' (fun _ _ ↦ zero_le) _).trans (indicator_le (fun _ _ ↦ le_rfl) _)
  have hPos (τ σ root h sample) (hs : kept τ σ root (sites h) sample ≠ 0) :
      sample ∈ pass τ σ root (sites h) ∧ sample.1.2 ⟨root, by simp⟩ ∈ D h.1 := by
    have hIn : sample ∈ pass τ σ root (sites h) := by
      by_contra h
      exact hs (indicator_of_notMem h _)
    refine ⟨hIn, ?_⟩
    by_contra hMissing
    apply hs
    change (pass τ σ root (sites h)).indicator (source τ σ root (sites h)) sample = 0
    rw [indicator_of_mem hIn]
    change (D (home (sites h))).indicator (fun _ ↦ (1 : ℝ≥0∞)) (sample.1.2 ⟨root, by simp⟩) = 0
    rw [show home (sites h) = h.1 from hHome h.1 h.2]
    exact indicator_of_notMem hMissing _
  have hAnchor (τ σ root h sample) (hs : kept τ σ root (sites h) sample ≠ 0) :=
    (hPos τ σ root h sample hs).1.2
  have hChart (τ σ root h sample) (hs : kept τ σ root (sites h) sample ≠ 0) :=
    (coldQuarterAnchor_chart_and_replant b τ σ root hp h.1.val (sites h) hReach (hHomeCell h.1 h.2)
      (hPos τ σ root h sample hs).1.1 (hPos τ σ root h sample hs).2).1
  have hTarget (h : coarse × Q) (x : Torus full.side) (hx : x ∈ sparseProbeCell full.side (sites h) (1 / 4)) :
      ∀ k, dist (localTorusPositionProject full.side (origin h.1) k) (x k) ≤ 3 * H / 2 := by
    apply sparseProbeWarmCoarseOrigin_target full.side h.1.val le_rfl
    apply hHomeCell
    change x ∈ torusTrimmedMeshCell full.side (sites h) ((1 - (1 / 4 : ℝ)) / 2) at hx
    simpa only [show (1 - (1 / 4 : ℝ)) / 2 = 3 / 8 by norm_num] using hx
  have hWide' : BoundedQuarterWideDensityCaps full a T S ε μ (6 * H)
      (fun i : coarse ↦ localTorusPositionProject full.side (origin i)) A := hWide
  have hLoss := hBath full a T hn hm sites hε hMu hβ hL₂ hl ht hClock hu hu₁ huDuration htDuration htMesh
    (huArm.trans hFracArm) hH hHSpeed hBox hRange hClearRange origin hWide' hTarget M kept hOld hOne hAnchor hChart
  have hReject := hDiscard full a T hp hm coarse sites home (fun i ↦ by
    convert hCopies i using 1
    congr 1
    ext x
    simp only [Finset.mem_filter]) hε hμ hμt hl ht hClock ht₁ hPeriod hRoom
    hH hReach hGap hSep hWide hActive hFine M le_rfl
  let radius := torusMeshWidth full.side n
  let f := (coldProbeHalfRegion full.side S (torusMeshCenter full.side) (radius / 4)).indicator (fun _ ↦ (1 : ℝ))
  have hwEq : w = fun x ↦ (ε / radius ^ 2) * f x := sparseProbeQuarterField_eq_mul_indicator full.side S ε
  have hRatio (i : Fin (full.particles + 1)) :
      staticFieldSectorRatio full v T w (-1) μ i = staticFieldSectorRatio full v T f (-(ε / radius ^ 2)) μ i := by
    unfold staticFieldSectorRatio
    rw [show w = fun x ↦ -(-(ε / radius ^ 2)) * f x from by rw [neg_neg]; exact hwEq,
      canonicalStaticFieldLoopMeasure_scale]
  have hActive' : staticFieldMaxSectorRatio full v T f (-(ε / radius ^ 2)) μ =
      staticFieldSectorRatio full v T f (-(ε / radius ^ 2)) μ j := by
    have hMax : staticFieldMaxSectorRatio full v T w (-1) μ =
        staticFieldMaxSectorRatio full v T f (-(ε / radius ^ 2)) μ := by simp only [staticFieldMaxSectorRatio, hRatio]
    exact hMax.symm.trans (hActive.trans (hRatio j))
  have hBathBudget := quarterRetainedRootMean_boundedCold_activeBathLoss_le_budget full a T sites ht M hδ.le
    (zero_le_one.trans hH) (zero_le_one.trans hH) (by norm_num : (0 : ℝ) < 1)
    (by simp only [one_mul]; exact le_rfl) j hActive' kept hLoss
  have hNear (τ σ root i) (hi : i ∈ S) (sample : SubperiodFrozenMarkSample b (Frozen root))
      (hs : sample ∈ pass τ σ root i) (hs' : sample.1.2 ⟨root, by simp⟩ ∈ D (home i)) :
      ∀ x ∈ sparseProbeCell b.side i (1 / 4), ∀ d,
        torusDistance b.side (staticProbeRootAnchor b τ σ root sample.1.1.1.1 d) x ≤ 4 * H := by
    obtain ⟨h, _, rfl⟩ := Finset.mem_map.mp hi
    rw [hHome h.1 h.2] at hs'
    exact (coldQuarterAnchor_chart_and_replant b τ σ root hp h.1.val (sites h) hReach (hHomeCell h.1 h.2) hs.1 hs').2
  have haR : (fraction / W ^ 2) * H ^ 2 ≤ t := by
    have h := pow_le_pow_left₀ (zero_le_one.trans hH) hHhi 2
    rw [mul_pow] at h
    have hEq : (fraction / W ^ 2) * (W ^ 2 * K ^ 2) = t := by
      change _ = fraction * K ^ 2
      field_simp [hW₀.ne']
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq hEq
  have hAR : t ≤ fraction / 16 * H ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * K) hHlo 2
    change fraction * K ^ 2 ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ fraction / 16 by positivity)]
  have htK : t ≤ K ^ 2 := mul_le_of_le_one_left (sq_nonneg K) hFraction₁
  have hw : Measurable w := sparseProbeQuarterField_measurable full.side S ε
  have hwC (x : Torus full.side) : |w x| ≤ ε / radius ^ 2 :=
    (abs_of_nonneg (sparseProbeQuarterField_nonneg full.side S hε x)).trans_le (sparseProbeQuarterField_le full.side S hε x)
  have hFill : ENNReal.ofReal (δ * (Fintype.card coarse : ℝ) * H ^ 3) ≤
      ∫⁻ x in ⋃ i, D i, canonicalStaticFieldCutOneBodyDensity b v T w (-1) x := by
    rw [show (⋃ i, D i) = exchangeCoarseMeshRegion full.side coarse from iUnion_subtype _ _,
      ← ofReal_integral_canonicalTerminalCount_tilted_eq_cutMass b v T (boundedPartitionFunction_pos b a T) hw hwC
        (measurableSet_exchangeCoarseMeshRegion full.side coarse)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Fintype.card_coe, mul_assoc] using hFilling
  have hResult := hDensityGain full a T hn S hε hε₀' hl ht hClock hFineWidth hSideK
    (by nlinarith only [htK, sq_nonneg K]) (zero_lt_one.trans_le hH) haR hAR
    (by linarith only [hRoom, ht]) hGrowth j hActive' home D hD hDisj (Fintype.card Q) (fun i ↦ by
      convert hCopies i using 1) pass (fun τ σ root i _ ↦ hPass τ σ root i) hNear
  rw [← hwEq] at hResult
  exact hResult hFill hReject hBathBudget

end
end BoseEinstein
