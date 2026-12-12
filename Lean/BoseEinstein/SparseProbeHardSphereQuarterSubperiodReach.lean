import BoseEinstein.SparseProbeQuarterSubperiodFreeReach
import BoseEinstein.SparseProbeHardSphereQuarterBathCaps

/-! A uniform physical reach budget for hard spheres at the subperiod clock. -/

namespace BoseEinstein

open MeasureTheory Filter Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

set_option maxHeartbeats 3200000 in
/-- A dyadic buffer comparable to the physical suffix keeps its normalized
reach rejection bounded by a Gaussian cutoff times the source volume. -/
theorem exists_sparseProbeHardSphereQuarterSubperiod_reachBudget {M : ℝ} (_hM : 0 ≤ M) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (full : Box) (a : SideLength) (T : Temperature)
      {m j₀ : ℕ} (hj₀ : j₀ + 1 ≤ full.particles) (S : Finset (Child m)) {ε μ l t cutoff distance A : ℝ},
      0 < interactionPartitionFunction full (.hardSphere a) T →
      0 < interactionPartitionFunction (full.withParticles j₀) (.hardSphere a) T →
      0 < interactionPartitionFunction (full.withParticles (j₀ + 1)) (.hardSphere a) T →
      0 ≤ ε → 0 ≤ μ → μ * t ≤ M → 0 ≤ A → 0 < l → ∀ ht : 0 < t,
      l + t = T.val⁻¹ / 2 → 1 ≤ t → 4 * t ≤ T.val⁻¹ → 8 * t ≤ full.side.val ^ 2 → 0 ≤ cutoff →
      let w := sparseProbeQuarterField full.side S ε
      let j : Fin (full.particles + 1) := ⟨j₀ + 1, Nat.lt_succ_of_le hj₀⟩
      let v := Interaction.hardSphere a
      staticFieldMaxSectorRatio full v T w (-1) μ = staticFieldSectorRatio full v T w (-1) μ j →
      let B := full.withParticles j
      ∀ {I : Type*} [Fintype I] (home : Child m → I) (center reference : I → Torus full.side)
        (Q : Set (Torus full.side)), MeasurableSet Q →
      SparseProbeQuarterWideDensityCaps full a T S ε μ distance reference A →
      (∀ i, torusDistance full.side (reference i) (center i) ≤ distance) →
      let D (i : I) := sparseProbeShiftedCore full.side Q (center i)
      Pairwise (fun i j ↦ Disjoint (D i) (D j)) → ∀ copies : ℕ,
      (∀ j, (S.filter (fun i ↦ home i = j)).card = copies) →
      let tail := ENNReal.ofReal ((Real.sqrt 2) ^ 3 * Real.exp (-cutoff ^ 2 / 8))
      quarterRetainedRootMean B v T l ht S w
        (fun τ σ root i ↦ (quarterSubperiodAnchorReach B τ σ root (cutoff * Real.sqrt t))ᶜ.indicator
          (staticProbeRootProbeIndicator B root (D (home i)))) (fun _ _ _ _ _ ↦ 1) ≤
        (copies : ℝ≥0∞) * (2 * (K * (tail * (2 * ((Fintype.card I : ℝ≥0∞) *
          ENNReal.ofReal (1 + 2 * A)) * (volume : Measure (Torus full.side)) Q)))) := by
  obtain ⟨C, hC, hHeat⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let K := ENNReal.ofReal (Real.exp (8 * M)) * (2 * (1 + ENNReal.ofReal C))
  have hK : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩))
  refine ⟨K, hK, ?_⟩
  intro full a T m j₀ hj₀ S ε μ l t cutoff distance A hZ hZA hZB hε hμ hμt hA hl ht hClock ht₁ hPeriod hSide hCutoff
    w j v hj B I _ home center reference Q hQ hWide hNear D hDisj copies hCopies tail
  let α := subperiodCutTime l t hl ht
  have hα : (α : ℝ) < 1 := (div_lt_one (add_pos hl ht)).mpr (lt_add_of_pos_right l ht)
  have hBin : sparseProbeBathBinDuration T α 1 = t := by
    change T.val⁻¹ / 2 * (1 - l / (l + t)) * 1 = t
    rw [← hClock]
    field_simp [(add_pos hl ht).ne']
    ring
  obtain ⟨p, δ, hδLo, hδHi, hδTime, hWindow⟩ := exists_sparseProbeBathBufferClock T
    (show 0 < 4 * t by positivity) hPeriod ht.le (by linarith : t ≤ (4 * t) / 4)
  have hδ : 0 < δ := (by positivity : 0 < 4 * t / 8).trans_le hδLo
  have hReturn (x : Torus full.side) : freeTorusHeatKernel full.side (δ + δ) x x ≤ ENNReal.ofReal C := by
    refine (hHeat full.side (add_pos hδ hδ) (by linarith only [hδHi, hSide]) x x).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hDen : 1 ≤ Real.sqrt (δ + δ) ^ 3 := by
      have h : 1 ≤ Real.sqrt (δ + δ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith only [hδLo, ht₁])
      simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h 3
    have hExp : Real.exp (-(torusDistance full.side x x) ^ 2 / (8 * (δ + δ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    exact (mul_le_of_le_one_right (by positivity) hExp).trans (div_le_self hC hDen)
  let amplitude := ε / (torusMeshWidth full.side m) ^ 2
  let f (x : Torus full.side) := amplitude - w x
  have hw : Measurable w := sparseProbeQuarterField_measurable full.side S ε
  have hf : Measurable f := measurable_const.sub hw
  have hfc : ∀ᵐ x ∂volume, ContinuousAt f x :=
    (sparseProbeQuarterField_ae_continuousAt full.side S ε).mono fun _ hx ↦ continuousAt_const.sub hx
  have hf₀ (x : Torus full.side) : 0 ≤ f x := sub_nonneg.mpr (sparseProbeQuarterField_le full.side S hε x)
  have hfC (x : Torus full.side) : f x ≤ amplitude := sub_le_self _ (sparseProbeQuarterField_nonneg full.side S hε x)
  have hwEq : (fun x ↦ amplitude - f x) = w := by
    funext x
    exact sub_sub_cancel _ _
  have hwAbs (x : Torus full.side) : |w x| ≤ amplitude :=
    (abs_of_nonneg (sparseProbeQuarterField_nonneg full.side S hε x)).trans_le
      (sparseProbeQuarterField_le full.side S hε x)
  let q (k : Fin (full.particles + 1)) := ENNReal.ofReal (staticFieldSectorWeight full v T w (-1) μ k)
  let prev : Fin (full.particles + 1) := ⟨j₀, by omega⟩
  let Φ := sparseProbeSmoothedBathDensity B v T w δ (q j) (q prev)
  have hq : q j = 1 := by
    unfold q
    rw [staticFieldSectorWeight_eq_one_of_active full v T hw hwAbs _ _ j hZ hj,
      ENNReal.ofReal_one]
  have hΦ : Measurable Φ := measurable_sparseProbeSmoothedBathDensity B v T hw δ _ _
  have hCap (z : Torus full.side) : (∑ i, Φ (z + center i)) ≤
      (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal (1 + 2 * A) := by
    simpa only [Φ, q, prev, j, Nat.add_sub_cancel] using
      sparseProbeQuarter_sum_smoothedBathDensity_le full a T S ε μ center A hA hδ
        (fun k ↦ hWide.1 k center hNear) j z
  let far := sparseProbeQuarterSubperiodFarStep B.side (⋃ i, D i) (cutoff * Real.sqrt t)
  have hMu (branch : Bool) : sparseProbeBathIntensity B v T w 1 branch α 1 far ≤
      K * (tail * (2 * ((Fintype.card I : ℝ≥0∞) * ENNReal.ofReal (1 + 2 * A)) *
        (volume : Measure (Torus full.side)) Q)) := by
    have hBound := sparseProbeHardSphereBathIntensity_le_smoothed full hj₀ a T p hZ hZA hZB hf hfc hf₀ hfC μ branch α 1 hα
      (by norm_num) hδ (by rwa [hBin]) (ENNReal.ofReal C) hReturn
    dsimp only at hBound
    rw [hwEq, hBin] at hBound
    change sparseProbeBathIntensity B v T w (q j) branch α 1 ≤
      (ENNReal.ofReal (Real.exp (μ * coldDyadicWindow T p)) * (2 * (1 + ENNReal.ofReal C))) •
        (sparseProbeFreeBathLaw B.side t Φ false + sparseProbeFreeBathLaw B.side t Φ true) at hBound
    rw [hq] at hBound
    have hFactor : ENNReal.ofReal (Real.exp (μ * coldDyadicWindow T p)) * (2 * (1 + ENNReal.ofReal C)) ≤ K := by
      apply mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) le_rfl
      calc
        _ ≤ μ * (2 * (4 * t)) := mul_le_mul_of_nonneg_left hWindow hμ
        _ = 8 * (μ * t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hμt (by norm_num)
    refine ((Measure.le_iff'.mp hBound) far).trans ?_
    rw [Measure.smul_apply]
    exact mul_le_mul' hFactor (sparseProbeQuarterSubperiod_freeBathFarStep_le_translateCap B.side ht hCutoff hQ
      center hDisj hΦ _ hCap)
  have hRaw := quarterRetainedRootMean_reachRejected_le_suffixIntensity B v T hZB
    (cutoff := cutoff) hl ht hClock S home D (fun i ↦ measurableSet_sparseProbeShiftedCore full.side hQ (center i))
    hDisj copies hCopies hw hwAbs
  refine hRaw.trans (mul_le_mul' le_rfl ?_)
  change (∑ d : Fin 2, sparseProbeBathIntensity B v T w 1 (d = 1) α 1 far) ≤ _
  rw [Fin.sum_univ_two]
  exact (add_le_add (hMu false) (hMu true)).trans_eq (two_mul _).symm

end
end BoseEinstein
