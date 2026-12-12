import BoseEinstein.WarmQuarterFineCountsFromNativeExchange

/-! The native positive-sector fine upper bounds at any fixed selected cold coarse width. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OAI.HardSphere
open scoped Classical

noncomputable section

set_option maxHeartbeats 2800000 in
/-- Two fixed auxiliary widths give the exact ordinary and half-shifted
fine counts of the positive maximizing sector on the selected charts. -/
theorem exists_coldQuarterActiveFineCounts_of_exchange
    (profile : ℝ → ℝ) (hProfileMeas : Measurable profile) (hProfileNonneg : ∀ r, 0 ≤ profile r)
    {M R₀ : ℝ} (hBound : ∀ r, ‖profile r‖ ≤ M) (hSupp : ∀ r, R₀ < r → profile r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, profile (positionDisplacementNorm x))
    {W δ β₀ D e : ℝ} (hδ : 0 < δ) (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (he : 0 ≤ e) :
    ∃ coarseWidth fineWidth r₀ clearance εu : ℝ,
      coarseWidth ∈ Ioc (0 : ℝ) 1 ∧ fineWidth ∈ Ioc (0 : ℝ) 1 ∧ 0 < r₀ ∧ 0 < clearance ∧ 0 < εu ∧
    ∀ (b : Box) (v : Interaction) (T : Temperature) {K μ gain : ℝ},
      let u := v.scatteringLength
      u ≤ εu → β₀ ≤ T.val⁻¹ / rescaledKineticCoefficient → 1 ≤ K → u * K ^ 3 = K →
      LocalTorusComparisonProfile (nativeCoarseAuxiliaryInteraction v) profile u R₀ →
      0 < interactionPartitionFunction b v T → 0 ≤ gain →
      (∀ j : Fin (b.particles + 1), canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤
        canonicalFreeEnergy (b.withParticles j) v T) →
      CanonicalCoarseExchangeAuxiliary D coarseWidth b v T K μ →
      CanonicalCoarseExchangeAuxiliary D fineWidth b v T K μ →
      ∀ {n p : ℕ} (S : Finset (Child n)) (coarse : Finset (Child p)), coarse.Nonempty →
      4 * K ≤ torusMeshWidth b.side p → torusMeshWidth b.side p ≤ W * K →
      (Pairwise fun i j : coarse ↦ 30 * torusMeshWidth b.side p ≤
        torusDistance b.side (torusMeshCenter b.side i.val) (torusMeshCenter b.side j.val)) →
      ∀ (j : Fin (b.particles + 1)), 0 < j.val →
      let w := sparseProbeQuarterField b.side S gain
      let η := canonicalStaticFieldTiltedLaw (b.withParticles j) v T w (-1)
      staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j →
      staticFieldSectorExcess b v T w (-1) μ j ≤ e * (coarse.card : ℝ) * K →
      SparseProbeWarmFineCountBudgets b.side coarse (η.map (fun x ↦ x.2.1.1)) r₀ clearance δ := by
  obtain ⟨coarseWidth, Dcoarse, uCoarse, hc, hc₁, hDcoarse, huCoarse, hCount⟩ :=
    exists_canonicalExchangeCoarseUpper_of_auxiliary profile hProfileMeas hProfileNonneg hBound hSupp hPos hβ₀ hD
  obtain ⟨fineWidth, r₀, clearance, uFine, hf, hf₁, hr₀, hClearance, huFine, hMicro⟩ :=
    exists_sparseProbeWarm_activeFineCountBudgets_of_nativeExchange profile hProfileMeas hProfileNonneg hBound hSupp hPos
      (W := W) hδ hβ₀ hD hDcoarse he
  let safe (w : ℝ) := min ((w / 2) ^ 2) (w / (4 * max 1 R₀))
  let εu := min (min uCoarse uFine) (min (safe coarseWidth) (safe fineWidth))
  have hDen : 0 < 4 * max 1 R₀ := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))
  have hSafe {w : ℝ} (hw : 0 < w) : 0 < safe w := lt_min (sq_pos_of_pos (half_pos hw)) (div_pos hw hDen)
  refine ⟨coarseWidth, fineWidth, r₀, clearance, εu, ⟨hc, hc₁.le⟩, ⟨hf, hf₁⟩, hr₀, hClearance,
    lt_min (lt_min huCoarse huFine) (lt_min (hSafe hc) (hSafe hf)), ?_⟩
  intro b v T K μ gain u huSmall hβ hK hScale hProfile hZ hGain hSupport hCoarseAux hFineAux n p S coarse hCoarseNonempty
    hHlo hHhi hSep j hj w η hActive hEnergy
  have hu : 0 < u := v.scatteringLength_pos
  have hCoarse : u ≤ safe coarseWidth := huSmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hFine : u ≤ safe fineWidth := huSmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hRange {width : ℝ} (hw : u ≤ safe width) : u * R₀ ≤ width / 4 := by
    have hSmall := (le_div_iff₀ hDen).mp (hw.trans (min_le_right _ _))
    have hMul := mul_le_mul_of_nonneg_left (le_max_right 1 R₀) hu.le
    linarith only [hSmall, hMul, show u * (4 * max 1 R₀) = 4 * (u * max 1 R₀) by ring]
  have hUpper : CanonicalExchangeCoarseUpper Dcoarse b v T K μ :=
    hCount b v T (huSmall.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (hCoarse.trans (min_le_left _ _)) (hRange hCoarse) hβ hK hScale hProfile hSupport hCoarseAux
  let A := coldExchangeAuxiliarySide K (zero_lt_one.trans_le hK)
  obtain ⟨m, hm, hWidth, hWidth', hFineAux⟩ := hFineAux.exists_standardGrid hK
  let _ : NeZero m := ⟨hm.ne'⟩
  refine hMicro b A v (nativeCoarseAuxiliaryInteraction v) T S coarse rfl hu
    (huSmall.trans ((min_le_left _ _).trans (min_le_right _ _))) (hFine.trans (min_le_left _ _))
    (hRange hFine) hβ hK hWidth hWidth' hScale hHlo hHhi hSep hGain hProfile hZ
    j hActive (hSupport j) hEnergy ?_ ?_
  · intro U hU cells
    have h := hUpper hm hWidth hWidth' j hj U cells
    change staticFieldSectorExcess b v T w (-1) μ j = U.canonicalExchangeExcess T μ at hU
    rwa [hU]
  · intro U hU hn s hs
    have hS : s.Nonempty := Finset.card_pos.mp (hCoarseNonempty.card_pos.trans_le hs)
    have h := hFineAux j hj U hn s hS
    change staticFieldSectorExcess b v T w (-1) μ j = U.canonicalExchangeExcess T μ at hU
    rwa [hU]

end
end BoseEinstein
