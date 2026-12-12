import BoseEinstein.SparseFieldRepulsivePressureBarrier

/-! The sharp free-energy budget of an active repulsive sector. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open GoodSiteRouting
open scoped Topology ENNReal

noncomputable section

/-- At an active sector the logarithm of its relative weight vanishes, so
the original reference occupation bounds its excess without an entropy term. -/
theorem staticFieldSectorExcess_le_of_active (b : Box) (v : Interaction) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    {s : ℝ} (hs : 0 ≤ s) (μ : ℝ) (j : Fin (b.particles + 1)) (hZ : 0 < interactionPartitionFunction b v T)
    (hSupport : canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤
      canonicalFreeEnergy (b.withParticles j) v T)
    (hActive : staticFieldMaxSectorRatio b v T f (-s) μ = staticFieldSectorRatio b v T f (-s) μ j) :
    0 ≤ staticFieldSectorExcess b v T f (-s) μ j ∧
      staticFieldSectorExcess b v T f (-s) μ j ≤ s * (b.density * ∫ x, f x) := by
  have hZj := interactionPartitionFunction_pos_of_staticFieldSectorRatio_pos b v T (f := f) (-s) μ j
    (hActive ▸ staticFieldMaxSectorRatio_pos b v T hf hC (-s) μ hZ)
  refine ⟨staticFieldSectorExcess_nonneg b v T hf hC (-s) μ j hZj hSupport, ?_⟩
  have hEq := staticFieldSectorExcess_eq_log b v T hf hC (-s) μ j hZ hZj
  rw [staticFieldSectorWeight_eq_one_of_active b v T hf hC (-s) μ j hZ hActive, mul_one] at hEq
  rw [hEq]
  have hTilt : 0 ≤ canonicalStaticFieldTiltedOccupation (b.withParticles j) v T f (-s) :=
    integral_nonneg (canonicalStaticFieldOccupation_nonneg (b.withParticles j) T hf₀)
  have hRef := neg_log_staticFieldMaxSectorRatio_le_reference b v T hf hC (-s) μ hZ
  rw [neg_neg, integral_canonicalStaticFieldOccupation b v T hZ hf hC] at hRef
  linarith only [hRef, mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hTilt]

/-- The inner quarter-cell probes spend precisely their volume times the
reference density in the upper energy budget of any active sector. -/
theorem staticFieldSectorExcess_active_quarterCells_le (b : Box) (v : Interaction) (T : Temperature)
    {m : ℕ} (hm : 0 < m) (S : Finset (Child m)) {ε : ℝ} (hε : 0 ≤ ε)
    (μ : ℝ) (j : Fin (b.particles + 1)) (hZ : 0 < interactionPartitionFunction b v T)
    (hSupport : canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤
      canonicalFreeEnergy (b.withParticles j) v T) :
    let radius := torusMeshWidth b.side m
    let U := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
    let f := U.indicator (fun _ ↦ (1 : ℝ))
    let s := ε / radius ^ 2
    staticFieldMaxSectorRatio b v T f (-s) μ = staticFieldSectorRatio b v T f (-s) μ j →
    0 ≤ staticFieldSectorExcess b v T f (-s) μ j ∧
      staticFieldSectorExcess b v T f (-s) μ j ≤ ε * b.density * (S.card : ℝ) * radius / 64 := by
  intro radius U f s hActive
  have hU : MeasurableSet U := measurableSet_coldProbeHalfRegion _ _ _ _
  have hMf : Measurable f := measurable_const.indicator hU
  have h₀ (x : Torus b.side) : 0 ≤ f x := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hB (x : Torus b.side) : |f x| ≤ 1 := by
    change |U.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1
    by_cases hx : x ∈ U <;> simp [hx]
  obtain ⟨hNonneg, hLe⟩ := staticFieldSectorExcess_le_of_active b v T hMf h₀ hB
    (div_nonneg hε (sq_nonneg radius)) μ j hZ hSupport hActive
  refine ⟨hNonneg, hLe.trans_eq ?_⟩
  have hMass : (∫ x, f x) = (S.card : ℝ) * (radius / 4) ^ 3 := by
    rw [show f = U.indicator (fun _ ↦ (1 : ℝ)) from rfl, integral_indicator hU, integral_const]
    simp only [smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ]
    exact volume_real_coldProbeQuarterCells b.side hm S
  rw [hMass]
  have hR : 0 < radius := div_pos b.side.property (Nat.cast_pos.mpr hm)
  field_simp [hR.ne']
  ring

/-- Sparse balanced probe geometry makes the active quarter-cell free-energy
excess negligible at the healing-scale surface energy. -/
theorem tendsto_activeQuarterField_excess_div_coarseEnergy
    {ι : Type*} {F : Filter ι} (B : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (m : ι → ℕ) (S : ∀ i, Finset (Child (m i))) (k h μ : ι → ℝ)
    (j : ∀ i, Fin ((B i).particles + 1)) {ε ν Cρ CG : ℝ}
    (hε : 0 ≤ ε) (hν : ν < 1) (hρ : 0 ≤ Cρ)
    (hSmall : Tendsto (fun i ↦ torusMeshWidth (B i).side (m i) / k i) F (𝓝 0))
    (hFields : ∀ᶠ i in F, 0 < m i ∧ 0 < k i ∧ 0 < h i ∧ (B i).density ≤ Cρ ∧
      ((S i).card : ℝ) ≤ h i * CG * (k i / torusMeshWidth (B i).side (m i)) ^ ν ∧
      0 < interactionPartitionFunction (B i) (v i) (T i) ∧
      canonicalFreeEnergy (B i) (v i) (T i) - μ i * (((B i).particles : ℝ) - (j i).val) ≤
        canonicalFreeEnergy ((B i).withParticles (j i)) (v i) (T i) ∧
      let radius := torusMeshWidth (B i).side (m i)
      let f := (coldProbeHalfRegion (B i).side (S i) (torusMeshCenter (B i).side) (radius / 4)).indicator
        (fun _ ↦ (1 : ℝ))
      let s := -(ε / radius ^ 2)
      staticFieldMaxSectorRatio (B i) (v i) (T i) f s (μ i) =
        staticFieldSectorRatio (B i) (v i) (T i) f s (μ i) (j i)) :
    Tendsto (fun i ↦
      let radius := torusMeshWidth (B i).side (m i)
      let f := (coldProbeHalfRegion (B i).side (S i) (torusMeshCenter (B i).side) (radius / 4)).indicator
        (fun _ ↦ (1 : ℝ))
      staticFieldSectorExcess (B i) (v i) (T i) f (-(ε / radius ^ 2)) (μ i) (j i) / (h i * k i)) F (𝓝 0) := by
  let r (i : ι) := torusMeshWidth (B i).side (m i)
  let A := ε * Cρ * CG / 64
  have hUpper : Tendsto (fun i ↦ A * (r i / k i) ^ (1 - ν)) F (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 (1 - ν)
      (Or.inr (sub_nonneg.mpr hν.le))).tendsto.comp hSmall).const_mul A
    simpa only [Real.zero_rpow (sub_ne_zero.mpr (ne_of_gt hν)), mul_zero, Function.comp_def] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · filter_upwards [hFields] with i hi
    obtain ⟨hm, hk, hh, _, _, hZ, hS, hAc⟩ := hi
    exact div_nonneg (staticFieldSectorExcess_active_quarterCells_le (B i) (v i) (T i) hm
      (S i) hε (μ i) (j i) hZ hS hAc).1 (mul_nonneg hh.le hk.le)
  · filter_upwards [hFields] with i hi
    obtain ⟨hm, hk, hh, hB, hG, hZ, hS, hAc⟩ := hi
    have hr : 0 < r i := div_pos (B i).side.property (Nat.cast_pos.mpr hm)
    have hCount : (0 : ℝ) ≤ ((S i).card : ℝ) := Nat.cast_nonneg _
    have hBound := (staticFieldSectorExcess_active_quarterCells_le (B i) (v i) (T i) hm
      (S i) hε (μ i) (j i) hZ hS hAc).2
    let e := staticFieldSectorExcess (B i) (v i) (T i)
      ((coldProbeHalfRegion (B i).side (S i) (torusMeshCenter (B i).side) (r i / 4)).indicator (fun _ ↦ (1 : ℝ)))
      (-(ε / r i ^ 2)) (μ i) (j i)
    change e / (h i * k i) ≤ A * (r i / k i) ^ (1 - ν)
    apply (div_le_iff₀ (mul_pos hh hk)).mpr
    calc
      e ≤ ε * Cρ * ((S i).card : ℝ) * r i / 64 := hBound.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hε) hCount) hr.le) (by norm_num))
      _ ≤ ε * Cρ * (h i * CG * (k i / r i) ^ ν) * r i / 64 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG (mul_nonneg hε hρ)) hr.le
      _ = _ := by
        have hPow : (r i / k i) ^ (1 - ν) = (r i / k i) * (k i / r i) ^ ν := by
          rw [Real.rpow_sub (div_pos hr hk), Real.rpow_one, Real.div_rpow hr.le hk.le, Real.div_rpow hk.le hr.le]
          field_simp [(Real.rpow_pos_of_pos hr ν).ne', (Real.rpow_pos_of_pos hk ν).ne']
        rw [hPow]
        dsimp only [A]
        field_simp [hk.ne']

end
end BoseEinstein
