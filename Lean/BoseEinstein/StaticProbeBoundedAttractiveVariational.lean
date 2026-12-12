import BoseEinstein.StaticProbeAttractiveVariational
import BoseEinstein.StaticProbeBoundedPerturbationSlope

/-! Attractive pressure controls the cut occupation for bounded repulsion. -/
namespace BoseEinstein

open Filter MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener
open scoped Topology ENNReal

noncomputable section

set_option maxHeartbeats 1600000 in
/-- The attractive pressure controls the cut moment of an arbitrary physical
bounded-repulsion trial by the Gibbs variational inequality. -/
theorem SectorSpectralTrial.staticCutMoment_le_boundedAttractivePressure {b : Box} {v : BoundedRepulsion}
    (s : SectorSpectralTrial b (.bounded v)) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) :
    s.staticCutMoment f ≤ s.energy - T.val * s.entropy - canonicalFreeEnergy b (.bounded v) T +
      canonicalStaticFieldPressure b (.bounded v) T f 1 := by
  let V := Interaction.bounded v
  let w (x : Torus b.side) := C - f x
  let W (i : s.Index) := (formEmbedding b V (s.state i)).val
  let P (i : s.Index) := ∫ X, cutFieldSum b f X * ‖W i X‖ ^ 2
  have hw : Measurable w := measurable_const.sub hf
  have hcw : ∀ᵐ x ∂volume, ContinuousAt w x := hfc.mono fun _ hx ↦ continuousAt_const.sub hx
  have hw₀ (x : Torus b.side) : 0 ≤ w x := sub_nonneg.mpr (hfC x)
  have hwC (x : Torus b.side) : |w x| ≤ C := by
    rw [abs_of_nonneg (hw₀ x)]
    exact sub_le_self C (hf₀ x)
  have hS₀ (X : Configuration b) : 0 ≤ cutFieldSum b f X := Finset.sum_nonneg fun i _ ↦ hf₀ (X i)
  have hSC (X : Configuration b) : cutFieldSum b f X ≤ (b.particles : ℝ) * C :=
    (Finset.sum_le_sum fun i _ ↦ hfC (X i)).trans_eq (by simp)
  have hUnit (i : s.Index) : ‖W i‖ = 1 := s.orthonormal_state.norm_eq_one i
  have hSqInt (i : s.Index) : Integrable (fun X ↦ ‖W i X‖ ^ 2) :=
    (Lp.memLp (W i)).integrable_norm_pow (by norm_num)
  have hSq (i : s.Index) : (∫ X, ‖W i X‖ ^ 2) = 1 := by
    rw [← OAI.IndicatorStrong.norm_sq_integral (W i), hUnit, one_pow]
  have hFInt (i : s.Index) : Integrable (fun X ↦ cutFieldSum b f X * ‖W i X‖ ^ 2) :=
    integrable_weighted_norm_sq (cutFieldSum b f) (measurable_cutFieldSum b hf) hS₀ hSC (W i)
  have hPC (i : s.Index) : P i ≤ (b.particles : ℝ) * C := by
    have h := integral_mono (hFInt i) ((hSqInt i).const_mul ((b.particles : ℝ) * C))
      (fun X ↦ mul_le_mul_of_nonneg_right (hSC X) (sq_nonneg _))
    rwa [integral_const_mul, hSq, mul_one] at h
  have hP₀ (i : s.Index) : 0 ≤ P i := integral_nonneg fun X ↦ mul_nonneg (hS₀ X) (sq_nonneg _)
  have hPS : Summable (fun i ↦ s.weight i * P i) := Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (s.weight_nonneg i) (hP₀ i))
    (fun i ↦ mul_le_mul_of_nonneg_left (hPC i) (s.weight_nonneg i)) (s.weight_sum.summable.mul_right _)
  choose q hq hDeriv using (fun i ↦
    exists_hasDerivWithinAt_staticProbePathDiagonal_bounded_of_aeContinuousAt
      b v hw hcw hw₀ hwC (s.state i))
  let E (i : s.Index) := q i + ∫ X, cutFieldSum b w X * ‖W i X‖ ^ 2
  have hQS : Summable (fun i ↦ s.weight i * q i) := Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (s.weight_nonneg i) (hq i).1)
    (fun i ↦ mul_le_mul_of_nonneg_left (hq i).2 (s.weight_nonneg i)) s.energy_summable
  have hQLe : (∑' i, s.weight i * q i) ≤ s.energy :=
    hQS.tsum_le_tsum (fun i ↦ mul_le_mul_of_nonneg_left (hq i).2 (s.weight_nonneg i))
      s.energy_summable
  have hEnergy (i : s.Index) : E i = q i + (b.particles : ℝ) * C - P i := by
    have hCut (X : Configuration b) : cutFieldSum b w X = (b.particles : ℝ) * C - cutFieldSum b f X := by
      simp only [cutFieldSum, w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    change q i + (∫ X, cutFieldSum b w X * ‖W i X‖ ^ 2) = _
    simp_rw [hCut, sub_mul]
    rw [integral_sub ((hSqInt i).const_mul _) (hFInt i), integral_const_mul,
      hSq, mul_one, add_sub_assoc]
  have hE : HasSum (fun i ↦ s.weight i * E i)
      ((∑' i, s.weight i * q i) + (b.particles : ℝ) * C - s.staticCutMoment f) := by
    have h := (hQS.hasSum.add (s.weight_sum.mul_right ((b.particles : ℝ) * C))).sub hPS.hasSum
    rw [one_mul] at h
    exact h.congr_fun (fun i ↦ by rw [hEnergy]; ring)
  have hZ := (s.canonicalFreeEnergy_le T).1
  have hP := canonicalStaticFieldPressure_le_sectorTrial_of_diagonals b V T hZ hw hw₀ hwC s E _ hE hDeriv
  change -canonicalStaticFieldPressure b V T (fun x ↦ C - f x) (-1) ≤ _ at hP
  rw [canonicalStaticFieldPressure_complement b V T hZ hf hf₀ hfC] at hP
  change s.staticCutMoment f ≤ s.energy - T.val * s.entropy - canonicalFreeEnergy b V T + _
  linarith only [hP, hQLe]

/-- A bound on the maximum attractive pressure gives the thin-field
occupation estimate for the actual sector spectral trial. -/
theorem SectorSpectralTrial.staticCutMoment_le_of_boundedSparsePressure
    (b : Box) (v : BoundedRepulsion) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b (.bounded v) T)
    {j : ℕ} (hj : j ≤ b.particles) (s : SectorSpectralTrial (b.withParticles j) (.bounded v))
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (μ : ℝ) {ε r mass : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hPressure : T.val * Real.log (staticFieldMaxSectorRatio b (.bounded v) T
      (fun x ↦ (ε / r ^ 2) * f x) 1 μ) ≤ ε / r ^ 2 * mass) :
    s.staticCutMoment f ≤ mass + (r ^ 2 / ε) *
      (s.energy - T.val * s.entropy - canonicalFreeEnergy b (.bounded v) T + μ * ((b.particles : ℝ) - j)) := by
  let k := ε / r ^ 2
  let w (x : Torus b.side) := k * f x
  let V := Interaction.bounded v
  have hk : 0 < k := div_pos hε (sq_pos_of_pos hr)
  have hw : Measurable w := hf.const_mul _
  have hwc : ∀ᵐ x ∂volume, ContinuousAt w x := hfc.mono fun _ hx ↦ continuousAt_const.mul hx
  have hw₀ (x : Torus b.side) : 0 ≤ w x := mul_nonneg hk.le (hf₀ x)
  have hwC (x : Torus b.side) : w x ≤ k * C := mul_le_mul_of_nonneg_left (hfC x) hk.le
  have hAbs (x : Torus b.side) : |w x| ≤ k * C := by rw [abs_of_nonneg (hw₀ x)]; exact hwC x
  have hZj := (s.canonicalFreeEnergy_le T).1
  have hPos := staticFieldSectorRatio_pos b V T hw hAbs 1 μ j hZ hZj
  have hLe := staticFieldSectorRatio_le_max b V T w 1 μ ⟨j, Nat.lt_succ_of_le hj⟩
  have hLog := mul_le_mul_of_nonneg_left (Real.log_le_log hPos hLe) T.property.le
  rw [staticFieldSectorRatio_log b V T hw hAbs 1 μ j hZ hZj] at hLog
  have hBound := hLog.trans hPressure
  have hM := s.staticCutMoment_le_boundedAttractivePressure T hw hwc hw₀ hwC
  change s.staticCutMoment (fun x ↦ k * f x) ≤ _ at hM
  rw [s.staticCutMoment_const_mul] at hM
  have hCombined : k * s.staticCutMoment f ≤ k * mass +
      (s.energy - T.val * s.entropy - canonicalFreeEnergy b V T + μ * ((b.particles : ℝ) - j)) := by
    linarith only [hBound, hM]
  have hRecip : k * (r ^ 2 / ε) = 1 := by dsimp [k]; field_simp [hr.ne', hε.ne']
  apply (mul_le_mul_iff_right₀ hk).mp
  rw [mul_add, ← mul_assoc, hRecip, one_mul]
  exact hCombined

end
end BoseEinstein

