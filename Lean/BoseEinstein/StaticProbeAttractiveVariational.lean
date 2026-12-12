import BoseEinstein.StaticProbePhysicalPressure
import BoseEinstein.SparseFieldWeightedSector

/-! # Attractive static pressure and the physical trial variational bound -/

namespace BoseEinstein

open Filter MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener
open scoped Topology ENNReal

noncomputable section

private theorem staticFieldHalfOccupation_complement (b : Box) {f : Torus b.side → ℝ}
    (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (ω : ConfigurationPath b.particles b.side) :
    staticFieldHalfOccupation b (fun x ↦ C - f x) ω = C * b.particles - staticFieldHalfOccupation b f ω := by
  let S (u : Time) := ∑ i : Fin b.particles, f (ω u i)
  have hS : Measurable S := Finset.measurable_sum _ (fun i _ ↦
    hf.comp ((measurable_pi_apply i).comp ω.continuous.measurable))
  have hInt : Integrable S := (integrable_const ((b.particles : ℝ) * C)).mono' hS.aestronglyMeasurable
    (Eventually.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ hf₀ (ω u i))]
      exact (Finset.sum_le_sum fun i _ ↦ hfC (ω u i)).trans_eq (by simp))
  unfold staticFieldHalfOccupation
  simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (∫ u : Time, (b.particles : ℝ) * C - S u) = _
  rw [integral_sub (integrable_const _) hInt, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul, mul_comm (b.particles : ℝ) C]

/-- A constant potential in a fixed canonical sector shifts the pressure
by that constant times the particle number. -/
theorem canonicalStaticFieldPressure_complement (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {f : Torus b.side → ℝ}
    (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) :
    canonicalStaticFieldPressure b v T (fun x ↦ C - f x) (-1) =
      canonicalStaticFieldPressure b v T f 1 - C * b.particles := by
  let μ := canonicalLoopMeasure b v T
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let A := canonicalStaticFieldOccupation b T f
  have hAbs (x : Torus b.side) : |f x| ≤ C := by rw [abs_of_nonneg (hf₀ x)]; exact hfC x
  have hPos := staticFieldPartitionRatio_pos μ (measurable_canonicalStaticFieldOccupation b T hf)
    (abs_canonicalStaticFieldOccupation_le b T hAbs) (1 / T.val)
  have hPath (p : CanonicalLoopSample b) :
      canonicalStaticFieldOccupation b T (fun x ↦ C - f x) p = C * b.particles - A p := by
    simp only [canonicalStaticFieldOccupation, A, staticFieldHalfOccupation_complement b hf hf₀ hfC]
    ring
  have hZ' : staticFieldPartitionRatio μ (canonicalStaticFieldOccupation b T (fun x ↦ C - f x)) (-1 / T.val) =
      Real.exp (-(C * b.particles) / T.val) * staticFieldPartitionRatio μ A (1 / T.val) := by
    unfold staticFieldPartitionRatio
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun p ↦ ?_
    change Real.exp (-1 / T.val * canonicalStaticFieldOccupation b T (fun x ↦ C - f x) p) =
      Real.exp (-(C * b.particles) / T.val) * Real.exp (1 / T.val * A p)
    rw [hPath, ← Real.exp_add]
    congr 1
    ring
  unfold canonicalStaticFieldPressure
  change T.val * Real.log (staticFieldPartitionRatio μ (canonicalStaticFieldOccupation b T (fun x ↦ C - f x))
    (-1 / T.val)) = T.val * Real.log (staticFieldPartitionRatio μ A (1 / T.val)) - C * b.particles
  rw [hZ', Real.log_mul (Real.exp_pos _).ne' hPos.ne', Real.log_exp, mul_add]
  field_simp [T.property.ne']
  ring

/-- The physical one-body moment in a sector trial. -/
def SectorSpectralTrial.staticCutMoment {b : Box} {v : Interaction} (s : SectorSpectralTrial b v)
    (f : Torus b.side → ℝ) : ℝ :=
  ∑' i, s.weight i * ∫ X, cutFieldSum b f X * ‖(formEmbedding b v (s.state i)).val X‖ ^ 2

theorem SectorSpectralTrial.staticCutMoment_const_mul {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (f : Torus b.side → ℝ) (t : ℝ) :
    s.staticCutMoment (fun x ↦ t * f x) = t * s.staticCutMoment f := by
  have hCut (X : Configuration b) : cutFieldSum b (fun x ↦ t * f x) X = t * cutFieldSum b f X :=
    (Finset.mul_sum _ _ _).symm
  unfold SectorSpectralTrial.staticCutMoment
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  simp_rw [hCut, mul_assoc, integral_const_mul]
  ring

set_option maxHeartbeats 1600000 in
/-- The attractive pressure controls the cut moment of an arbitrary physical
hard-sphere trial by the Gibbs variational inequality. -/
theorem SectorSpectralTrial.staticCutMoment_le_attractivePressure {b : Box} {a : {a : ℝ // 0 < a}}
    (s : SectorSpectralTrial b (.hardSphere a)) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) :
    s.staticCutMoment f ≤ s.energy - T.val * s.entropy - canonicalFreeEnergy b (.hardSphere a) T +
      canonicalStaticFieldPressure b (.hardSphere a) T f 1 := by
  let v := Interaction.hardSphere a
  let w (x : Torus b.side) := C - f x
  let W (i : s.Index) := (formEmbedding b v (s.state i)).val
  let Q (i : s.Index) := quadraticEnergy b v (hilbertJetEquiv b (s.state i).val)
  let P (i : s.Index) := ∫ X, cutFieldSum b f X * ‖W i X‖ ^ 2
  let E (i : s.Index) := Q i + ∫ X, cutFieldSum b w X * ‖W i X‖ ^ 2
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
  have hEnergy (i : s.Index) : E i = Q i + (b.particles : ℝ) * C - P i := by
    have hCut (X : Configuration b) : cutFieldSum b w X = (b.particles : ℝ) * C - cutFieldSum b f X := by
      simp only [cutFieldSum, w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    change Q i + (∫ X, cutFieldSum b w X * ‖W i X‖ ^ 2) = _
    simp_rw [hCut, sub_mul]
    rw [integral_sub ((hSqInt i).const_mul _) (hFInt i), integral_const_mul,
      hSq, mul_one, add_sub_assoc]
  have hE : HasSum (fun i ↦ s.weight i * E i) (s.energy + (b.particles : ℝ) * C - s.staticCutMoment f) := by
    have h := (s.energy_summable.hasSum.add (s.weight_sum.mul_right ((b.particles : ℝ) * C))).sub hPS.hasSum
    rw [one_mul] at h
    exact h.congr_fun (fun i ↦ by rw [hEnergy]; dsimp only [Q, v]; ring)
  have hZ := (s.canonicalFreeEnergy_le T).1
  have hP := canonicalStaticFieldPressure_le_sectorTrial_of_diagonals b v T hZ hw hw₀ hwC s E _ hE
    (fun i ↦ hasDerivWithinAt_staticProbePathDiagonal_hardSphere_of_aeContinuousAt b a hw hcw hw₀ hwC (s.state i))
  change -canonicalStaticFieldPressure b v T (fun x ↦ C - f x) (-1) ≤ _ at hP
  rw [canonicalStaticFieldPressure_complement b v T hZ hf hf₀ hfC] at hP
  change s.staticCutMoment f ≤ s.energy - T.val * s.entropy - canonicalFreeEnergy b v T + _
  linarith only [hP]

/-- A bound on the maximum attractive pressure gives the thin-field
occupation estimate for the actual sector spectral trial. -/
theorem SectorSpectralTrial.staticCutMoment_le_of_sparsePressure
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    {j : ℕ} (hj : j ≤ b.particles) (s : SectorSpectralTrial (b.withParticles j) (.hardSphere a))
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (μ : ℝ) {ε r mass : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hPressure : T.val * Real.log (staticFieldMaxSectorRatio b (.hardSphere a) T
      (fun x ↦ (ε / r ^ 2) * f x) 1 μ) ≤ ε / r ^ 2 * mass) :
    s.staticCutMoment f ≤ mass + (r ^ 2 / ε) *
      (s.energy - T.val * s.entropy - canonicalFreeEnergy b (.hardSphere a) T + μ * ((b.particles : ℝ) - j)) := by
  let k := ε / r ^ 2
  let w (x : Torus b.side) := k * f x
  let v := Interaction.hardSphere a
  have hk : 0 < k := div_pos hε (sq_pos_of_pos hr)
  have hw : Measurable w := hf.const_mul _
  have hwc : ∀ᵐ x ∂volume, ContinuousAt w x := hfc.mono fun _ hx ↦ continuousAt_const.mul hx
  have hw₀ (x : Torus b.side) : 0 ≤ w x := mul_nonneg hk.le (hf₀ x)
  have hwC (x : Torus b.side) : w x ≤ k * C := mul_le_mul_of_nonneg_left (hfC x) hk.le
  have hAbs (x : Torus b.side) : |w x| ≤ k * C := by rw [abs_of_nonneg (hw₀ x)]; exact hwC x
  have hZj := (s.canonicalFreeEnergy_le T).1
  have hPos := staticFieldSectorRatio_pos b v T hw hAbs 1 μ j hZ hZj
  have hLe := staticFieldSectorRatio_le_max b v T w 1 μ ⟨j, Nat.lt_succ_of_le hj⟩
  have hLog := mul_le_mul_of_nonneg_left (Real.log_le_log hPos hLe) T.property.le
  rw [staticFieldSectorRatio_log b v T hw hAbs 1 μ j hZ hZj] at hLog
  have hBound := hLog.trans hPressure
  have hM := s.staticCutMoment_le_attractivePressure T hw hwc hw₀ hwC
  change s.staticCutMoment (fun x ↦ k * f x) ≤ _ at hM
  rw [s.staticCutMoment_const_mul] at hM
  have hCombined : k * s.staticCutMoment f ≤ k * mass +
      (s.energy - T.val * s.entropy - canonicalFreeEnergy b v T + μ * ((b.particles : ℝ) - j)) := by
    linarith only [hBound, hM]
  have hRecip : k * (r ^ 2 / ε) = 1 := by dsimp [k]; field_simp [hr.ne', hε.ne']
  apply (mul_le_mul_iff_right₀ hk).mp
  rw [mul_add, ← mul_assoc, hRecip, one_mul]
  exact hCombined

end
end BoseEinstein
