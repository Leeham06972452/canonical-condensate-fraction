import BoseEinstein.WarmTransportBathSegmentFubini
import BoseEinstein.ColdGraphBathDiagonal

/-! The sum over closing assignments of the retained bath is a Gram kernel.
Its diagonal tests the canonical cut law in the retained particle sector. -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

open private ofReal_interactionKernel from BoseEinstein.OpenCycleBathBound
open private measurable_wholePeriodBathEndpointKernel from BoseEinstein.CanonicalWholePeriodRemovedSegmentFubini
open private fixedTwoCutLoopMeasure_refl_first from BoseEinstein.CanonicalWholePeriodCenteredRemoval
open private bathRow_mul_le from BoseEinstein.ColdGraphBathDiagonal

/-- The retained bath kernel summed over its closing permutations. -/
def summedWholePeriodBathKernel (b : Box) (v : Interaction) (t : ℝ)
    (X Y : Configuration b) : ℝ≥0∞ :=
  ∑ σ : Equiv.Perm (Fin b.particles),
    wholePeriodBathEndpointKernel b v t X (relabelConfiguration b σ Y)

theorem measurable_summedWholePeriodBathKernel (b : Box) (v : Interaction) (t : ℝ) :
    Measurable (Function.uncurry (summedWholePeriodBathKernel b v t)) :=
  Finset.measurable_fun_sum _ fun σ _ ↦
    (measurable_wholePeriodBathEndpointKernel b v t).comp
      (measurable_fst.prodMk ((relabelConfiguration b σ).measurable.comp measurable_snd))

private def symmetricBathHalf (b : Box) (v : Interaction) (t : ℝ) (X Z : Configuration b) : ℝ≥0∞ :=
  ENNReal.ofReal (symmetrizedHeatKernel b v t (Z, X))

private theorem measurable_symmetricBathHalf_right (b : Box) (v : Interaction) (t : ℝ)
    (U : Configuration b) : Measurable (symmetricBathHalf b v t U) := by
  unfold symmetricBathHalf
  exact (measurable_symmetrizedHeatKernel b v t).ennreal_ofReal.comp
    (measurable_id.prodMk measurable_const)

private theorem symmetricBathHalf_relabel_midpoint (b : Box) (v : Interaction) (t : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) (X Z : Configuration b) :
    symmetricBathHalf b v t X (relabelConfiguration b σ Z) = symmetricBathHalf b v t X Z := by
  unfold symmetricBathHalf
  apply congrArg ENNReal.ofReal
  unfold symmetrizedHeatKernel
  congr 1
  calc
    _ = ∑ τ : Equiv.Perm (Fin b.particles),
        interactionKernel b v t (Z, relabelConfiguration b (τ * σ.symm) X) := by
      apply Finset.sum_congr rfl
      intro τ _
      have hRel : relabelConfiguration b σ (relabelConfiguration b (τ * σ.symm) X) =
          relabelConfiguration b τ X := by
        funext i
        simp only [relabelConfiguration_apply, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
      rw [← hRel, interactionKernel_relabel]
    _ = _ := Equiv.sum_comp (Equiv.mulRight σ.symm)
      (fun τ ↦ interactionKernel b v t (Z, relabelConfiguration b τ X))

private theorem factorial_mul_symmetricBathHalf (b : Box) (v : Interaction) (t : ℝ)
    (X Z : Configuration b) :
    (b.particles.factorial : ℝ≥0∞) * symmetricBathHalf b v t X Z =
      ∑ τ : Equiv.Perm (Fin b.particles),
        ENNReal.ofReal (interactionKernel b v t (Z, relabelConfiguration b τ X)) := by
  unfold symmetricBathHalf symmetrizedHeatKernel
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (b.particles.factorial : ℝ)⁻¹),
    ENNReal.ofReal_inv_of_pos (by positivity : 0 < (b.particles.factorial : ℝ)),
    ENNReal.ofReal_natCast, ← mul_assoc, ENNReal.mul_inv_cancel (by positivity)
      (ENNReal.natCast_ne_top _), one_mul]
  exact ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ interactionKernel_nonneg b v t _

set_option maxHeartbeats 2000000 in
private theorem summedWholePeriodBathKernel_eq_gram (b : Box) (v : Interaction) (T : Temperature)
    (X Y : Configuration b) :
    let t := T.val⁻¹ / 2
    summedWholePeriodBathKernel b v t X Y = (b.particles.factorial : ℝ≥0∞) *
      ∫⁻ Z, symmetricBathHalf b v t X Z * symmetricBathHalf b v t Y Z := by
  intro t
  have ht : 0 < t := half_pos (inv_pos.mpr T.property)
  let P := Equiv.Perm (Fin b.particles)
  let L (U Z : Configuration b) := ENNReal.ofReal (interactionKernel b v t (Z, U))
  let H := symmetricBathHalf b v t
  have hL (U : Configuration b) : Measurable (L U) :=
    (measurable_interactionKernel b v t).ennreal_ofReal.comp (measurable_id.prodMk measurable_const)
  have hH (U : Configuration b) : Measurable (H U) :=
    measurable_symmetricBathHalf_right b v t U
  have hSum (Z : Configuration b) :
      (∑ σ : P, L X Z * L (relabelConfiguration b σ Y) Z) =
        (b.particles.factorial : ℝ≥0∞) * (L X Z * H Y Z) := by
    rw [← Finset.mul_sum, ← factorial_mul_symmetricBathHalf b v t Y Z, mul_left_comm]
  have hPerm (σ : P) : (∫⁻ Z, L (relabelConfiguration b σ X) Z * H Y Z) =
      ∫⁻ Z, L X Z * H Y Z := by
    calc
      _ = ∫⁻ Z, L (relabelConfiguration b σ X) (relabelConfiguration b σ Z) *
          H Y (relabelConfiguration b σ Z) :=
        ((measurePreserving_relabelConfiguration b σ).lintegral_comp_emb
          (relabelConfiguration b σ).measurableEmbedding
          (fun Z ↦ L (relabelConfiguration b σ X) Z * H Y Z)).symm
      _ = _ := lintegral_congr fun Z ↦ congrArg₂ (· * ·)
        (congrArg ENNReal.ofReal (interactionKernel_relabel b v t σ Z X))
        (symmetricBathHalf_relabel_midpoint b v t σ Y Z)
  calc
    _ = ∑ σ : P, ∫⁻ Z, L X Z * L (relabelConfiguration b σ Y) Z := by
      unfold summedWholePeriodBathKernel
      apply Finset.sum_congr rfl
      intro σ _
      unfold wholePeriodBathEndpointKernel
      exact lintegral_congr fun Z ↦ by
        simp only [L, ofReal_interactionKernel b v ht]
    _ = (b.particles.factorial : ℝ≥0∞) * ∫⁻ Z, L X Z * H Y Z := by
      calc
        _ = ∫⁻ Z, ∑ σ : P, L X Z * L (relabelConfiguration b σ Y) Z :=
          (lintegral_finsetSum _ (fun σ _ ↦ (hL X).mul (hL (relabelConfiguration b σ Y)))).symm
        _ = ∫⁻ Z, (b.particles.factorial : ℝ≥0∞) * (L X Z * H Y Z) := lintegral_congr hSum
        _ = _ := lintegral_const_mul _ ((hL X).mul (hH Y))
    _ = ∑ σ : P, ∫⁻ Z, L (relabelConfiguration b σ X) Z * H Y Z := by
      simp only [hPerm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, P, Fintype.card_perm,
        Fintype.card_fin]
    _ = _ := by
      calc
        _ = ∫⁻ Z, ∑ σ : P, L (relabelConfiguration b σ X) Z * H Y Z :=
          (lintegral_finsetSum _ (fun σ _ ↦ (hL (relabelConfiguration b σ X)).mul (hH Y))).symm
        _ = ∫⁻ Z, (b.particles.factorial : ℝ≥0∞) * (H X Z * H Y Z) := by
          apply lintegral_congr
          intro Z
          rw [← Finset.sum_mul, ← factorial_mul_symmetricBathHalf b v t X Z, mul_assoc]
        _ = _ := lintegral_const_mul _ ((hH X).mul (hH Y))

set_option maxHeartbeats 1400000 in
/-- The arithmetic-mean consequence of the bath Gram representation. -/
theorem summedWholePeriodBathKernel_le_diagonal (b : Box) (v : Interaction) (T : Temperature)
    (X Y : Configuration b) :
    let t := T.val⁻¹ / 2
    summedWholePeriodBathKernel b v t X Y ≤
      (2 : ℝ≥0∞)⁻¹ * summedWholePeriodBathKernel b v t X X +
      (2 : ℝ≥0∞)⁻¹ * summedWholePeriodBathKernel b v t Y Y := by
  intro t
  let H := symmetricBathHalf b v t
  have hH (U : Configuration b) : Measurable (H U) :=
    measurable_symmetricBathHalf_right b v t U
  have h := lintegral_mono (μ := (volume : Measure (Configuration b))) fun Z ↦
    bathRow_mul_le (symmetrizedHeatKernel b v t (Z, X)) (symmetrizedHeatKernel b v t (Z, Y))
      (symmetrizedHeatKernel_nonneg b v t _) (symmetrizedHeatKernel_nonneg b v t _)
  change (∫⁻ Z, H X Z * H Y Z) ≤ ∫⁻ Z, (2 : ℝ≥0∞)⁻¹ * (H X Z * H X Z) +
    (2 : ℝ≥0∞)⁻¹ * (H Y Z * H Y Z) at h
  have hSquare (U : Configuration b) : Measurable (fun Z ↦ H U Z * H U Z) := (hH U).mul (hH U)
  have hScaled (U : Configuration b) : Measurable (fun Z ↦ (2 : ℝ≥0∞)⁻¹ * (H U Z * H U Z)) :=
    (hSquare U).const_mul _
  rw [lintegral_add_left (g := fun Z ↦ (2 : ℝ≥0∞)⁻¹ * (H Y Z * H Y Z)) (hScaled X),
    lintegral_const_mul _ (hSquare X), lintegral_const_mul _ (hSquare Y)] at h
  dsimp only [t] at *
  rw [summedWholePeriodBathKernel_eq_gram b v T X Y,
    summedWholePeriodBathKernel_eq_gram b v T X X, summedWholePeriodBathKernel_eq_gram b v T Y Y]
  simpa only [mul_add, mul_left_comm (b.particles.factorial : ℝ≥0∞)] using
    mul_le_mul' (le_refl (b.particles.factorial : ℝ≥0∞)) h

set_option maxHeartbeats 1400000 in
private theorem lintegral_wholePeriodBathEndpointKernel_diagonal (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 < t) (σ : Equiv.Perm (Fin b.particles))
    {F : Configuration b → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ X, wholePeriodBathEndpointKernel b v t X (relabelConfiguration b σ X) * F X) =
      ∫⁻ p, F p.1.1 ∂fixedPermutationLoopMeasure b v t σ := by
  let W (p : LabelledEndpoints b) := ENNReal.ofReal (permutationLoopPair b v t σ p)
  have hW : Measurable W := by
    unfold W permutationLoopPair
    exact ((measurable_interactionKernel b v t).mul ((measurable_interactionKernel b v t).comp
      (measurable_fst.prodMk ((relabelConfiguration b σ).measurable.comp measurable_snd)))).ennreal_ofReal
  have hKernel (X : Configuration b) :
      wholePeriodBathEndpointKernel b v t X (relabelConfiguration b σ X) =
        ∫⁻ Z, W (Z, X) := by
    unfold wholePeriodBathEndpointKernel
    apply lintegral_congr
    intro Z
    unfold W permutationLoopPair
    simp only [ENNReal.ofReal_mul (interactionKernel_nonneg b v t _), ofReal_interactionKernel b v ht]
  have hPhase := lintegral_fixedTwoCutLoopMeasure_halfReroot b v ⟨t, ht⟩ σ
    (hF.comp (measurable_fst.snd :
      Measurable (fun q : LabelledEndpoints b × WholePeriodPathArray b ↦ q.1.2)))
  simp only [fixedTwoCutLoopMeasure_refl_first] at hPhase
  change (∫⁻ p, F p.1.1 ∂fixedPermutationLoopMeasure b v t σ) =
    ∫⁻ p, F p.1.2 ∂fixedPermutationLoopMeasure b v t σ at hPhase
  let μ := (volume : Measure (Configuration b))
  let G (p : LabelledEndpoints b) := W p * F p.2
  have hG : Measurable G := hW.mul (hF.comp measurable_snd)
  calc
    _ = ∫⁻ X, ∫⁻ Z, G (Z, X) := by
      apply lintegral_congr
      intro X
      rw [hKernel]
      have hWX : Measurable (fun Z : Configuration b ↦ W (Z, X)) :=
        hW.comp (measurable_id.prodMk measurable_const)
      exact (lintegral_mul_const (F X) hWX).symm
    _ = ∫⁻ p, G p ∂EndpointVolume b := by
      rw [lintegral_prod _ hG.aemeasurable]
      exact lintegral_lintegral_swap (hG.comp measurable_swap).aemeasurable
    _ = ∫⁻ p, F p.1.2 ∂fixedPermutationLoopMeasure b v t σ := by
      have hId (U : Configuration b) : relabelConfiguration b (Equiv.refl _) U = U := by
        ext i
        simp
      have hMap := map_fixedTwoCutLoopMeasure_endpoints b v ht (Equiv.refl _) σ
      simp only [fixedTwoCutLoopMeasure_refl_first, hId] at hMap
      change (fixedPermutationLoopMeasure b v t σ).map Prod.fst =
        (EndpointVolume b).withDensity W at hMap
      let q (p : LabelledEndpoints b) := F p.2
      have hq : Measurable q := hF.comp measurable_snd
      change (∫⁻ p, G p ∂EndpointVolume b) =
        ∫⁻ p : LoopPathSample b, q p.1 ∂fixedPermutationLoopMeasure b v t σ
      calc
        _ = ∫⁻ p, q p ∂(EndpointVolume b).withDensity W :=
          (lintegral_withDensity_eq_lintegral_mul _ hW hq).symm
        _ = _ := by rw [← hMap, lintegral_map hq measurable_fst]
    _ = _ := hPhase.symm

set_option maxHeartbeats 1400000 in
/-- The Gram diagonal, integrated against a cut test, recovers the
canonical cut law with its original factorial and partition function. -/
theorem lintegral_summedWholePeriodBathKernel_diagonal (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {F : Configuration b → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ X, summedWholePeriodBathKernel b v (T.val⁻¹ / 2) X X * F X) =
      (b.particles.factorial : ℝ≥0∞) * ENNReal.ofReal (interactionPartitionFunction b v T) *
        ∫⁻ X, F X ∂canonicalCutLaw b v T := by
  let t := T.val⁻¹ / 2
  let P := Equiv.Perm (Fin b.particles)
  let W (σ : P) (X : Configuration b) :=
    wholePeriodBathEndpointKernel b v t X (relabelConfiguration b σ X) * F X
  have hW (σ : P) : Measurable (W σ) := ((measurable_wholePeriodBathEndpointKernel b v t).comp
    (measurable_id.prodMk (relabelConfiguration b σ).measurable)).mul hF
  have ht : 0 < t := half_pos (inv_pos.mpr T.property)
  let M : ℝ≥0∞ := b.particles.factorial
  change (∫⁻ X, (∑ σ : P, wholePeriodBathEndpointKernel b v t X (relabelConfiguration b σ X)) * F X) = _
  simp_rw [Finset.sum_mul]
  rw [lintegral_finsetSum _ (fun σ _ ↦ hW σ), mul_assoc, canonicalCutLaw_lintegral_mul_partition b v T hZ F hF,
    lintegral_permutationLoopMeasure_cut b v ht F hF]
  have hEach (σ : P) : (∫⁻ X, W σ X) =
      ∫⁻ p, F p.1 * ENNReal.ofReal (permutationLoopPair b v t σ p) ∂EndpointVolume b :=
    (lintegral_wholePeriodBathEndpointKernel_diagonal b v ht σ hF).trans
      (lintegral_fixedPermutationLoopMeasure_cut b v ht σ F hF)
  simp_rw [← hEach]
  change _ = M * (ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) * _)
  rw [ENNReal.ofReal_inv_of_pos (by positivity : 0 < (b.particles.factorial : ℝ)),
    ENNReal.ofReal_natCast, ← mul_assoc, ENNReal.mul_inv_cancel (by positivity)
      (ENNReal.natCast_ne_top _), one_mul]

end
end BoseEinstein.MarkedSegment




