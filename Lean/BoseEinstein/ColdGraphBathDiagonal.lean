import BoseEinstein.BosonicKernelBuffers
import BoseEinstein.BridgePartition
import BoseEinstein.CanonicalOpenCycleSymmetry
import BoseEinstein.MarkedSegmentCanonicalDominationCut

/-! # Physical bath reductions for the marked string sum -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory OAI.HardSphere
open scoped ENNReal

open private symmetrizedKernelProduct_eq_labelled_left from BoseEinstein.BosonicKernelBuffers
open private measurable_permutationLoopPair permutationLoopPair_nonneg from BoseEinstein.PermutationTrace

noncomputable section

private def bathHalfRow (b : Box) (v : Interaction) (T : Temperature) : LabelledEndpoints b → ℝ≥0∞ :=
  fun p ↦ ENNReal.ofReal (symmetrizedHeatKernel b v (T.val⁻¹ / 2) p)

private theorem measurable_bathHalfRow (b : Box) (v : Interaction) (T : Temperature) :
    Measurable (bathHalfRow b v T) :=
  (measurable_symmetrizedHeatKernel b v _).ennreal_ofReal

private def bathNormalizer (b : Box) (v : Interaction) (T : Temperature) : ℝ≥0∞ :=
  (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹

private theorem bathHalfRow_lintegral_eq_labelled (b : Box) (v : Interaction) (T : Temperature)
    (X Y : Configuration b) :
    (∫⁻ Z, bathHalfRow b v T (X, Z) * bathHalfRow b v T (Y, Z)) =
      ∫⁻ Z, ENNReal.ofReal (interactionKernel b v (T.val⁻¹ / 2) (X, Z)) * bathHalfRow b v T (Y, Z) := by
  let t := T.val⁻¹ / 2
  have ht : 0 < t := half_pos (inv_pos.mpr T.property)
  let Q (Z : Configuration b) := symmetrizedHeatKernel b v t (Y, Z)
  let R (Z : Configuration b) := symmetrizedHeatKernel b v t (X, Z)
  let L (Z : Configuration b) := interactionKernel b v t (X, Z)
  have hQ : Measurable Q := (measurable_symmetrizedHeatKernel b v t).comp
    (measurable_const.prodMk measurable_id)
  obtain ⟨M, hM, hSym⟩ := symmetrizedHeatKernel_bounded b v ht
  obtain ⟨N, hN, hLab⟩ := interactionKernel_bounded b v ht
  have hIntegral (f : Configuration b → ℝ) (hf : Measurable f)
      (hf₀ : ∀ Z, 0 ≤ f Z) {C : ℝ} (hfB : ∀ Z, f Z ≤ C) :
      (∫⁻ Z, ENNReal.ofReal (f Z) * ENNReal.ofReal (Q Z)) =
        ENNReal.ofReal (∫ Z, f Z * Q Z) := by
    have h₀ (Z : Configuration b) : 0 ≤ f Z * Q Z :=
      mul_nonneg (hf₀ Z) (symmetrizedHeatKernel_nonneg b v t _)
    have hI : Integrable (fun Z ↦ f Z * Q Z) volume := by
      refine (integrable_const (C * M)).mono' (hf.mul hQ).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun Z ↦ by
        rw [Real.norm_of_nonneg (h₀ Z)]
        exact mul_le_mul (hfB Z) (hSym _) (symmetrizedHeatKernel_nonneg b v t _) ((hf₀ Z).trans (hfB Z))
    simp_rw [← ENNReal.ofReal_mul (hf₀ _)]
    exact (ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall h₀)).symm
  change (∫⁻ Z, ENNReal.ofReal (R Z) * ENNReal.ofReal (Q Z)) =
    ∫⁻ Z, ENNReal.ofReal (L Z) * ENNReal.ofReal (Q Z)
  rw [hIntegral R ((measurable_symmetrizedHeatKernel b v t).comp (measurable_const.prodMk measurable_id))
      (fun Z ↦ symmetrizedHeatKernel_nonneg b v t (X, Z)) (fun Z ↦ hSym (X, Z)),
    hIntegral L ((measurable_interactionKernel b v t).comp (measurable_const.prodMk measurable_id))
      (fun Z ↦ interactionKernel_nonneg b v t (X, Z)) (fun Z ↦ hLab (X, Z))]
  exact congrArg ENNReal.ofReal (symmetrizedKernelProduct_eq_labelled_left b v ht ht X Y)

/-- The normalized full time-cut density represented by the square of the
physical symmetrized half-period row. -/
def coldGraphBathCutDensity (b : Box) (v : Interaction) (T : Temperature) (X : Configuration b) : ℝ≥0∞ :=
  bathNormalizer b v T * ∫⁻ Z, bathHalfRow b v T (X, Z) * bathHalfRow b v T (X, Z)

theorem measurable_coldGraphBathCutDensity (b : Box) (v : Interaction) (T : Temperature) :
    Measurable (coldGraphBathCutDensity b v T) := by
  unfold coldGraphBathCutDensity
  exact ((measurable_bathHalfRow b v T).mul (measurable_bathHalfRow b v T)).lintegral_prod_right'.const_mul _

private theorem bathHalfRow_lintegral_loop (b : Box) (v : Interaction) (T : Temperature)
    {F : Configuration b → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p : LabelledEndpoints b, F p.1 * (bathHalfRow b v T p * bathHalfRow b v T p)
        ∂EndpointVolume b) =
      ∫⁻ p, F (canonicalCutConfiguration b p) ∂permutationLoopMeasure b v (T.val⁻¹ / 2) := by
  let t := T.val⁻¹ / 2
  have ht : 0 < t := half_pos (inv_pos.mpr T.property)
  let H := bathHalfRow b v T
  let L (p : LabelledEndpoints b) := ENNReal.ofReal (interactionKernel b v t p)
  let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
  let W (σ : Equiv.Perm (Fin b.particles)) (p : LabelledEndpoints b) :=
    F p.1 * ENNReal.ofReal (permutationLoopPair b v t σ p)
  have hH := measurable_bathHalfRow b v T
  have hL : Measurable L := (measurable_interactionKernel b v t).ennreal_ofReal
  have hW (σ : Equiv.Perm (Fin b.particles)) : Measurable (W σ) :=
    (hF.comp measurable_fst).mul (measurable_permutationLoopPair b v t σ).ennreal_ofReal
  have hLab (p : LabelledEndpoints b) : F p.1 * (L p * H p) = c * ∑ σ, W σ p := by
    have hP := fun σ ↦ permutationLoopPair_nonneg b v t σ p
    dsimp only [L, H, bathHalfRow]
    rw [← ENNReal.ofReal_mul (interactionKernel_nonneg b v t p)]
    unfold symmetrizedHeatKernel
    change F p.1 * ENNReal.ofReal (interactionKernel b v t p *
      ((b.particles.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin b.particles),
        interactionKernel b v t (p.1, relabelConfiguration b σ p.2))) = _
    rw [mul_left_comm, Finset.mul_sum, ENNReal.ofReal_mul (by positivity : 0 ≤ (b.particles.factorial : ℝ)⁻¹)]
    change F p.1 * (c * ENNReal.ofReal (∑ σ : Equiv.Perm (Fin b.particles), permutationLoopPair b v t σ p)) = _
    rw [ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ hP σ), mul_left_comm (F p.1), Finset.mul_sum]
  calc
    _ = ∫⁻ X : Configuration b, ∫⁻ Z, F X * (H (X, Z) * H (X, Z)) :=
      lintegral_prod _ ((hF.comp measurable_fst).mul (hH.mul hH)).aemeasurable
    _ = ∫⁻ X : Configuration b, ∫⁻ Z, F X * (L (X, Z) * H (X, Z)) := by
      apply lintegral_congr
      intro X
      have hX : Measurable (fun Z : Configuration b ↦ (X, Z)) := measurable_const.prodMk measurable_id
      have h₁ : Measurable (fun Z ↦ H (X, Z) * H (X, Z)) := (hH.mul hH).comp hX
      have h₂ : Measurable (fun Z ↦ L (X, Z) * H (X, Z)) := (hL.mul hH).comp hX
      rw [lintegral_const_mul _ h₁, lintegral_const_mul _ h₂]
      exact congrArg (F X * ·) (bathHalfRow_lintegral_eq_labelled b v T X X)
    _ = ∫⁻ p : LabelledEndpoints b, F p.1 * (L p * H p) ∂EndpointVolume b :=
      (lintegral_prod _ ((hF.comp measurable_fst).mul (hL.mul hH)).aemeasurable).symm
    _ = _ := by
      simp_rw [hLab]
      rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun σ _ ↦ hW σ),
        lintegral_finsetSum _ (fun σ _ ↦ hW σ), lintegral_permutationLoopMeasure_cut b v ht F hF]

/-- Integrating the normalized diagonal tests the actual canonical time-cut
law, with its original partition function. -/
theorem lintegral_coldGraphBathCutDensity_mul (b : Box) (v : Interaction) (T : Temperature)
    {F : Configuration b → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ X, coldGraphBathCutDensity b v T X * F X) = ∫⁻ X, F X ∂canonicalCutLaw b v T := by
  let H := bathHalfRow b v T
  have hH := measurable_bathHalfRow b v T
  rw [canonicalCutLaw, lintegral_map hF (measurable_canonicalCutConfiguration b),
    canonicalLoopMeasure, lintegral_smul_measure, smul_eq_mul]
  change (∫⁻ X, (bathNormalizer b v T * (∫⁻ Z, H (X, Z) * H (X, Z))) * F X) = _
  have hRow : Measurable (fun X ↦ (∫⁻ Z, H (X, Z) * H (X, Z)) * F X) :=
    (hH.mul hH).lintegral_prod_right'.mul hF
  simp_rw [mul_assoc]
  rw [lintegral_const_mul _ hRow, ← bathHalfRow_lintegral_loop b v T hF]
  apply congrArg (bathNormalizer b v T * ·)
  have hProd : Measurable (fun p : LabelledEndpoints b ↦ F p.1 * (H p * H p)) :=
    (hF.comp measurable_fst).mul (hH.mul hH)
  rw [lintegral_prod _ hProd.aemeasurable]
  apply lintegral_congr
  intro X
  have hX : Measurable (fun Z ↦ H (X, Z) * H (X, Z)) :=
    (hH.mul hH).comp (measurable_const.prodMk measurable_id)
  change (∫⁻ Z, H (X, Z) * H (X, Z)) * F X = ∫⁻ Z, F X * (H (X, Z) * H (X, Z))
  rw [lintegral_const_mul _ hX, mul_comm]

private theorem bathHalfRow_relabel_left (b : Box) (v : Interaction) (T : Temperature)
    (σ : Equiv.Perm (Fin b.particles)) (X Y : Configuration b) :
    bathHalfRow b v T (relabelConfiguration b σ X, Y) = bathHalfRow b v T (X, Y) := by
  let t := T.val⁻¹ / 2
  unfold bathHalfRow symmetrizedHeatKernel
  apply congrArg ENNReal.ofReal
  congr 1
  calc
    _ = ∑ τ : Equiv.Perm (Fin b.particles), interactionKernel b v t (X, relabelConfiguration b (τ * σ⁻¹) Y) := by
      apply Finset.sum_congr rfl
      intro τ _
      have h : relabelConfiguration b σ (relabelConfiguration b (τ * σ⁻¹) Y) = relabelConfiguration b τ Y := by
        funext i
        simp only [relabelConfiguration_apply, Equiv.Perm.mul_apply]
        change Y (τ (σ.symm (σ i))) = Y (τ i)
        rw [Equiv.symm_apply_apply]
      rw [← h, interactionKernel_relabel]
    _ = _ := Equiv.sum_comp (Equiv.mulRight σ⁻¹) (fun τ ↦ interactionKernel b v t (X, relabelConfiguration b τ Y))

/-- The physical cut density is pointwise invariant under relabeling. -/
theorem coldGraphBathCutDensity_relabel (b : Box) (v : Interaction) (T : Temperature)
    (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
    coldGraphBathCutDensity b v T (relabelConfiguration b σ X) = coldGraphBathCutDensity b v T X := by
  unfold coldGraphBathCutDensity
  simp_rw [bathHalfRow_relabel_left]

private def bathKernel (b : Box) (v : Interaction) (T : Temperature) (p : LabelledEndpoints b) : ℝ≥0∞ :=
  bathNormalizer b v T * ∫⁻ Z, bathHalfRow b v T (p.1, Z) * bathHalfRow b v T (p.2, Z)

private theorem measurable_bathKernel (b : Box) (v : Interaction) (T : Temperature) :
    Measurable (bathKernel b v T) := by
  have h := measurable_bathHalfRow b v T
  have h₁ : Measurable (fun p : LabelledEndpoints b × Configuration b ↦ bathHalfRow b v T (p.1.1, p.2)) :=
    h.comp (measurable_fst.fst.prodMk measurable_snd)
  have h₂ : Measurable (fun p : LabelledEndpoints b × Configuration b ↦ bathHalfRow b v T (p.1.2, p.2)) :=
    h.comp (measurable_fst.snd.prodMk measurable_snd)
  exact (h₁.mul h₂).lintegral_prod_right'.const_mul _

private theorem bathRow_mul_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal a * ENNReal.ofReal b ≤
      (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal a * ENNReal.ofReal a) +
        (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal b * ENNReal.ofReal b) := by
  have h : a * b ≤ 2⁻¹ * (a * a) + 2⁻¹ * (b * b) := by
    nlinarith only [sq_nonneg (a - b)]
  rw [← ENNReal.ofReal_mul ha]
  apply (ENNReal.ofReal_le_ofReal h).trans_eq
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)⁻¹), ENNReal.ofReal_mul ha,
    ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)⁻¹), ENNReal.ofReal_mul hb,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

private theorem bathKernel_le_diagonal (b : Box) (v : Interaction) (T : Temperature) (X Y : Configuration b) :
    bathKernel b v T (X, Y) ≤ (2 : ℝ≥0∞)⁻¹ * bathKernel b v T (X, X) +
      (2 : ℝ≥0∞)⁻¹ * bathKernel b v T (Y, Y) := by
  let H := bathHalfRow b v T
  have hH := measurable_bathHalfRow b v T
  have hDiag (A : Configuration b) : Measurable (fun Z ↦ H (A, Z) * H (A, Z)) :=
    (hH.mul hH).comp (measurable_const.prodMk measurable_id)
  have h := lintegral_mono (μ := (volume : Measure (Configuration b))) fun Z ↦
    bathRow_mul_le (symmetrizedHeatKernel b v (T.val⁻¹ / 2) (X, Z))
      (symmetrizedHeatKernel b v (T.val⁻¹ / 2) (Y, Z))
      (symmetrizedHeatKernel_nonneg b v _ _) (symmetrizedHeatKernel_nonneg b v _ _)
  change (∫⁻ Z, H (X, Z) * H (Y, Z)) ≤
    ∫⁻ Z, (2 : ℝ≥0∞)⁻¹ * (H (X, Z) * H (X, Z)) + (2 : ℝ≥0∞)⁻¹ * (H (Y, Z) * H (Y, Z)) at h
  rw [lintegral_add_left ((hDiag X).const_mul _), lintegral_const_mul _ (hDiag X),
    lintegral_const_mul _ (hDiag Y)] at h
  unfold bathKernel
  simpa only [mul_add, mul_left_comm (bathNormalizer b v T)] using
    mul_le_mul' (le_refl (bathNormalizer b v T)) h

private abbrev BathComplement {b : Box} {k : ℕ} (e : Fin k ↪ Fin b.particles) :=
  {i : Fin b.particles // i ∉ Set.range e} → Torus b.side

private def bathMarkedIndexEquiv {b : Box} {k : ℕ} (e : Fin k ↪ Fin b.particles) :
    Fin k ⊕ {i : Fin b.particles // i ∉ Set.range e} ≃ Fin b.particles := by
  classical
  exact ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range e))

private theorem bathMarkedIndexEquiv_inl {b : Box} {k : ℕ} (e : Fin k ↪ Fin b.particles) (i : Fin k) :
    bathMarkedIndexEquiv e (.inl i) = e i := rfl

private def bathMarkedSplit (b : Box) {k : ℕ} (e : Fin k ↪ Fin b.particles) :
    Configuration b ≃ᵐ Configuration (b.withParticles k) × BathComplement e :=
  splitPi (bathMarkedIndexEquiv e)

private def bathComplementVolume (b : Box) {k : ℕ} (e : Fin k ↪ Fin b.particles) :
    Measure (BathComplement e) := by
  classical
  exact Measure.pi fun _ ↦ (volume : Measure (Torus b.side))

private instance (b : Box) {k : ℕ} (e : Fin k ↪ Fin b.particles) : IsFiniteMeasure (bathComplementVolume b e) := by
  classical
  unfold bathComplementVolume
  infer_instance

private theorem measurePreserving_bathMarkedSplit (b : Box) {k : ℕ} (e : Fin k ↪ Fin b.particles) :
    MeasurePreserving (bathMarkedSplit b e) volume
      ((volume : Measure (Configuration (b.withParticles k))).prod (bathComplementVolume b e)) := by
  classical
  exact measurePreserving_splitPi volume (bathMarkedIndexEquiv e)

private def reducedBathAtEmbedding (b : Box) (v : Interaction) (T : Temperature)
    {k : ℕ} (e : Fin k ↪ Fin b.particles) (p : LabelledEndpoints (b.withParticles k)) : ℝ≥0∞ :=
  ∫⁻ z, bathKernel b v T ((bathMarkedSplit b e).symm (p.1, z), (bathMarkedSplit b e).symm (p.2, z))
    ∂bathComplementVolume b e

private theorem measurable_reducedBathAtEmbedding (b : Box) (v : Interaction) (T : Temperature)
    {k : ℕ} (e : Fin k ↪ Fin b.particles) : Measurable (reducedBathAtEmbedding b v T e) := by
  let S := bathMarkedSplit b e
  have h₁ : Measurable (fun p : LabelledEndpoints (b.withParticles k) × BathComplement e ↦ S.symm (p.1.1, p.2)) :=
    S.symm.measurable.comp (measurable_fst.fst.prodMk measurable_snd)
  have h₂ : Measurable (fun p : LabelledEndpoints (b.withParticles k) × BathComplement e ↦ S.symm (p.1.2, p.2)) :=
    S.symm.measurable.comp (measurable_fst.snd.prodMk measurable_snd)
  exact ((measurable_bathKernel b v T).comp (h₁.prodMk h₂)).lintegral_prod_right'

/-- The ordered `k`-position bath kernel is the sum of partial traces over
the complementary coordinates of all ordered embeddings. -/
def coldGraphReducedBath (b : Box) (v : Interaction) (T : Temperature)
    (k : ℕ) (p : LabelledEndpoints (b.withParticles k)) : ℝ≥0∞ :=
  ∑ e : Fin k ↪ Fin b.particles, reducedBathAtEmbedding b v T e p

theorem measurable_coldGraphReducedBath (b : Box) (v : Interaction) (T : Temperature) (k : ℕ) :
    Measurable (coldGraphReducedBath b v T k) :=
  Finset.measurable_fun_sum _ (fun e _ ↦ measurable_reducedBathAtEmbedding b v T e)

/-- Applying the arithmetic mean inequality before the complementary
coordinates are integrated yields domination by the exact two diagonals. -/
theorem coldGraphReducedBath_le_diagonal (b : Box) (v : Interaction) (T : Temperature) (k : ℕ)
    (X Y : Configuration (b.withParticles k)) :
    coldGraphReducedBath b v T k (X, Y) ≤ (2 : ℝ≥0∞)⁻¹ * coldGraphReducedBath b v T k (X, X) +
      (2 : ℝ≥0∞)⁻¹ * coldGraphReducedBath b v T k (Y, Y) := by
  unfold coldGraphReducedBath
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  let S := bathMarkedSplit b e
  have hDiag (A : Configuration (b.withParticles k)) :
      Measurable (fun z : BathComplement e ↦ bathKernel b v T (S.symm (A, z), S.symm (A, z))) := by
    have hS : Measurable (fun z : BathComplement e ↦ S.symm (A, z)) :=
      S.symm.measurable.comp (measurable_const.prodMk measurable_id)
    exact (measurable_bathKernel b v T).comp (hS.prodMk hS)
  unfold reducedBathAtEmbedding
  rw [← lintegral_const_mul _ (hDiag X), ← lintegral_const_mul _ (hDiag Y),
    ← lintegral_add_left ((hDiag X).const_mul _)]
  exact lintegral_mono fun z ↦ bathKernel_le_diagonal b v T (S.symm (X, z)) (S.symm (Y, z))

private theorem lintegral_reducedBathAtEmbedding_diagonal (b : Box) (v : Interaction) (T : Temperature)
    {k : ℕ} (e : Fin k ↪ Fin b.particles) {F : Configuration (b.withParticles k) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ X, reducedBathAtEmbedding b v T e (X, X) * F X) =
      ∫⁻ X : Configuration b, F (X ∘ e) ∂canonicalCutLaw b v T := by
  let S := bathMarkedSplit b e
  let D := coldGraphBathCutDensity b v T
  have hS (X : Configuration b) : (S X).1 = X ∘ e := by
    funext i
    exact (splitPi_fst_apply (bathMarkedIndexEquiv e) X i).trans
      (congrArg X (bathMarkedIndexEquiv_inl e i))
  let G (p : Configuration (b.withParticles k) × BathComplement e) := D (S.symm p) * F p.1
  have hD := measurable_coldGraphBathCutDensity b v T
  have hG : Measurable G := (hD.comp S.symm.measurable).mul (hF.comp measurable_fst)
  calc
    _ = ∫⁻ p, G p ∂(volume.prod (bathComplementVolume b e)) := by
      rw [lintegral_prod _ hG.aemeasurable]
      apply lintegral_congr
      intro X
      have hI : Measurable (fun z : BathComplement e ↦ D (S.symm (X, z))) :=
        hD.comp (S.symm.measurable.comp (measurable_const.prodMk measurable_id))
      change (∫⁻ z, D (S.symm (X, z)) ∂bathComplementVolume b e) * F X =
        ∫⁻ z, D (S.symm (X, z)) * F X ∂bathComplementVolume b e
      exact (lintegral_mul_const _ hI).symm
    _ = ∫⁻ X : Configuration b, D X * F (X ∘ e) := by
      rw [← (measurePreserving_bathMarkedSplit b e).lintegral_comp hG]
      apply lintegral_congr
      intro X
      change D (S.symm (S X)) * F (S X).1 = _
      rw [S.symm_apply_apply, hS]
    _ = _ := lintegral_coldGraphBathCutDensity_mul b v T (by
      have hE : Measurable (fun X : Configuration b ↦ X ∘ e) :=
        Measurable.of_eval fun i ↦ measurable_pi_apply (e i)
      exact hF.comp hE)

/-- The reduced bath diagonal is the ordered factorial position measure of
the original canonical cut, including the zero and overfilled degrees. -/
theorem lintegral_coldGraphReducedBath_diagonal (b : Box) (v : Interaction) (T : Temperature)
    (k : ℕ) {F : Configuration (b.withParticles k) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ X, coldGraphReducedBath b v T k (X, X) * F X) =
      ∫⁻ X : Configuration b, (∑ e : Fin k ↪ Fin b.particles, F (X ∘ e)) ∂canonicalCutLaw b v T := by
  have hM (e : Fin k ↪ Fin b.particles) : Measurable (fun X : Configuration (b.withParticles k) ↦
      reducedBathAtEmbedding b v T e (X, X) * F X) :=
    ((measurable_reducedBathAtEmbedding b v T e).comp (measurable_id.prodMk measurable_id)).mul hF
  have hN (e : Fin k ↪ Fin b.particles) : Measurable (fun X : Configuration b ↦ F (X ∘ e)) :=
    hF.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (e i))
  simp_rw [coldGraphReducedBath, Finset.sum_mul]
  rw [lintegral_finsetSum _ (fun e _ ↦ hM e), lintegral_finsetSum _ (fun e _ ↦ hN e)]
  exact Finset.sum_congr rfl fun e _ ↦ lintegral_reducedBathAtEmbedding_diagonal b v T e hF

/-- Summing unordered strings attached to the physical reduced bath costs
at most the time-cut Laplace transform of their row and column profile. -/
theorem coldGraphReducedBath_stringLaplace_le (b : Box) (v : Interaction) (T : Temperature)
    {K : Torus b.side × Torus b.side → ℝ≥0∞} (hK : Measurable K)
    {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x)
    {s : ℝ} (hs : 0 ≤ s)
    (hrow : ∀ x, (∫⁻ y, K (x, y)) ≤ ENNReal.ofReal (s * ψ x))
    (hcol : ∀ y, (∫⁻ x, K (x, y)) ≤ ENNReal.ofReal (s * ψ y))
    {q B : ℝ≥0∞}
    (hcut : q * (∫⁻ x, ENNReal.ofReal (Real.exp (s * cutFieldSum b ψ x)) ∂canonicalCutLaw b v T) ≤ B) :
    q * (∑ k ∈ Finset.range (b.particles + 1), (k.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ p : LabelledEndpoints (b.withParticles k), coldGraphReducedBath b v T k p *
        (∏ i, K (p.1 i, p.2 i)) ∂EndpointVolume (b.withParticles k)) ≤ B := by
  exact canonicalCut_stringWeight_le b v T hK (coldGraphReducedBath b v T)
    (fun k X ↦ coldGraphReducedBath b v T k (X, X))
    (fun k ↦ (measurable_coldGraphReducedBath b v T k).comp (measurable_id.prodMk measurable_id))
    (coldGraphReducedBath_le_diagonal b v T)
    (fun k _ hF ↦ lintegral_coldGraphReducedBath_diagonal b v T k hF) ψ hψ hψ₀ hs hrow hcol hcut

end
end BoseEinstein.MarkedSegment
