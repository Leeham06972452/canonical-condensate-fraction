import BoseEinstein.ModeProjection
import BoseEinstein.RootConfiguration

/-!
# Position-space formula for a labelled momentum projection

At a fixed bath configuration the projection onto a selected mode is the
rank-one integral in the distinguished particle's position. The formula
identifies this integral with the same projection used in the Fourier count.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace

noncomputable section

private def continuousPlaneWave (L : SideLength) (q : Mode) : C(Torus L, ℂ) :=
  ⟨planeWave L q, continuous_const.mul (continuous_finsetProd _ (fun j _ ↦
    (fourier (q j)).continuous.comp (continuous_apply j)))⟩

/-- The Fourier coefficient obtained by varying only the distinguished position. -/
def rootModeAmplitude (b : Box) (root : Fin b.particles) (q : Mode)
    (f : Configuration b → ℂ) (Y : BathConfiguration b root) : ℂ :=
  ∫ x : Torus b.side, conj (planeWave b.side q x) * f ((splitRootConfiguration b root).symm (x, Y))

/-- The rank-one projection in the position of the distinguished label. -/
def rootModeEvaluation (b : Box) (root : Fin b.particles) (q : Mode)
    (f : Configuration b → ℂ) (X : Configuration b) : ℂ :=
  planeWave b.side q (X root) * rootModeAmplitude b root q f (splitRootConfiguration b root X).2

theorem measurable_rootModeAmplitude (b : Box) (root : Fin b.particles) (q : Mode)
    {f : Configuration b → ℂ} (hf : Measurable f) : Measurable (rootModeAmplitude b root q f) := by
  let W := continuousPlaneWave b.side q
  let e := splitRootConfiguration b root
  have h : Measurable (fun p : Torus b.side × BathConfiguration b root ↦
      conj (W p.1) * f (e.symm p)) :=
    (((continuous_star : Continuous (star : ℂ → ℂ)).measurable.comp W.continuous.measurable).comp
      measurable_fst).mul (hf.comp e.symm.measurable)
  exact h.stronglyMeasurable.integral_prod_left'.measurable

private theorem measurable_rootModeEvaluation (b : Box) (root : Fin b.particles) (q : Mode)
    {f : Configuration b → ℂ} (hf : Measurable f) : Measurable (rootModeEvaluation b root q f) :=
  ((continuousPlaneWave b.side q).continuous.measurable.comp (measurable_pi_apply root)).mul
    ((measurable_rootModeAmplitude b root q hf).comp (splitRootConfiguration b root).measurable.snd)

private theorem memLp_rootModeEvaluation (b : Box) (root : Fin b.particles) (q : Mode)
    {f : Configuration b → ℂ} (hf : Measurable f) {C : ℝ}
    (hB : ∀ X, ‖f X‖ ≤ C) : MemLp (rootModeEvaluation b root q f) 2 volume := by
  let W := continuousPlaneWave b.side q
  let M := (volume : Measure (Torus b.side)).real Set.univ
  have hA (Y : BathConfiguration b root) : ‖rootModeAmplitude b root q f Y‖ ≤ M * (‖W‖ * C) := by
    unfold rootModeAmplitude
    refine (norm_integral_le_of_norm_le_const (μ := (volume : Measure (Torus b.side))) (C := ‖W‖ * C) ?_).trans_eq ?_
    · exact Eventually.of_forall (fun x ↦ by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul (W.norm_coe_le_norm x) (hB _) (norm_nonneg _) (norm_nonneg _))
    · exact mul_comm _ M
  apply MemLp.of_bound (measurable_rootModeEvaluation b root q hf).aestronglyMeasurable
    (‖W‖ * (M * (‖W‖ * C)))
  exact Eventually.of_forall (fun X ↦ by
    rw [rootModeEvaluation, norm_mul]
    exact mul_le_mul (W.norm_coe_le_norm _) (hA _) (norm_nonneg _) (norm_nonneg _))

private theorem rootModeAmplitude_evaluation (b : Box) (root : Fin b.particles) (p q : Mode)
    (f : Configuration b → ℂ) (Y : BathConfiguration b root) :
    rootModeAmplitude b root p (rootModeEvaluation b root q f) Y =
      if p = q then rootModeAmplitude b root q f Y else 0 := by
  unfold rootModeAmplitude
  simp only [rootModeEvaluation, mergeRootConfiguration_root, MeasurableEquiv.apply_symm_apply]
  rw [show (∫ x : Torus b.side, conj (planeWave b.side p x) *
      (planeWave b.side q x * rootModeAmplitude b root q f Y)) =
    (∫ x : Torus b.side, conj (planeWave b.side p x) * planeWave b.side q x) *
      rootModeAmplitude b root q f Y by simp only [← mul_assoc, integral_mul_const]]
  rw [integral_conj_planeWave_mul_planeWave]
  split <;> simp_all only [one_mul, zero_mul, rootModeAmplitude]

private theorem repr_toLp_eq_integral_rootModeAmplitude (b : Box) (root : Fin b.particles)
    (k : ModeAssignment b.particles) {f : Configuration b → ℂ} (hf : MemLp f 2 volume) :
    (configurationFourierBasis b).repr (hf.toLp f) k =
      ∫ Y : BathConfiguration b root,
        conj (∏ j : {i : Fin b.particles // i ≠ root}, planeWave b.side (k j) (Y j)) *
          rootModeAmplitude b root (k root) f Y := by
  let W := configurationFourierBasis b k
  let e := splitRootConfiguration b root
  let G (X : Configuration b) := conj (configurationWave b k X) * f X
  let μ := (volume : Measure (Torus b.side))
  let ν := (volume : Measure (BathConfiguration b root))
  have hE : (fun X : Configuration b ↦ ⟪W X, hf.toLp f X⟫_ℂ) =ᵐ[volume] G := by
    filter_upwards [configurationFourierBasis_ae_eq b k, hf.coeFn_toLp] with X hW hF
    rw [RCLike.inner_apply, hF]
    change f X * conj ((configurationFourierBasis b k) X) = G X
    dsimp only [G]
    rw [hW, mul_comm]
  have hI : Integrable G (volume : Measure (Configuration b)) :=
    (L2.integrable_inner (𝕜 := ℂ) W (hf.toLp f)).congr hE
  let hP := (measurePreserving_splitRootConfiguration b root).symm e
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]
  calc
    _ = ∫ X, G X := integral_congr_ae hE
    _ = ∫ z, G (e.symm z) ∂μ.prod ν :=
      (hP.integral_comp e.symm.measurableEmbedding G).symm
    _ = ∫ Y, ∫ x, G (e.symm (x, Y)) ∂μ ∂ν :=
      integral_prod_symm _ (hP.integrable_comp_of_integrable hI)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with Y
      let c := conj (∏ j : {i : Fin b.particles // i ≠ root}, planeWave b.side (k j) (Y j))
      change (∫ x : Torus b.side, G (e.symm (x, Y))) = c * rootModeAmplitude b root (k root) f Y
      rw [rootModeAmplitude, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      change conj (configurationWave b k ((splitRootConfiguration b root).symm (x, Y))) * f (e.symm (x, Y)) =
        c * (conj (planeWave b.side (k root) x) * f (e.symm (x, Y)))
      rw [configurationWave_mergeRoot, map_mul]
      dsimp only [c]
      ring

/-- For a bounded measurable representative, the labelled mode projection
is given almost everywhere by the position-space rank-one integral. -/
theorem labelledModeProjection_ae_rootModeEvaluation (b : Box) (root : Fin b.particles) (q : Mode)
    {f : Configuration b → ℂ} (hf : Measurable f) (hfLp : MemLp f 2 volume)
    {C : ℝ} (hB : ∀ X, ‖f X‖ ≤ C) :
    (labelledModeProjection b root q (hfLp.toLp f) : Configuration b → ℂ) =ᵐ[volume]
      rootModeEvaluation b root q f := by
  let g := rootModeEvaluation b root q f
  have hg : MemLp g 2 volume := memLp_rootModeEvaluation b root q hf hB
  suffices he : labelledModeProjection b root q (hfLp.toLp f) = hg.toLp g by
    rw [he]
    exact hg.coeFn_toLp
  apply (configurationFourierBasis b).repr.injective
  apply lp.ext
  funext k
  unfold labelledModeProjection
  rw [repr_diagonalInBasis_apply, repr_toLp_eq_integral_rootModeAmplitude b root k hfLp,
    repr_toLp_eq_integral_rootModeAmplitude b root k hg]
  simp_rw [g, rootModeAmplitude_evaluation]
  split <;> simp_all

end
end BoseEinstein
