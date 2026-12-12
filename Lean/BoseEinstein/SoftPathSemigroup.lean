import BoseEinstein.SoftPathSplit
import OAI.Analysis.HardSphere.Geometry.KilledObservable

/-!
# Composition of soft path operators

Averaging a bounded endpoint observable gives a representative of the
weighted operator on labelled configurations. Independent Brownian
increments and the split interaction weight give the semigroup law.
-/

namespace BoseEinstein

open MeasureTheory Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

private def softPathObservable (b : Box) (v : BoundedRepulsion) (t : ℝ)
    (g : Configuration b → ℂ) (ω : ConfigurationPath b.particles b.side) : ℂ :=
  (softPathWeight b v t ω : ℂ) * g (ω 1)

private theorem measurable_softPathObservable (b : Box) (v : BoundedRepulsion) (t : ℝ)
    {g : Configuration b → ℂ} (hg : Measurable g) :
    Measurable (softPathObservable b v t g) :=
  (Complex.continuous_ofReal.measurable.comp (measurable_softPathWeight b v t)).mul
    (hg.comp (continuous_eval_const (1 : Time)).measurable)

private theorem norm_softPathObservable_le (b : Box) (v : BoundedRepulsion) {t : ℝ}
    (ht : 0 ≤ t) {g : Configuration b → ℂ} {C : ℝ} (hg : ∀ X, ‖g X‖ ≤ C)
    (ω : ConfigurationPath b.particles b.side) : ‖softPathObservable b v t g ω‖ ≤ C := by
  rw [softPathObservable, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (softPathWeight_pos b v t ω)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (softPathWeight_le_one b v ht ω)).trans (hg _)

/-- Weighted expectation along a Brownian path whose initial position is fixed. -/
def softPathAverage (b : Box) (v : BoundedRepulsion) (t : ℝ)
    (g : Configuration b → ℂ) (X : Configuration b) : ℂ :=
  ∫ w, softPathObservable b v t g (freeTrajectory b.particles b.side t w X)
    ∂coordinateWiener b.particles

theorem measurable_softPathAverage (b : Box) (v : BoundedRepulsion) (t : ℝ)
    {g : Configuration b → ℂ} (hg : Measurable g) : Measurable (softPathAverage b v t g) :=
  (((measurable_softPathObservable b v t hg).comp
    (freeTrajectory_continuous b.particles b.side t).measurable).stronglyMeasurable.integral_prod_left').measurable

theorem norm_softPathAverage_le (b : Box) (v : BoundedRepulsion) {t : ℝ} (ht : 0 ≤ t)
    {g : Configuration b → ℂ} {C : ℝ} (hg : ∀ X, ‖g X‖ ≤ C) (X : Configuration b) :
    ‖softPathAverage b v t g X‖ ≤ C := by
  simpa only [softPathAverage, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
    norm_integral_le_of_norm_le_const (μ := coordinateWiener b.particles)
      (Eventually.of_forall (fun w ↦ norm_softPathObservable_le b v ht hg
        (freeTrajectory b.particles b.side t w X)))

theorem softPathAverage_memLp (b : Box) (v : BoundedRepulsion) {t : ℝ} (ht : 0 ≤ t)
    {g : Configuration b → ℂ} (hg : Measurable g) {C : ℝ} (hgC : ∀ X, ‖g X‖ ≤ C) :
    MemLp (softPathAverage b v t g) 2 (volume : Measure (Configuration b)) :=
  MemLp.of_bound (measurable_softPathAverage b v t hg).aestronglyMeasurable C
    (Eventually.of_forall (norm_softPathAverage_le b v ht hgC))

private theorem softPathTransition_bounded_pairing (b : Box) (v : BoundedRepulsion) {t : ℝ}
    (ht : 0 ≤ t) (f : C(Configuration b, ℂ)) {g : Configuration b → ℂ} (hg : Measurable g)
    (hgLp : MemLp g 2 (volume : Measure (Configuration b))) {C : ℝ} (hgC : ∀ X, ‖g X‖ ≤ C) :
    ⟪ContinuousMap.toLp 2 volume ℂ f, softPathTransition b v t ht (hgLp.toLp g)⟫_ℂ =
      ∫ X, conj (f X) * softPathAverage b v t g X := by
  rw [softPathTransition_pairing]
  have he : (fun ω : ConfigurationPath b.particles b.side ↦
      conj (ContinuousMap.toLp 2 volume ℂ f (ω 0)) * (softPathWeight b v t ω : ℂ) * hgLp.toLp g (ω 1)) =ᵐ[
        freePathLaw b.particles b.side t] (fun ω ↦ conj (f (ω 0)) * softPathObservable b v t g ω) := by
    filter_upwards [(freePathLaw_marginal b.particles b.side t 0).quasiMeasurePreserving.ae
      (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume f),
      (freePathLaw_marginal b.particles b.side t 1).quasiMeasurePreserving.ae hgLp.coeFn_toLp] with ω hf hg'
    rw [hf, hg', softPathObservable, mul_assoc]
  rw [integral_congr_ae he, freePathLaw]
  have hm : Measurable (fun ω : ConfigurationPath b.particles b.side ↦
      conj (f (ω 0)) * softPathObservable b v t g ω) :=
    ((f.continuous.comp (continuous_eval_const (0 : Time))).star.measurable).mul
      (measurable_softPathObservable b v t hg)
  rw [integral_map (freeTrajectory_continuous b.particles b.side t).measurable.aemeasurable
    hm.aestronglyMeasurable]
  have hzero : (fun p : CoordinatePaths b.particles × Configuration b ↦
      conj (f (freeTrajectory b.particles b.side t p.1 p.2 0)) *
        softPathObservable b v t g (freeTrajectory b.particles b.side t p.1 p.2)) =ᵐ[
      (coordinateWiener b.particles).prod volume] (fun p ↦
        conj (f p.2) * softPathObservable b v t g (freeTrajectory b.particles b.side t p.1 p.2)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (freeTrajectory_initial_ae b.particles b.side t)]
      with p hp
    rw [hp]
  rw [integral_congr_ae hzero]
  have hi : Integrable (fun p : CoordinatePaths b.particles × Configuration b ↦
      conj (f p.2) * softPathObservable b v t g (freeTrajectory b.particles b.side t p.1 p.2))
      ((coordinateWiener b.particles).prod volume) := by
    apply (integrable_const (‖f‖ * C)).mono'
    · exact (((f.continuous.comp continuous_snd).star.measurable).mul
        ((measurable_softPathObservable b v t hg).comp
          (freeTrajectory_continuous b.particles b.side t).measurable)).aestronglyMeasurable
    · exact Eventually.of_forall (fun p ↦ by
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (f.norm_coe_le_norm p.2) (norm_softPathObservable_le b v ht hgC _)
          (norm_nonneg _) (norm_nonneg _))
  rw [integral_prod_symm _ hi]
  simp_rw [integral_const_mul]
  rfl

/-- The L² operator is represented on bounded observables by the fixed-start path expectation. -/
theorem softPathTransition_bounded (b : Box) (v : BoundedRepulsion) {t : ℝ} (ht : 0 ≤ t)
    {g : Configuration b → ℂ} (hg : Measurable g)
    (hgLp : MemLp g 2 (volume : Measure (Configuration b))) {C : ℝ} (hgC : ∀ X, ‖g X‖ ≤ C) :
    softPathTransition b v t ht (hgLp.toLp g) =
      (softPathAverage_memLp b v ht hg hgC).toLp (softPathAverage b v t g) := by
  apply ext_inner_left ℂ
  intro f
  have hd := ContinuousMap.toLp_denseRange ℂ (volume : Measure (Configuration b)) ℂ
    (show (2 : ℝ≥0∞) ≠ ∞ by norm_num)
  have hc : IsClosed {f : ConfigurationL2 b |
      ⟪f, softPathTransition b v t ht (hgLp.toLp g)⟫_ℂ =
        ⟪f, (softPathAverage_memLp b v ht hg hgC).toLp (softPathAverage b v t g)⟫_ℂ} :=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  apply hc.closure_subset_iff.mpr ?_ (hd f)
  rintro _ ⟨f, rfl⟩
  change inner ℂ _ _ = inner ℂ _ _
  rw [softPathTransition_bounded_pairing b v ht f hg hgLp hgC, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume f,
    (softPathAverage_memLp b v ht hg hgC).coeFn_toLp] with X hf hX
  rw [RCLike.inner_apply, hf, hX, mul_comm]

theorem softPathAverage_add (b : Box) (v : BoundedRepulsion) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    {g : Configuration b → ℂ} (hg : Measurable g) {C : ℝ} (hgC : ∀ X, ‖g X‖ ≤ C)
    (X : Configuration b) :
    softPathAverage b v (s + t) g X = softPathAverage b v s (softPathAverage b v t g) X := by
  let u := splitTime s t hs ht
  let Φ : ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side → ℂ := fun p ↦
    (softPathWeight b v s p.1 : ℂ) * softPathObservable b v t g p.2
  let F : CoordinatePaths b.particles × CoordinatePaths b.particles → ℂ := fun p ↦
    let ω := freeTrajectory b.particles b.side s p.1 X
    Φ (ω, freeTrajectory b.particles b.side t p.2 (ω 1))
  have hΦ : Measurable Φ := by
    have hw : Measurable (fun ω : ConfigurationPath b.particles b.side ↦
        (softPathWeight b v s ω : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (measurable_softPathWeight b v s)
    exact (hw.comp measurable_fst).mul ((measurable_softPathObservable b v t hg).comp measurable_snd)
  have hm : Measurable F := hΦ.comp (split_fixedTrajectory_measurable b.particles b.side s t X)
  have hi : Integrable F ((coordinateWiener b.particles).prod (coordinateWiener b.particles)) := by
    apply (integrable_const C).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall (fun p ↦ by
      dsimp only [F, Φ]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (softPathWeight_pos b v s _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (softPathWeight_le_one b v hs.le _)).trans
        (norm_softPathObservable_le b v ht.le hgC _))
  have hsplit := coordinateSplit_preserving b.particles u
    (splitTime_pos s t hs ht) (splitTime_lt_one s t hs ht)
  calc
    _ = ∫ w, F (fun p ↦ normalizedPrefix u (w p), fun p ↦ normalizedSuffix u (w p))
        ∂coordinateWiener b.particles := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun w ↦ by
        let ω := freeTrajectory b.particles b.side (s + t) w X
        have hEnd : configurationSuffix b.particles b.side u ω 1 = ω 1 := by
          simp only [configurationSuffix, ContinuousMap.comp_apply, suffixTime_one]
        change softPathObservable b v (s + t) g ω = _
        calc
          _ = Φ (configurationPrefix b.particles b.side u ω, configurationSuffix b.particles b.side u ω) := by
            dsimp only [Φ, softPathObservable]
            rw [softPathWeight_split b v s t hs ht, Complex.ofReal_mul, hEnd, mul_assoc]
          _ = _ := congrArg Φ (split_fixedTrajectory b.particles b.side s t hs ht w X))
    _ = ∫ p, F p ∂(coordinateWiener b.particles).prod (coordinateWiener b.particles) := by
      rw [← hsplit.map_eq, integral_map hsplit.measurable.aemeasurable hm.aestronglyMeasurable]
    _ = ∫ w, ∫ w', F (w, w') ∂coordinateWiener b.particles ∂coordinateWiener b.particles :=
      integral_prod _ hi
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun w ↦ by
        dsimp only [F, Φ, softPathAverage, softPathObservable]
        rw [integral_const_mul])

/-- Positive-time semigroup law for the soft Feynman–Kac operator. -/
theorem softPathTransition_add (b : Box) (v : BoundedRepulsion) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    softPathTransition b v (s + t) (add_nonneg hs.le ht.le) =
      (softPathTransition b v s hs.le).comp (softPathTransition b v t ht.le) := by
  have hd := ContinuousMap.toLp_denseRange ℂ (volume : Measure (Configuration b)) ℂ
    (show (2 : ℝ≥0∞) ≠ ∞ by norm_num)
  apply ContinuousLinearMap.ext
  intro g
  have hc : IsClosed {g : ConfigurationL2 b |
      softPathTransition b v (s + t) (add_nonneg hs.le ht.le) g =
        softPathTransition b v s hs.le (softPathTransition b v t ht.le g)} :=
    isClosed_eq (ContinuousLinearMap.continuous _)
      ((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _))
  apply hc.closure_subset_iff.mpr ?_ (hd g)
  rintro _ ⟨g, rfl⟩
  have hgLp : MemLp (fun X ↦ g X) 2 (volume : Measure (Configuration b)) :=
    MemLp.of_bound g.continuous.measurable.aestronglyMeasurable ‖g‖ (Eventually.of_forall g.norm_coe_le_norm)
  have hge : ContinuousMap.toLp 2 volume ℂ g = hgLp.toLp g := by
    apply Lp.ext
    exact (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume g).trans hgLp.coeFn_toLp.symm
  change softPathTransition b v (s + t) (add_nonneg hs.le ht.le) (ContinuousMap.toLp 2 volume ℂ g) =
    softPathTransition b v s hs.le (softPathTransition b v t ht.le (ContinuousMap.toLp 2 volume ℂ g))
  rw [hge, softPathTransition_bounded b v (add_nonneg hs.le ht.le) g.continuous.measurable hgLp
      g.norm_coe_le_norm,
    softPathTransition_bounded b v ht.le g.continuous.measurable hgLp g.norm_coe_le_norm,
    softPathTransition_bounded b v hs.le (measurable_softPathAverage b v t g.continuous.measurable)
      (softPathAverage_memLp b v ht.le g.continuous.measurable g.norm_coe_le_norm)
      (norm_softPathAverage_le b v ht.le g.norm_coe_le_norm)]
  apply MemLp.toLp_congr
  exact Eventually.of_forall (softPathAverage_add b v s t hs ht g.continuous.measurable g.norm_coe_le_norm)

end
end BoseEinstein
