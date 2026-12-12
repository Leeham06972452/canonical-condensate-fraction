import BoseEinstein.SingletonFreeLaw
import BoseEinstein.SingletonPeriodizedIntegral

/-!
# Uniform bounds on the free singleton insertion mass

The inserted trajectory has a Haar position marginal at every time.
Its cross-action average is therefore proportional to the bath density
and the Euclidean integral of the repulsion.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

theorem measurable_singletonCrossWeight_at (b : Box) (w : BoundedRepulsion) (t : ℝ)
    (p : CanonicalLoopSample b) : Measurable (singletonCrossWeight b w t p) :=
  Measurable.of_uncurry_left (f := singletonCrossWeight b w t) (measurable_singletonCrossWeight b w t) (x := p)

private theorem measurable_singletonCrossAction_at (b : Box) (w : BoundedRepulsion) (t : ℝ)
    (p : CanonicalLoopSample b) : Measurable (singletonCrossAction b w t p) :=
  Measurable.of_uncurry_left (f := singletonCrossAction b w t) (measurable_singletonCrossAction b w t) (x := p)

/-- Total free insertion mass of a singleton against a fixed bath sample. -/
def singletonInsertionMass (b : Box) (w : BoundedRepulsion) (t : ℝ)
    (p : CanonicalLoopSample b) : ℝ :=
  ∫ η, Real.exp (-singletonCrossAction b w t p η) ∂freeSingletonLoopMeasure b t

theorem measurable_singletonInsertionMass (b : Box) (w : BoundedRepulsion) (t : ℝ) :
    Measurable (singletonInsertionMass b w t) := by
  have h := (measurable_singletonCrossAction b w t).neg.exp
  exact (h.stronglyMeasurable.integral_prod_right' (ν := freeSingletonLoopMeasure b t)).measurable

theorem integrable_singletonCrossWeight_real (b : Box) (w : BoundedRepulsion) {t : ℝ} (ht : 0 < t)
    (p : CanonicalLoopSample b) :
    Integrable (fun η ↦ Real.exp (-singletonCrossAction b w t p η)) (freeSingletonLoopMeasure b t) := by
  let ηMeasure := freeSingletonLoopMeasure b t
  let _ := freeSingletonLoopMeasure_isFinite b ht
  have hm : Measurable (singletonCrossAction b w t p) := measurable_singletonCrossAction_at b w t p
  have h₁ : Integrable (fun _ : LoopPathSample (b.withParticles 1) ↦ (1 : ℝ)) ηMeasure := integrable_const _
  refine h₁.mono' hm.neg.exp.aestronglyMeasurable (Filter.Eventually.of_forall (fun η ↦ ?_))
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (singletonCrossAction_nonneg b w ht.le p η))

theorem ofReal_singletonInsertionMass (b : Box) (w : BoundedRepulsion) {t : ℝ} (ht : 0 < t)
    (p : CanonicalLoopSample b) :
    ENNReal.ofReal (singletonInsertionMass b w t p) =
      ∫⁻ η, singletonCrossWeight b w t p η ∂freeSingletonLoopMeasure b t :=
  ofReal_integral_eq_lintegral_ofReal (integrable_singletonCrossWeight_real b w ht p)
    (Filter.Eventually.of_forall (fun η ↦ Real.exp_nonneg (-singletonCrossAction b w t p η)))

theorem singletonInsertionMass_le_freeMass (b : Box) (w : BoundedRepulsion) {t : ℝ} (ht : 0 < t)
    (p : CanonicalLoopSample b) :
    singletonInsertionMass b w t p ≤ (freeSingletonLoopMeasure b t univ).toReal := by
  let _ := freeSingletonLoopMeasure_isFinite b ht
  calc
    _ ≤ ∫ _η, (1 : ℝ) ∂freeSingletonLoopMeasure b t :=
      integral_mono (integrable_singletonCrossWeight_real b w ht p) (integrable_const 1)
        (fun η ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr (singletonCrossAction_nonneg b w ht.le p η)))
    _ = _ := by rw [integral_const, measureReal_def, smul_eq_mul, mul_one]

private theorem lintegral_periodize_sub_le (L : SideLength) (w : BoundedRepulsion) (x : Torus L) :
    (∫⁻ y : Torus L, ENNReal.ofReal (w.periodize L (x - y))) ≤ ENNReal.ofReal w.integralValue := by
  calc
    _ = ∫⁻ y : Torus L, ENNReal.ofReal (w.periodize L (y + -x)) := by
      apply lintegral_congr
      intro y
      rw [← sub_eq_add_neg, ← neg_sub, w.periodize_neg]
    _ = ∫⁻ z : Torus L, ENNReal.ofReal (w.periodize L z) :=
      (measurePreserving_torus_translate_singleton L (-x)).lintegral_comp
        (w.measurable_periodize L).ennreal_ofReal
    _ ≤ _ := w.lintegral_periodize_le L

private theorem lintegral_singletonPairEnergy_le (b : Box) (w : BoundedRepulsion) (t : ℝ)
    (second : Bool) (u : Time) (X : Configuration b) :
    (∫⁻ η, ENNReal.ofReal (singletonPairEnergy b w X (singletonBranchPosition b t second u η))
      ∂freeSingletonLoopMeasure b t) ≤
      (freeSingletonLoopMeasure b t univ / ENNReal.ofReal b.volume) *
        ENNReal.ofReal ((b.particles : ℝ) * w.integralValue) := by
  let F (i : Fin b.particles) (y : Torus b.side) := ENNReal.ofReal (w.periodize b.side (X i - y))
  let Q := freeSingletonLoopMeasure b t univ / ENNReal.ofReal b.volume
  have hF (i : Fin b.particles) : Measurable (F i) :=
    ((w.measurable_periodize b.side).comp (measurable_const.sub measurable_id)).ennreal_ofReal
  have h (y : Torus b.side) :
      ENNReal.ofReal (singletonPairEnergy b w X y) = ∑ i, F i y :=
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ w.periodize_nonneg _ _)
  simp_rw [h]
  have hFM (i : Fin b.particles) :
      Measurable (fun η ↦ F i (singletonBranchPosition b t second u η)) :=
    (hF i).comp (measurable_singletonBranchPosition b t second u)
  calc
    _ = ∑ i : Fin b.particles, ∫⁻ η, F i (singletonBranchPosition b t second u η)
        ∂freeSingletonLoopMeasure b t :=
      lintegral_finsetSum _ (fun i _ ↦ hFM i)
    _ ≤ ∑ _i : Fin b.particles, Q * ENNReal.ofReal w.integralValue := by
      apply Finset.sum_le_sum
      intro i _
      rw [lintegral_freeSingletonLoopMeasure_position b t second u (hF i)]
      have hI := lintegral_periodize_sub_le b.side w (X i)
      gcongr
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

private def singletonSelectedBranch (b : Box) (t : ℝ) (second : Bool)
    (η : LoopPathSample (b.withParticles 1)) : ConfigurationPath 1 b.side :=
  if second then (singletonInsertedBranches b t η).2 else (singletonInsertedBranches b t η).1

private theorem measurable_singletonSelectedBranch (b : Box) (t : ℝ) (second : Bool) :
    Measurable (singletonSelectedBranch b t second) := by
  cases second
  · exact (measurable_singletonInsertedBranches b t).fst
  · exact (measurable_singletonInsertedBranches b t).snd

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
private theorem integral_singletonBranchMeanEnergy_le (b : Box) (w : BoundedRepulsion)
    {t : ℝ} (ht : 0 < t) (second : Bool) (ω : ConfigurationPath b.particles b.side) :
    (∫ η, singletonBranchMeanEnergy b w ω (singletonSelectedBranch b t second η)
      ∂freeSingletonLoopMeasure b t) ≤
      (freeSingletonLoopMeasure b t univ).toReal / b.volume * ((b.particles : ℝ) * w.integralValue) := by
  let Y := LoopPathSample (b.withParticles 1)
  let μ := freeSingletonLoopMeasure b t
  let F (p : Y × Time) := singletonPairEnergy b w (ω p.2) (singletonBranchPosition b t second p.2 p.1)
  have hEv : Continuous (fun q : ConfigurationPath 1 b.side × Time ↦ q.1 q.2 0) :=
    (continuous_apply (0 : Fin 1)).comp (continuous_fst.eval continuous_snd)
  have hY : Measurable (fun p : Y × Time ↦ singletonBranchPosition b t second p.2 p.1) :=
    hEv.measurable.comp (((measurable_singletonSelectedBranch b t second).comp measurable_fst).prodMk measurable_snd)
  let G (p : Configuration b × Torus b.side) := singletonPairEnergy b w p.1 p.2
  let E (p : Y × Time) : Configuration b × Torus b.side :=
    (ω p.2, singletonBranchPosition b t second p.2 p.1)
  have hG : Measurable G := measurable_singletonPairEnergy b w
  have hE : Measurable E := (ω.continuous.measurable.comp measurable_snd).prodMk hY
  have hF : Measurable F := by
    change Measurable (G ∘ E)
    exact hG.comp hE
  let _ := freeSingletonLoopMeasure_isFinite b ht
  let V := (volume : Measure Time)
  have hFin : μ univ ≠ ∞ := measure_ne_top _ _
  obtain ⟨C, _, hC⟩ := w.periodize_bounded b.side
  have hN (p : Y × Time) : ‖F p‖ ≤ b.particles * C := by
    rw [Real.norm_of_nonneg (singletonPairEnergy_nonneg b w _ _)]
    exact singletonPairEnergy_le b w hC _ _
  have hIf : Integrable F (μ.prod V) :=
    (integrable_const ((b.particles : ℝ) * C)).mono' hF.aestronglyMeasurable (Filter.Eventually.of_forall hN)
  have hI (u : Time) : Integrable (fun η : Y ↦ F (η, u)) μ :=
    (integrable_const ((b.particles : ℝ) * C)).mono'
      (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun η ↦ hN (η, u)))
  let a := (μ univ).toReal / b.volume
  have ha : 0 ≤ a := div_nonneg ENNReal.toReal_nonneg b.volume_pos.le
  have hJ : 0 ≤ (b.particles : ℝ) * w.integralValue :=
    mul_nonneg (Nat.cast_nonneg _) w.integralValue_nonneg
  have hCoef : ENNReal.ofReal a = μ univ / ENNReal.ofReal b.volume := by
    change ENNReal.ofReal ((μ univ).toReal / b.volume) = _
    rw [ENNReal.ofReal_div_of_pos b.volume_pos, ENNReal.ofReal_toReal hFin]
  have hBound (u : Time) : (∫ η : Y, F (η, u) ∂μ) ≤ a * ((b.particles : ℝ) * w.integralValue) := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha hJ)).mp
    rw [ofReal_integral_eq_lintegral_ofReal (hI u) (Filter.Eventually.of_forall (fun η ↦
      singletonPairEnergy_nonneg b w _ _)), ENNReal.ofReal_mul ha, hCoef]
    exact lintegral_singletonPairEnergy_le b w t second u (ω u)
  change (∫ η, ∫ u, F (η, u) ∂V ∂μ) ≤ _
  rw [integral_integral_swap hIf]
  have hIm : Integrable (fun u ↦ ∫ η, F (η, u) ∂μ) V :=
    hIf.integral_prod_right
  calc
    _ ≤ ∫ _u : Time, a * ((b.particles : ℝ) * w.integralValue) :=
      integral_mono hIm (integrable_const _) hBound
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

private theorem singletonBranchMeanEnergy_le (b : Box) (w : BoundedRepulsion) {C : ℝ}
    (hC : ∀ x, w.periodize b.side x ≤ C) (ω : ConfigurationPath b.particles b.side)
    (η : ConfigurationPath 1 b.side) :
    singletonBranchMeanEnergy b w ω η ≤ (b.particles : ℝ) * C := by
  calc
    _ ≤ ∫ _u : Time, (b.particles : ℝ) * C :=
      integral_mono (integrable_singletonBranchEnergy b w ω η) (integrable_const _)
        (fun _ ↦ singletonPairEnergy_le b w hC _ _)
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

private theorem integrable_singletonBranchMeanEnergy (b : Box) (w : BoundedRepulsion)
    {t : ℝ} (ht : 0 < t) (second : Bool) (ω : ConfigurationPath b.particles b.side) :
    Integrable (fun η ↦ singletonBranchMeanEnergy b w ω (singletonSelectedBranch b t second η))
      (freeSingletonLoopMeasure b t) := by
  let _ := freeSingletonLoopMeasure_isFinite b ht
  obtain ⟨C, _, hC⟩ := w.periodize_bounded b.side
  have hM : Measurable (singletonBranchMeanEnergy b w ω) :=
    Measurable.of_uncurry_left (f := singletonBranchMeanEnergy b w)
      (measurable_singletonBranchMeanEnergy b w) (x := ω)
  have hm := hM.comp (measurable_singletonSelectedBranch b t second)
  refine (integrable_const ((b.particles : ℝ) * C)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun η ↦ ?_))
  rw [Real.norm_of_nonneg (singletonBranchMeanEnergy_nonneg b w _ _)]
  exact singletonBranchMeanEnergy_le b w hC ω (singletonSelectedBranch b t second η)

theorem integrable_singletonCrossAction (b : Box) (w : BoundedRepulsion) {t : ℝ} (ht : 0 < t)
    (p : CanonicalLoopSample b) :
    Integrable (singletonCrossAction b w t p) (freeSingletonLoopMeasure b t) :=
  ((integrable_singletonBranchMeanEnergy b w ht false (singletonBathBranches b t p).1).const_mul t).add
    ((integrable_singletonBranchMeanEnergy b w ht true (singletonBathBranches b t p).2).const_mul t)

theorem integral_singletonCrossAction_le (b : Box) (w : BoundedRepulsion)
    {t : ℝ} (ht : 0 < t) (p : CanonicalLoopSample b) :
    (∫ η, singletonCrossAction b w t p η ∂freeSingletonLoopMeasure b t) ≤
      (freeSingletonLoopMeasure b t univ).toReal *
        (2 * t * (b.particles : ℝ) * w.integralValue / b.volume) := by
  let Y := LoopPathSample (b.withParticles 1)
  let μ := freeSingletonLoopMeasure b t
  let f (η : Y) := singletonBranchMeanEnergy b w (singletonBathBranches b t p).1
    (singletonSelectedBranch b t false η)
  let g (η : Y) := singletonBranchMeanEnergy b w (singletonBathBranches b t p).2
    (singletonSelectedBranch b t true η)
  have hf : Integrable f μ := integrable_singletonBranchMeanEnergy b w ht false _
  have hg : Integrable g μ := integrable_singletonBranchMeanEnergy b w ht true _
  let U := (μ univ).toReal / b.volume * ((b.particles : ℝ) * w.integralValue)
  have hL : (∫ η, f η ∂μ) ≤ U := integral_singletonBranchMeanEnergy_le b w ht false _
  have hR : (∫ η, g η ∂μ) ≤ U := integral_singletonBranchMeanEnergy_le b w ht true _
  change (∫ η, t * f η + t * g η ∂μ) ≤ _
  rw [integral_add (hf.const_mul t) (hg.const_mul t), integral_const_mul, integral_const_mul]
  calc
    _ ≤ t * U + t * U :=
      add_le_add (mul_le_mul_of_nonneg_left hL ht.le) (mul_le_mul_of_nonneg_left hR ht.le)
    _ = _ := by dsimp only [U, μ]; ring

/-- Jensen's lower bound on the singleton insertion mass. -/
theorem singletonInsertionMass_ge_freeMass_mul_exp (b : Box) (w : BoundedRepulsion)
    {t : ℝ} (ht : 0 < t) (p : CanonicalLoopSample b) :
    (freeSingletonLoopMeasure b t univ).toReal *
      Real.exp (-(2 * t * (b.particles : ℝ) * w.integralValue / b.volume)) ≤
        singletonInsertionMass b w t p := by
  let Y := LoopPathSample (b.withParticles 1)
  let μ := freeSingletonLoopMeasure b t
  let a := 2 * t * (b.particles : ℝ) * w.integralValue / b.volume
  let F := singletonCrossAction b w t p
  let _ := freeSingletonLoopMeasure_isFinite b ht
  have hIf : Integrable F μ := integrable_singletonCrossAction b w ht p
  have hIe : Integrable (fun η ↦ Real.exp (-F η)) μ := integrable_singletonCrossWeight_real b w ht p
  have hI : Integrable (fun η ↦ Real.exp (-a) * ((1 + a) - F η)) μ :=
    ((integrable_const (1 + a)).sub hIf).const_mul _
  have hA : (∫ η, F η ∂μ) ≤ (μ univ).toReal * a := integral_singletonCrossAction_le b w ht p
  calc
    _ ≤ ∫ η, Real.exp (-a) * ((1 + a) - F η) ∂μ := by
      rw [integral_const_mul, integral_sub (integrable_const _) hIf, integral_const, measureReal_def, smul_eq_mul]
      have h : (μ univ).toReal ≤ (μ univ).toReal * (1 + a) - (∫ η, F η ∂μ) := by linarith
      change (μ univ).toReal * Real.exp (-a) ≤ _
      rw [mul_comm (μ univ).toReal (Real.exp (-a))]
      exact mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-a))
    _ ≤ _ := integral_mono hI hIe (fun η ↦ by
      rw [show -F η = -a + (a - F η) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (a - F η)]) (Real.exp_nonneg _))

theorem singletonInsertionMass_pos (b : Box) (w : BoundedRepulsion) {t : ℝ} (ht : 0 < t)
    (p : CanonicalLoopSample b) : 0 < singletonInsertionMass b w t p := by
  let _ := freeSingletonLoopMeasure_isFinite b ht
  have hQ := ENNReal.toReal_pos (freeSingletonLoopMeasure_univ_pos b ht).ne' (measure_ne_top _ _)
  exact (mul_pos hQ (Real.exp_pos _)).trans_le (singletonInsertionMass_ge_freeMass_mul_exp b w ht p)

theorem exists_singletonInsertionMass_bounds (w : BoundedRepulsion) {t D : ℝ}
    (ht : 0 < t) (_hD : 0 ≤ D) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ b : Box, 1 ≤ b.side.val → (b.particles : ℝ) ≤ D * b.volume → ∀ p : CanonicalLoopSample b,
        c * b.volume ≤ singletonInsertionMass b w t p ∧ singletonInsertionMass b w t p ≤ C * b.volume := by
  obtain ⟨C, hC, hUpper⟩ := exists_freeSingletonLoopMeasure_univ_upper ht
  let c := (Real.sqrt (4 * Real.pi * (t + t)))⁻¹ ^ 3 * Real.exp (-(2 * t * D * w.integralValue))
  have hc : 0 < c := by positivity
  refine ⟨c, C, hc, hC, fun b hL hρ p ↦ ⟨?_, (singletonInsertionMass_le_freeMass b w ht p).trans (hUpper b hL)⟩⟩
  let _ := freeSingletonLoopMeasure_isFinite b ht
  have hQ := ENNReal.toReal_mono (measure_ne_top _ _) (freeSingletonLoopMeasure_univ_lower b ht)
  rw [ENNReal.toReal_ofReal (mul_nonneg b.volume_pos.le
    (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _))] at hQ
  have hn : (b.particles : ℝ) / b.volume ≤ D := (div_le_iff₀ b.volume_pos).mpr hρ
  have hA : 2 * t * (b.particles : ℝ) * w.integralValue / b.volume ≤ 2 * t * D * w.integralValue := by
    calc
      _ = (2 * t * w.integralValue) * ((b.particles : ℝ) / b.volume) := by ring
      _ ≤ (2 * t * w.integralValue) * D := mul_le_mul_of_nonneg_left hn
        (mul_nonneg (by positivity) w.integralValue_nonneg)
      _ = _ := by ring
  calc
    c * b.volume = (b.volume * (Real.sqrt (4 * Real.pi * (t + t)))⁻¹ ^ 3) *
      Real.exp (-(2 * t * D * w.integralValue)) := by dsimp only [c]; ring
    _ ≤ (freeSingletonLoopMeasure b t univ).toReal *
      Real.exp (-(2 * t * (b.particles : ℝ) * w.integralValue / b.volume)) :=
      mul_le_mul hQ (Real.exp_le_exp.mpr (neg_le_neg hA)) (Real.exp_nonneg _) ENNReal.toReal_nonneg
    _ ≤ _ := singletonInsertionMass_ge_freeMass_mul_exp b w ht p

end
end BoseEinstein
