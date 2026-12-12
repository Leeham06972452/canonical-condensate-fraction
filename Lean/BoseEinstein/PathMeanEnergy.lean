import BoseEinstein.PathEvaluation
import BoseEinstein.SoftPathControl

/-!
# The short-time limit of the averaged interaction

In the fixed Wiener sample space the time-averaged interaction converges
to the pair energy of the initial configuration in L². Jensen's
inequality reduces the estimate to strong continuity at a uniform time.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology

noncomputable section

/-- Mean pair energy along the path determined by the initial position and noise. -/
def sampleMeanEnergy (b : Box) (v : BoundedRepulsion) (t : ℝ) (p : WienerSample b) : ℝ :=
  softPathMeanEnergy b v (freeTrajectory b.particles b.side t p.1 p.2)

private theorem measurable_samplePairEnergy (b : Box) (v : BoundedRepulsion) (t : ℝ) :
    Measurable (fun p : Time × WienerSample b ↦
      (Interaction.bounded v).pairEnergy b (samplePosition b t p.1 p.2)) :=
  ((Interaction.bounded v).measurable_pairEnergy b).comp (sampledTimePosition_preserving b t).measurable

theorem measurable_sampleMeanEnergy (b : Box) (v : BoundedRepulsion) (t : ℝ) :
    Measurable (sampleMeanEnergy b v t) :=
  (measurable_samplePairEnergy b v t).stronglyMeasurable.integral_prod_left'.measurable

theorem sampleMeanEnergy_nonneg (b : Box) (v : BoundedRepulsion) (t : ℝ) (p : WienerSample b) :
    0 ≤ sampleMeanEnergy b v t p :=
  softPathMeanEnergy_nonneg b v _

theorem sampleMeanEnergy_le (b : Box) (v : BoundedRepulsion) (t : ℝ) {C : ℝ}
    (hC : ∀ X, (Interaction.bounded v).pairEnergy b X ≤ C) (p : WienerSample b) :
    sampleMeanEnergy b v t p ≤ C :=
  softPathMeanEnergy_le b v hC _

set_option maxHeartbeats 550000 in
theorem tendsto_integral_sampleMeanEnergy_sub_sq (b : Box) (v : BoundedRepulsion) :
    Tendsto (fun t ↦ ∫ p : WienerSample b,
      (sampleMeanEnergy b v t p - (Interaction.bounded v).pairEnergy b p.2) ^ 2
        ∂wienerSampleMeasure b) (𝓝 0) (𝓝 0) := by
  let μ := wienerSampleMeasure b
  let V := (Interaction.bounded v).pairEnergy b
  obtain ⟨C, hC, hV⟩ := (Interaction.bounded v).pairEnergy_bounded b
  have hVnonneg (X : Configuration b) : 0 ≤ V X := (Interaction.bounded v).pairEnergy_nonneg b X
  have hVnorm (X : Configuration b) : ‖V X‖ ≤ C := by
    rw [Real.norm_of_nonneg (hVnonneg X)]
    exact hV X
  have hVm : Measurable V := (Interaction.bounded v).measurable_pairEnergy b
  let F (t : ℝ) (q : Time × WienerSample b) := V (samplePosition b t q.1 q.2)
  let D (t : ℝ) (q : Time × WienerSample b) := F t q - V q.2.2
  have hFm (t : ℝ) : Measurable (F t) := measurable_samplePairEnergy b v t
  have hDm (t : ℝ) : Measurable (D t) := (hFm t).sub (hVm.comp measurable_snd.snd)
  have hDb (t : ℝ) (q : Time × WienerSample b) : ‖D t q‖ ≤ 2 * C := by
    calc
      _ ≤ ‖V (samplePosition b t q.1 q.2)‖ + ‖V q.2.2‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hVnorm _) (hVnorm _)
      _ = _ := (two_mul _).symm
  have hDsq (t : ℝ) (q : Time × WienerSample b) : ‖D t q ^ 2‖ ≤ (2 * C) ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hDb t q) _
  have hIG (t : ℝ) : Integrable (fun q ↦ D t q ^ 2) (sampledTimeMeasure b) :=
    (integrable_const ((2 * C) ^ 2)).mono' ((hDm t).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall (hDsq t))
  have hJensen (t : ℝ) (p : WienerSample b) :
      (sampleMeanEnergy b v t p - V p.2) ^ 2 ≤ ∫ u : Time, D t (u, p) ^ 2 := by
    have hp : Measurable (fun u : Time ↦ (u, p)) := measurable_id.prodMk measurable_const
    have hi : Integrable (fun u : Time ↦ D t (u, p)) :=
      (integrable_const (2 * C)).mono' ((hDm t).comp hp).aestronglyMeasurable
        (Eventually.of_forall (fun u ↦ hDb t (u, p)))
    have hi2 : Integrable (fun u : Time ↦ D t (u, p) ^ 2) :=
      (integrable_const ((2 * C) ^ 2)).mono' (((hDm t).comp hp).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall (fun u ↦ hDsq t (u, p)))
    have hv : Integrable (fun u : Time ↦ F t (u, p)) :=
      (integrable_const C).mono' ((hFm t).comp hp).aestronglyMeasurable
        (Eventually.of_forall (fun u ↦ hVnorm (samplePosition b t u p)))
    have he : (∫ u : Time, D t (u, p)) = sampleMeanEnergy b v t p - V p.2 := by
      change (∫ u : Time, F t (u, p) - V p.2) = _
      rw [integral_sub hv (integrable_const _), integral_const]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      rfl
    rw [← he]
    have hconvex : ConvexOn ℝ univ (fun x : ℝ ↦ x ^ 2) := Even.convexOn_pow even_two
    exact hconvex.map_integral_le (continuous_pow 2).continuousOn isClosed_univ
      (Eventually.of_forall (fun _ ↦ mem_univ _)) hi hi2
  have hcompare (t : ℝ) : (∫ p : WienerSample b, (sampleMeanEnergy b v t p - V p.2) ^ 2 ∂μ) ≤
      ∫ q, D t q ^ 2 ∂sampledTimeMeasure b := by
    rw [integral_prod_symm _ (hIG t)]
    have hm : Measurable (fun p : WienerSample b ↦ (sampleMeanEnergy b v t p - V p.2) ^ 2) :=
      ((measurable_sampleMeanEnergy b v t).sub (hVm.comp measurable_snd)).pow_const 2
    have hf : Integrable (fun p : WienerSample b ↦ (sampleMeanEnergy b v t p - V p.2) ^ 2) μ := by
      apply (integrable_const ((2 * C) ^ 2)).mono' hm.aestronglyMeasurable
      exact Eventually.of_forall (fun p ↦ by
        rw [norm_pow]
        apply pow_le_pow_left₀ (norm_nonneg _)
        calc
          _ ≤ ‖sampleMeanEnergy b v t p‖ + ‖V p.2‖ := norm_sub_le _ _
          _ ≤ C + C := add_le_add (by
            rw [Real.norm_of_nonneg (sampleMeanEnergy_nonneg b v t p)]
            exact sampleMeanEnergy_le b v t hV p) (hVnorm p.2)
          _ = _ := (two_mul _).symm)
    exact integral_mono hf (hIG t).integral_prod_right (hJensen t)
  have hVlp : MemLp (fun X ↦ (V X : ℂ)) 2 (volume : Measure (Configuration b)) :=
    MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hVm).aestronglyMeasurable C
      (Eventually.of_forall (fun X ↦ by simpa only [Complex.norm_real] using hVnorm X))
  let f := hVlp.toLp (fun X ↦ (V X : ℂ))
  have hrep (t : ℝ) : sampledTimePull b t f =ᵐ[sampledTimeMeasure b] fun q ↦ (F t q : ℂ) :=
    (sampledTimePull_ae b t f).trans ((sampledTimePosition_preserving b t).quasiMeasurePreserving.ae
      hVlp.coeFn_toLp)
  have hsq (t : ℝ) : (∫ q, D t q ^ 2 ∂sampledTimeMeasure b) =
      ‖sampledTimePull b t f - sampledTimePull b 0 f‖ ^ 2 := by
    rw [OAI.IndicatorStrong.norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (sampledTimePull b t f) (sampledTimePull b 0 f), hrep t, hrep 0]
      with q hq ht hzero
    rw [hq, Pi.sub_apply, ht, hzero, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [D, F, samplePosition_zero_time]
  have hlim : Tendsto (fun t ↦ ∫ q, D t q ^ 2 ∂sampledTimeMeasure b) (𝓝 0) (𝓝 0) := by
    simp_rw [hsq]
    have hc : Continuous (fun t ↦ ‖sampledTimePull b t f - sampledTimePull b 0 f‖ ^ 2) :=
      ((continuous_sampledTimePull b f).sub continuous_const).norm.pow 2
    have ht := hc.continuousAt (x := (0 : ℝ))
    simpa only [ContinuousAt, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _)) hcompare

end
end BoseEinstein
