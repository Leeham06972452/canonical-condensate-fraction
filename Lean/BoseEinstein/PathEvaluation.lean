import BoseEinstein.FreePathHeat
import OAI.Analysis.HardSphere.Geometry.NormSqIntegral

/-!
# Strong continuity of Brownian evaluation

Use one measure on the starting configurations and the coordinate
Wiener paths for all physical times. Evaluating at a fixed normalized
time or at an independent uniform time preserves configuration volume.
The resulting isometric pullbacks are strongly continuous.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology

noncomputable section

abbrev WienerSample (b : Box) := CoordinatePaths b.particles × Configuration b

abbrev wienerSampleMeasure (b : Box) : Measure (WienerSample b) :=
  (coordinateWiener b.particles).prod volume

abbrev WienerSampleL2 (b : Box) := Lp ℂ 2 (wienerSampleMeasure b)

/-- Position at a normalized time in a fixed sample of Brownian noise. -/
def samplePosition (b : Box) (t : ℝ) (u : Time) (p : WienerSample b) : Configuration b :=
  freeTrajectory b.particles b.side t p.1 p.2 u

@[simp] theorem samplePosition_zero_time (b : Box) (u : Time) (p : WienerSample b) :
    samplePosition b 0 u p = p.2 := by
  ext i j
  simp [samplePosition, freeTrajectory]

private theorem continuous_samplePosition_time (b : Box) (u : Time) (p : WienerSample b) :
    Continuous (fun t ↦ samplePosition b t u p) := by
  change Continuous (fun t : ℝ ↦ fun i j ↦
    p.2 i j + ((Real.sqrt (2 * t) * p.1 (i, j) u : ℝ) : AddCircle b.side.val))
  fun_prop

theorem samplePosition_preserving (b : Box) (t : ℝ) (u : Time) :
    MeasurePreserving (samplePosition b t u) (wienerSampleMeasure b) volume :=
  freeTrajectory_marginal b.particles b.side t u

theorem samplePosition_initial_ae (b : Box) (t : ℝ) :
    samplePosition b t 0 =ᵐ[wienerSampleMeasure b] Prod.snd := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (freeTrajectory_initial_ae b.particles b.side t)]
    with p hp
  exact hp p.2

/-- Pull a configuration wavefunction back to the fixed sample space. -/
def samplePull (b : Box) (t : ℝ) (u : Time) : ConfigurationL2 b →ₗᵢ[ℂ] WienerSampleL2 b :=
  Lp.compMeasurePreservingₗᵢ ℂ (samplePosition b t u) (samplePosition_preserving b t u)

theorem samplePull_ae (b : Box) (t : ℝ) (u : Time) (f : ConfigurationL2 b) :
    samplePull b t u f =ᵐ[wienerSampleMeasure b] fun p ↦ f (samplePosition b t u p) :=
  Lp.coeFn_compMeasurePreserving f (samplePosition_preserving b t u)

abbrev sampledTimeMeasure (b : Box) : Measure (Time × WienerSample b) :=
  (volume : Measure Time).prod (wienerSampleMeasure b)

theorem sampledTimePosition_preserving (b : Box) (t : ℝ) :
    MeasurePreserving (fun p : Time × WienerSample b ↦ samplePosition b t p.1 p.2)
      (sampledTimeMeasure b) volume := by
  have hcont : Continuous (fun p : Time × WienerSample b ↦ samplePosition b t p.1 p.2) :=
    ((freeTrajectory_continuous b.particles b.side t).comp continuous_snd).eval continuous_fst
  have hprod := (MeasurePreserving.id (volume : Measure Time)).skew_product
    (g := fun u ↦ samplePosition b t u) hcont.measurable
    (Eventually.of_forall (fun u ↦ (samplePosition_preserving b t u).map_eq))
  exact measurePreserving_snd.comp hprod

/-- Pull a wavefunction back after adjoining an independent uniform time. -/
def sampledTimePull (b : Box) (t : ℝ) : ConfigurationL2 b →ₗᵢ[ℂ] Lp ℂ 2 (sampledTimeMeasure b) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (sampledTimePosition_preserving b t)

theorem sampledTimePull_ae (b : Box) (t : ℝ) (f : ConfigurationL2 b) :
    sampledTimePull b t f =ᵐ[sampledTimeMeasure b]
      fun p ↦ f (samplePosition b t p.1 p.2) :=
  Lp.coeFn_compMeasurePreserving f (sampledTimePosition_preserving b t)

set_option maxHeartbeats 450000 in
private theorem continuous_pullback (b : Box) {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (F : ℝ → α → Configuration b)
    (hF : ∀ t, MeasurePreserving (F t) μ volume) (hc : ∀ p, Continuous (fun t ↦ F t p))
    (f : ConfigurationL2 b) :
    Continuous (fun t ↦ Lp.compMeasurePreservingₗᵢ ℂ (F t) (hF t) f) := by
  let J : ℝ → ConfigurationL2 b →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    fun t ↦ Lp.compMeasurePreservingₗᵢ ℂ (F t) (hF t)
  change Continuous (fun t ↦ J t f)
  apply continuous_iff_continuousAt.mpr
  intro t₀
  have hcont (g : C(Configuration b, ℂ)) :
      Tendsto (fun t ↦ J t (ContinuousMap.toLp 2 volume ℂ g)) (𝓝 t₀)
        (𝓝 (J t₀ (ContinuousMap.toLp 2 volume ℂ g))) := by
    let G := ContinuousMap.toLp 2 volume ℂ g
    let err (t : ℝ) (p : α) := ‖g (F t p) - g (F t₀ p)‖ ^ 2
    have hrep (t : ℝ) : J t G =ᵐ[μ] fun p ↦ g (F t p) :=
      (Lp.coeFn_compMeasurePreserving G (hF t)).trans
        ((hF t).quasiMeasurePreserving.ae (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume g))
    have hnorm (t : ℝ) : ‖J t G - J t₀ G‖ ^ 2 = ∫ p, err t p ∂μ := by
      rw [OAI.IndicatorStrong.norm_sq_integral]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (J t G) (J t₀ G), hrep t, hrep t₀] with p hp ht ht₀
      rw [hp, Pi.sub_apply, ht, ht₀]
    have hint : Tendsto (fun t ↦ ∫ p, err t p ∂μ) (𝓝 t₀) (𝓝 0) := by
      have hdom := tendsto_integral_filter_of_dominated_convergence (f := fun _ : α ↦ (0 : ℝ))
        (F := err) (l := 𝓝 t₀) (fun _ ↦ (2 * ‖g‖) ^ 2)
        (Eventually.of_forall (fun t ↦
          (((g.continuous.measurable.comp (hF t).measurable).sub
            (g.continuous.measurable.comp (hF t₀).measurable)).norm.pow_const 2).aestronglyMeasurable))
        (Eventually.of_forall (fun t ↦ Eventually.of_forall (fun p ↦ by
          rw [show ‖err t p‖ = err t p by exact Real.norm_of_nonneg (sq_nonneg _)]
          apply pow_le_pow_left₀ (norm_nonneg _)
          calc
            _ ≤ ‖g (F t p)‖ + ‖g (F t₀ p)‖ := norm_sub_le _ _
            _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)
            _ = _ := (two_mul _).symm))) (integrable_const (μ := μ) ((2 * ‖g‖) ^ 2))
        (Eventually.of_forall (fun p ↦ by
          have hpoint : Tendsto (fun t ↦ g (F t p)) (𝓝 t₀) (𝓝 (g (F t₀ p))) :=
            (g.continuous.comp (hc p)).continuousAt
          have hconst : Tendsto (fun _ : ℝ ↦ g (F t₀ p)) (𝓝 t₀) (𝓝 (g (F t₀ p))) :=
            tendsto_const_nhds
          have h := (hpoint.sub hconst).norm.pow 2
          simpa only [err, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h))
      simpa only [integral_zero] using hdom
    simp_rw [← hnorm] at hint
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hint
  change Tendsto (fun t ↦ J t f) (𝓝 t₀) (𝓝 (J t₀ f))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd := ContinuousMap.toLp_denseRange ℂ (volume : Measure (Configuration b)) ℂ
    (show (2 : ℝ≥0∞) ≠ ∞ by norm_num)
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := Metric.mem_closure_iff.mp (hd f) (ε / 3) (by positivity)
  let G := ContinuousMap.toLp 2 volume ℂ g
  have hG : dist f G < ε / 3 := hg
  filter_upwards [Metric.tendsto_nhds.mp (hcont g) (ε / 3) (by positivity)] with t ht
  change dist (J t f) (J t₀ f) < ε
  calc
    _ ≤ dist (J t f) (J t G) + (dist (J t G) (J t₀ G) + dist (J t₀ G) (J t₀ f)) :=
      (dist_triangle _ (J t G) _).trans (add_le_add_right (dist_triangle _ (J t₀ G) _) _)
    _ < ε := by
      rw [(J t).dist_map, (J t₀).dist_map, dist_comm G f]
      change dist (J t G) (J t₀ G) < ε / 3 at ht
      linarith

theorem continuous_samplePull (b : Box) (u : Time) (f : ConfigurationL2 b) :
    Continuous (fun t ↦ samplePull b t u f) :=
  continuous_pullback b (wienerSampleMeasure b) (fun t ↦ samplePosition b t u)
    (fun t ↦ samplePosition_preserving b t u) (continuous_samplePosition_time b u) f

theorem continuous_sampledTimePull (b : Box) (f : ConfigurationL2 b) :
    Continuous (fun t ↦ sampledTimePull b t f) :=
  continuous_pullback b (sampledTimeMeasure b) (fun t p ↦ samplePosition b t p.1 p.2)
    (sampledTimePosition_preserving b) (fun p ↦ continuous_samplePosition_time b p.1 p.2) f

end
end BoseEinstein
