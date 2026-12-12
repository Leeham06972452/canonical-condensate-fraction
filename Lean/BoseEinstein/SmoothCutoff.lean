import BoseEinstein.FourierGradient
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Smooth periodic cutoffs

Finite Fourier sums approximate continuous functions uniformly on the
configuration torus. Applying a smooth transition to an approximation of
the distance from a closed obstacle gives cutoffs supported in its
complement.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

theorem contDiff_of_mem_configurationWave_span (b : Box) {f : C(Configuration b, ℂ)}
    (hf : f ∈ Submodule.span ℂ (Set.range (configurationWave b))) :
    ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦ f (projectConfiguration b X)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
      obtain ⟨k, rfl⟩ := hf
      exact contDiff_configurationWave_lift b k
  | zero => exact contDiff_const
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.const_smul c

private theorem exists_smooth_real_approximation (b : Box) (g : C(Configuration b, ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : C(Configuration b, ℝ),
      ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦ f (projectConfiguration b X)) ∧
      ∀ X, |f X - g X| < δ := by
  let G : C(Configuration b, ℂ) := ⟨fun X ↦ (g X : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hG : G ∈ closure (Submodule.span ℂ (Set.range (configurationWave b)) : Set C(Configuration b, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_configurationWave_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨F, hF, hdist⟩ := Metric.mem_closure_iff.1 hG δ hδ
  refine ⟨⟨fun X ↦ (F X).re, Complex.continuous_re.comp F.continuous⟩,
    Complex.reCLM.contDiff.comp (contDiff_of_mem_configurationWave_span b hF), ?_⟩
  intro X
  change |(F X).re - g X| < δ
  have h := (ContinuousMap.dist_apply_le_dist (f := G) (g := F) X).trans_lt hdist
  rw [dist_comm, dist_eq_norm] at h
  have hre := (Complex.abs_re_le_norm (F X - G X)).trans_lt h
  simpa only [Complex.sub_re, G, ContinuousMap.coe_mk, Complex.ofReal_re] using hre

private theorem exists_smooth_cutoff_of_closed (b : Box) {K : Set (Configuration b)}
    {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : C(Configuration b, ℝ),
      ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦ χ (projectConfiguration b X)) ∧
      tsupport (χ : Configuration b → ℝ) ⊆ Kᶜ ∧
      ∀ X, ε ≤ Metric.infDist X K → χ X = 1 := by
  let d : C(Configuration b, ℝ) := ⟨fun X ↦ Metric.infDist X K, Metric.continuous_infDist_pt K⟩
  obtain ⟨f, hf, hfd⟩ := exists_smooth_real_approximation b d (show 0 < ε / 4 by positivity)
  let χ : C(Configuration b, ℝ) := ⟨fun X ↦ Real.smoothTransition ((f X - ε / 2) / (ε / 4)),
    Real.smoothTransition.continuous.comp ((f.continuous.sub continuous_const).div_const _)⟩
  refine ⟨χ, Real.smoothTransition.contDiff.comp ((hf.sub contDiff_const).div_const _), ?_, ?_⟩
  · have hsubset : Function.support (χ : Configuration b → ℝ) ⊆ {X | ε / 2 ≤ f X} := by
      intro X hX
      change χ X ≠ 0 at hX
      change ε / 2 ≤ f X
      by_contra! h
      exact hX (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by positivity)))
    have hclosed : IsClosed {X | ε / 2 ≤ f X} := isClosed_le continuous_const f.continuous
    refine (closure_minimal hsubset hclosed).trans ?_
    intro X hX hXK
    have hfX := (abs_lt.mp (hfd X)).2
    change f X - Metric.infDist X K < ε / 4 at hfX
    rw [Metric.infDist_zero_of_mem hXK] at hfX
    change ε / 2 ≤ f X at hX
    linarith
  · intro X hX
    apply Real.smoothTransition.one_of_one_le
    have hfX := (abs_lt.mp (hfd X)).1
    change -(ε / 4) < f X - Metric.infDist X K at hfX
    exact (le_div_iff₀ (by positivity : 0 < ε / 4)).2 (by linarith)

theorem exists_smooth_cutoffs (b : Box) {U : Set (Configuration b)} (hU : IsOpen U) :
    ∃ χ : ℕ → C(Configuration b, ℝ),
      (∀ n, ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦ χ n (projectConfiguration b X))) ∧
      (∀ n, tsupport (χ n : Configuration b → ℝ) ⊆ U) ∧
      ∀ X ∈ U, ∀ᶠ n in atTop, χ n X = 1 := by
  by_cases hK : Uᶜ.Nonempty
  · let ε (n : ℕ) := ((n : ℝ) + 1)⁻¹
    have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
    choose χ hs hc ho using fun n ↦ exists_smooth_cutoff_of_closed b (K := Uᶜ) (hε n)
    refine ⟨χ, hs, (fun n ↦ by simpa only [compl_compl] using hc n), ?_⟩
    intro X hX
    have hdist : 0 < Metric.infDist X Uᶜ :=
      (hU.isClosed_compl.notMem_iff_infDist_pos hK).1 (by simpa only [Set.mem_compl_iff, not_not])
    obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist X Uᶜ)⁻¹
    filter_upwards [eventually_ge_atTop N] with n hn
    apply ho n X
    apply (inv_le_comm₀ (by positivity : 0 < (n : ℝ) + 1) hdist).2
    have hcast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  · have h : U = Set.univ := by
      apply Set.eq_univ_of_forall
      intro X
      by_contra hX
      exact hK ⟨X, hX⟩
    subst U
    exact ⟨fun _ ↦ 1, fun _ ↦ contDiff_const, fun _ ↦ Set.subset_univ _, fun _ _ ↦
      Eventually.of_forall (fun _ ↦ rfl)⟩

private theorem memLp_comp_configurationLift (b : Box) {F : LiftedConfiguration b → ℂ}
    (hF : Continuous F) (p : ℝ≥0∞) :
    MemLp (F ∘ liftConfiguration b) p (volume : Measure (Configuration b)) := by
  have : IsFiniteMeasure (volume : Measure (Configuration b)) :=
    ⟨by rw [configuration_volume_univ]; exact ENNReal.ofReal_lt_top⟩
  let K : Set (LiftedConfiguration b) := Set.Icc 0 (fun _ _ ↦ b.side.val)
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  apply MemLp.mono_exponent (q := ∞) _ le_top
  refine memLp_top_of_bound (hF.measurable.comp (measurable_liftConfiguration b)).aestronglyMeasurable C ?_
  exact Eventually.of_forall fun X ↦ hC _ ⟨
    fun i j ↦ (liftedCoordinate_mem_Ico b.side (X i j)).1,
    fun i j ↦ (liftedCoordinate_mem_Ico b.side (X i j)).2.le⟩

/-- Smooth periodic functions with support in the allowed region give form tests. -/
def SmoothTest.ofContDiff (b : Box) (v : Interaction) (f : Configuration b → ℂ)
    (hf : ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦ f (projectConfiguration b X)))
    (hs : tsupport f ⊆ v.allowed b) : SmoothTest b v where
  toFun := f
  smooth := hf
  support_allowed := hs
  memLp := by
    have h := memLp_comp_configurationLift b hf.continuous 2
    change MemLp (fun X ↦ f (projectConfiguration b (liftConfiguration b X))) 2
      (volume : Measure (Configuration b)) at h
    simpa only [project_liftConfiguration] using h
  partial_memLp p :=
    memLp_comp_configurationLift b ((hf.continuous_fderiv (by simp)).clm_apply continuous_const) 2

end
end BoseEinstein
