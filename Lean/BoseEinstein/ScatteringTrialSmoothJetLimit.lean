import BoseEinstein.FormHilbert
import BoseEinstein.RootPartialInnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Closed form limits of smooth trial jets

Almost-everywhere convergence with an eventual uniform bound in each
coordinate yields convergence in the finite Hilbert graph norm.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

private theorem exists_tendsto_trial_L2_of_eventually_bound
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (u : ℕ → Lp ℂ 2 μ) (f : ℕ → X → ℂ) (g : X → ℂ)
    (hRep : ∀ n, (u n : X → ℂ) =ᵐ[μ] f n)
    (hLim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x)))
    (C : ℝ) (hB : ∀ᶠ k in atTop, ∀ᵐ x ∂μ, ‖f k x‖ ≤ C) :
    ∃ w : Lp ℂ 2 μ, Tendsto u atTop (𝓝 w) ∧ (w : X → ℂ) =ᵐ[μ] g := by
  have hf (n : ℕ) : AEStronglyMeasurable (f n) μ := (Lp.aestronglyMeasurable (u n)).congr (hRep n)
  have hg := aestronglyMeasurable_of_tendsto_ae atTop hf hLim
  obtain ⟨k, hk⟩ := eventually_atTop.1 hB
  have hBound : ∀ᵐ x ∂μ, ‖g x‖ ≤ C := by
    have hAll : ∀ᵐ x ∂μ, ∀ n : ℕ, k ≤ n → ‖f n x‖ ≤ C := ae_all_iff.2 fun n ↦ by
      by_cases hn : k ≤ n
      · exact (hk n hn).mono fun _ hx _ ↦ hx
      · exact Eventually.of_forall fun _ h ↦ (hn h).elim
    filter_upwards [hLim, hAll] with x hx hxB
    exact le_of_tendsto hx.norm ((eventually_ge_atTop k).mono fun n hn ↦ hxB n hn)
  have hMem : MemLp g 2 μ := MemLp.of_bound hg C hBound
  let w := hMem.toLp g
  have hEq (n : ℕ) : ‖u n - w‖ ^ 2 = ∫ x, ‖f n x - g x‖ ^ 2 ∂μ := by
    have hRepr : (u n - w : Lp ℂ 2 μ) =ᵐ[μ] (fun x ↦ f n x - g x) :=
      (Lp.coeFn_sub (u n) w).trans ((hRep n).sub hMem.coeFn_toLp)
    rw [← ENNReal.toReal_ofReal (sq_nonneg ‖u n - w‖), ← lintegral_sq_enorm_Lp_eq]
    rw [lintegral_congr_ae (hRepr.mono fun x hx ↦ congrArg (fun z : ℂ ↦ ‖z‖ₑ ^ 2) hx)]
    change _ = ∫ x, ‖(f n - g) x‖ ^ 2 ∂μ
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (((hf n).sub hg).norm.pow 2)]
    congr 1
    apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Pi.sub_apply]
  have hInt : Tendsto (fun n ↦ ∫ x, ‖f n x - g x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [← show (∫ _ : X, (0 : ℝ) ∂μ) = 0 from integral_zero _ _]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (C + C) ^ 2)
      (Eventually.of_forall fun n ↦ ((hf n).sub hg).norm.pow 2)
      ?_ (integrable_const _) ?_
    · filter_upwards [hB] with n hn
      filter_upwards [hn, hBound] with x hxn hx
      change ‖(‖f n x - g x‖ ^ 2 : ℝ)‖ ≤ (C + C) ^ 2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hxn hx)) 2
    · filter_upwards [hLim] with x h
      simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using
        (h.sub (tendsto_const_nhds (x := g x))).norm.pow 2
  have hSq : Tendsto (fun n ↦ ‖u n - w‖ ^ 2) atTop (𝓝 0) := by simpa only [hEq] using hInt
  refine ⟨w, ?_, hMem.coeFn_toLp⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hNorm := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _), dist_eq_norm] using hNorm

/-- Coordinatewise dominated convergence for the values and lifted
partials gives a limit in the physical form norm. -/
theorem exists_hilbertFormDomain_limit_of_coordinate_convergence (b : Box) (v : Interaction)
    (u : ℕ → hilbertFormDomain b v)
    (F : ℕ → Option (Direction b) → Configuration b → ℂ)
    (G : Option (Direction b) → Configuration b → ℂ)
    (hRep : ∀ k j, (WithLp.ofLp (u k).val j : Configuration b → ℂ) =ᵐ[volume] F k j)
    (hLim : ∀ j, ∀ᵐ x ∂volume, Tendsto (fun k ↦ F k j x) atTop (𝓝 (G j x)))
    (hBound : ∀ j, ∃ C : ℝ, ∀ᶠ k in atTop, ∀ᵐ x ∂volume, ‖F k j x‖ ≤ C) :
    ∃ w : hilbertFormDomain b v, Tendsto u atTop (𝓝 w) ∧
      ∀ j, (WithLp.ofLp w.val j : Configuration b → ℂ) =ᵐ[volume] G j := by
  let _ : IsFiniteMeasure (volume : Measure (Configuration b)) :=
    ⟨by rw [configuration_volume_univ]; exact ENNReal.ofReal_lt_top⟩
  have hEach (j : Option (Direction b)) : ∃ w : ConfigurationL2 b,
      Tendsto (fun k ↦ WithLp.ofLp (u k).val j) atTop (𝓝 w) ∧ (w : Configuration b → ℂ) =ᵐ[volume] G j := by
    obtain ⟨C, hC⟩ := hBound j
    exact exists_tendsto_trial_L2_of_eventually_bound (fun k ↦ WithLp.ofLp (u k).val j)
      (fun k ↦ F k j) (G j) (fun k ↦ hRep k j) (hLim j) C hC
  choose w hw hwEq using hEach
  let W : HilbertJet b := WithLp.toLp 2 w
  have hPi : Tendsto (fun k ↦ WithLp.ofLp (u k).val) atTop (𝓝 w) := tendsto_pi_nhds.mpr hw
  have hH : Tendsto (fun k ↦ (u k).val) atTop (𝓝 W) :=
    (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp hPi
  have hW : W ∈ hilbertFormDomain b v :=
    (isClosed_hilbertFormDomain b v).mem_of_tendsto hH (Eventually.of_forall fun k ↦ (u k).property)
  exact ⟨⟨W, hW⟩, tendsto_subtype_rng.mpr hH, hwEq⟩

end
end BoseEinstein
