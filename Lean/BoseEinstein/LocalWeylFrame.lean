import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Extending coherent-state integrals

A square-integral bound for the analyzing coefficients on a dense subset
extends by Fatou's lemma. The resulting integral with a bounded phase is
continuous in both vector arguments.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal Topology

noncomputable section

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℂ H]
  {μ : Measure Ω} (A : Ω → H →L[ℂ] ℂ)
  (hA : ∀ x, Measurable (fun z ↦ A z x))

include hA in
private theorem lintegral_frame_sq_le {s : Set H} (hs : Dense s)
    (hb : ∀ x ∈ s, ∫⁻ z, ENNReal.ofReal (‖A z x‖ ^ 2) ∂μ = ENNReal.ofReal (‖x‖ ^ 2))
    (x : H) :
    (∫⁻ z, ENNReal.ofReal (‖A z x‖ ^ 2) ∂μ) ≤ ENNReal.ofReal (‖x‖ ^ 2) := by
  obtain ⟨xSeq, hmem, hlim⟩ := mem_closure_iff_seq_limit.mp (hs x)
  let f (n : ℕ) (z : Ω) := ENNReal.ofReal (‖A z (xSeq n)‖ ^ 2)
  have hf (n : ℕ) : Measurable (f n) := ((hA _).norm.pow_const _).ennreal_ofReal
  have hPoint (z : Ω) :
      Tendsto (fun n ↦ f n z) atTop (𝓝 (ENNReal.ofReal (‖A z x‖ ^ 2))) :=
    (ENNReal.continuous_ofReal.comp ((A z).continuous.norm.pow _)).continuousAt.tendsto.comp hlim
  calc
    _ = ∫⁻ z, liminf (fun n ↦ f n z) atTop ∂μ := lintegral_congr (fun z ↦ (hPoint z).liminf_eq.symm)
    _ ≤ liminf (fun n ↦ ∫⁻ z, f n z ∂μ) atTop := lintegral_liminf_le hf
    _ = _ := by
      simp only [f, hb _ (hmem _)]
      exact ((ENNReal.continuous_ofReal.comp (continuous_norm.pow _)).continuousAt.tendsto.comp hlim).liminf_eq

variable {s : Set H} (hs : Dense s)
  (hb : ∀ x ∈ s, ∫⁻ z, ENNReal.ofReal (‖A z x‖ ^ 2) ∂μ = ENNReal.ofReal (‖x‖ ^ 2))

include hA hs hb in
private theorem frame_sq_bound (x : H) :
    Integrable (fun z ↦ ‖A z x‖ ^ 2) μ ∧ (∫ z, ‖A z x‖ ^ 2 ∂μ) ≤ ‖x‖ ^ 2 := by
  have hbound := lintegral_frame_sq_le A hA hs hb x
  have hM : AEStronglyMeasurable (fun z ↦ ‖A z x‖ ^ 2) μ := ((hA x).norm.pow_const _).aestronglyMeasurable
  refine ⟨⟨hM, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_enorm]
    simp_rw [Real.enorm_of_nonneg (sq_nonneg _)]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ ↦ sq_nonneg _)) hM]
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

variable (θ : Ω → ℂ) (hθ : Measurable θ) (hθ₁ : ∀ z, ‖θ z‖ = 1)

/-- The scalar kernel formed by the two analyzing coefficients and a phase. -/
def frameFourierIntegrand (x y : H) (z : Ω) : ℂ := conj (A z x) * A z y * θ z

omit [MeasurableSpace Ω] in
include hθ₁ in
private theorem norm_frameFourierIntegrand (x y : H) (z : Ω) :
    ‖frameFourierIntegrand A θ x y z‖ = ‖A z x‖ * ‖A z y‖ := by
  simp only [frameFourierIntegrand, norm_mul, Complex.norm_conj, hθ₁ z, mul_one]

include hA hs hb hθ hθ₁ in
/-- The frame Fourier integral is bounded by the product of the vector norms. -/
theorem frameFourierIntegrand_integrable_norm_le (x y : H) :
    Integrable (frameFourierIntegrand A θ x y) μ ∧
      ‖∫ z, frameFourierIntegrand A θ x y z ∂μ‖ ≤ ‖x‖ * ‖y‖ := by
  obtain ⟨hx, hxSq⟩ := frame_sq_bound A hA hs hb x
  obtain ⟨hy, hySq⟩ := frame_sq_bound A hA hs hb y
  have hMeas : AEStronglyMeasurable (frameFourierIntegrand A θ x y) μ :=
    (((Complex.continuous_conj.measurable.comp (hA x)).mul (hA y)).mul hθ).aestronglyMeasurable
  have hStrong : Integrable (frameFourierIntegrand A θ x y) μ := by
    refine Integrable.mono' (hx.add hy) hMeas (Eventually.of_forall (fun z ↦ ?_))
    rw [norm_frameFourierIntegrand A θ hθ₁]
    change ‖A z x‖ * ‖A z y‖ ≤ ‖A z x‖ ^ 2 + ‖A z y‖ ^ 2
    nlinarith [sq_nonneg (‖A z x‖ - ‖A z y‖)]
  refine ⟨hStrong, (norm_integral_le_integral_norm _).trans ?_⟩
  simp_rw [norm_frameFourierIntegrand A θ hθ₁]
  have hp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hxLp : MemLp (fun z ↦ A z x) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (hA x).aestronglyMeasurable).mpr hx
  have hyLp : MemLp (fun z ↦ A z y) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (hA y).aestronglyMeasurable).mpr hy
  have hHölder := integral_mul_norm_le_Lp_mul_Lq (μ := μ)
    (f := fun z ↦ A z x) (g := fun z ↦ A z y) hp
    (by simpa using hxLp) (by simpa using hyLp)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hHölder
  have hxRoot : Real.sqrt (∫ z, ‖A z x‖ ^ 2 ∂μ) ≤ ‖x‖ := by
    simpa only [Real.sqrt_sq (norm_nonneg x)] using (Real.sqrt_le_sqrt hxSq)
  have hyRoot : Real.sqrt (∫ z, ‖A z y‖ ^ 2 ∂μ) ≤ ‖y‖ := by
    simpa only [Real.sqrt_sq (norm_nonneg y)] using (Real.sqrt_le_sqrt hySq)
  exact hHölder.trans (mul_le_mul hxRoot hyRoot (Real.sqrt_nonneg _) (norm_nonneg _))

include hA hs hb hθ hθ₁ in
/-- The signed Fourier kernel can be integrated continuously in the two
vector arguments once the frame is bounded on a dense set. -/
theorem continuous_frameFourierIntegral :
    Continuous (fun p : H × H ↦ ∫ z, frameFourierIntegrand A θ p.1 p.2 z ∂μ) := by
  let Q (x y : H) := ∫ z, frameFourierIntegrand A θ x y z ∂μ
  have hQ := frameFourierIntegrand_integrable_norm_le A hA hs hb θ hθ hθ₁
  have hsub (x y x' y' : H) :
      Q x y - Q x' y' = Q (x - x') y + Q x' (y - y') := by
    unfold Q
    rw [← integral_sub (hQ x y).1 (hQ x' y').1,
      ← integral_add (hQ (x - x') y).1 (hQ x' (y - y')).1]
    apply integral_congr_ae
    exact Eventually.of_forall (fun z ↦ by simp only [frameFourierIntegrand, map_sub]; ring)
  rw [continuous_iff_continuousAt]
  intro p
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hbnd (q : H × H) :
      ‖Q q.1 q.2 - Q p.1 p.2‖ ≤ ‖q.1 - p.1‖ * ‖q.2‖ + ‖p.1‖ * ‖q.2 - p.2‖ := by
    rw [hsub]
    exact (norm_add_le _ _).trans (add_le_add (hQ _ _).2 (hQ _ _).2)
  have hcont : Continuous (fun q : H × H ↦
      ‖q.1 - p.1‖ * ‖q.2‖ + ‖p.1‖ * ‖q.2 - p.2‖) := by fun_prop
  exact squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _))
    (Eventually.of_forall hbnd) (by simpa using (hcont.continuousAt (x := p)).tendsto)

end

end BoseEinstein
