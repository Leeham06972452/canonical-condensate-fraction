import OAI.Analysis.HardSphere.Bridges.GaussianDensity
import OAI.Analysis.HardSphere.Bridges.BridgeNoise

/-!
# Gaussian smoothing from local field mass

At a fixed heat time the Gaussian average is bounded by the mass in a cube
of the corresponding diffusion radius, uniformly in the Gaussian mean.
-/

namespace BoseEinstein

open MeasureTheory Set ProbabilityTheory
open OAI.HardSphere.GaussianPacking
open scoped ENNReal NNReal

noncomputable section

theorem mem_katoCube_comm {x y : Point} {δ : ℝ} : y ∈ cube x δ ↔ x ∈ cube y δ := by
  constructor <;> intro h <;> constructor <;> intro j <;>
    obtain ⟨h₁, h₂⟩ := h <;> have h₁ := h₁ j <;> have h₂ := h₂ j <;>
    dsimp at * <;> linarith

theorem measurableSet_katoCubePair (δ : ℝ) :
    MeasurableSet {p : Point × Point | p.2 ∈ cube p.1 δ} := by
  have hm (j : Fin 3) : Measurable (fun p : Point × Point ↦ p.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have hn (j : Fin 3) : Measurable (fun p : Point × Point ↦ p.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  apply Measurable.setOf
  exact (Measurable.forall fun j ↦ (measurableSet_le ((hm j).sub_const δ) (hn j)).mem).and
    (Measurable.forall fun j ↦ (measurableSet_le (hn j) ((hm j).add_const δ)).mem)

private theorem density_cube_le {b δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ)
    (hscale : b * δ ^ 2 ≤ 1) (q x y : Point) (hy : y ∈ cube x δ) :
    density b (x - q) ≤ (Real.exp 3 * (Real.sqrt 2) ^ 3) * density (b / 2) (y - q) := by
  have he : ∀ z : Point, kernel b (z - q) = kernel b (q - z) := by
    intro z
    unfold kernel square
    congr 2
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Pi.sub_apply]
    ring
  have hf : kernel (b / 2) (q - y) = kernel (b / 2) (y - q) := by
    unfold kernel square
    congr 2
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Pi.sub_apply]
    ring
  have hnorm : Real.sqrt (b / Real.pi) = Real.sqrt 2 * Real.sqrt (b / 2 / Real.pi) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hexp : Real.exp (3 * b * δ ^ 2) ≤ Real.exp 3 :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hker := cube_kernel_lower hb.le hδ q x hy
  rw [← he x, hf] at hker
  unfold density
  rw [hnorm, mul_pow]
  calc
    _ ≤ (Real.sqrt 2 ^ 3 * Real.sqrt (b / 2 / Real.pi) ^ 3) *
        (Real.exp 3 * kernel (b / 2) (y - q)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hker.trans (mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le)
    _ = _ := by ring

/-- A cube-scale mass bound controls a Gaussian average at the same spatial
scale. The larger Gaussian obtained by averaging on the cube has unit mass. -/
theorem lintegral_gaussian_le_of_cube_mass {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hscale : b * δ ^ 2 ≤ 1) (q : Point) {f : Point → ℝ≥0∞} (hf : Measurable f)
    (M : ℝ≥0∞) (hM : ∀ y, ∫⁻ x in cube y δ, f x ≤ M) :
    (∫⁻ x, f x * ENNReal.ofReal (density b (x - q))) ≤
      ENNReal.ofReal (Real.exp 3 * (Real.sqrt 2) ^ 3 / (2 * δ) ^ 3) * M := by
  let A : ℝ≥0∞ := ENNReal.ofReal ((2 * δ) ^ 3)
  let B : ℝ≥0∞ := ENNReal.ofReal (Real.exp 3 * (Real.sqrt 2) ^ 3)
  let F : Point → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (density (b / 2) (y - q))
  have hF : Measurable F := (density_continuous _ |>.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  have hG : Measurable (fun x ↦ f x * ENNReal.ofReal (density b (x - q))) :=
    hf.mul (density_continuous _ |>.comp (continuous_id.sub continuous_const)
      |>.measurable.ennreal_ofReal)
  have h := calc
    A * (∫⁻ x, f x * ENNReal.ofReal (density b (x - q))) =
        ∫⁻ x, (∫⁻ _ in cube x δ, f x * ENNReal.ofReal (density b (x - q))) := by
      rw [← lintegral_const_mul _ hG]
      apply lintegral_congr
      intro x
      rw [lintegral_const, Measure.restrict_apply_univ, cube_volume _ hδ.le, mul_comm]
    _ ≤ ∫⁻ x, ∫⁻ y in cube x δ, B * (f x * F y) := by
      apply lintegral_mono
      intro x
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (cube x δ))] with y hy
      have hxy := ENNReal.ofReal_le_ofReal (density_cube_le hb hδ.le hscale q x y hy)
      rw [ENNReal.ofReal_mul (by positivity)] at hxy
      calc
        _ ≤ f x * (B * F y) := by gcongr
        _ = _ := by ac_rfl
    _ = ∫⁻ x, ∫⁻ y, ({p : Point × Point | p.2 ∈ cube p.1 δ}.indicator
        (fun p ↦ B * (f p.1 * F p.2))) (x, y) := by
      apply lintegral_congr
      intro x
      rw [← lintegral_indicator (μ := volume) (s := cube x δ) (f := fun y ↦ B * (f x * F y))
        (measurableSet_Icc : MeasurableSet (cube x δ))]
      rfl
    _ = ∫⁻ y, ∫⁻ x, ({p : Point × Point | p.2 ∈ cube p.1 δ}.indicator
        (fun p ↦ B * (f p.1 * F p.2))) (x, y) :=
      lintegral_lintegral_swap (((hf.comp measurable_fst).mul (hF.comp measurable_snd)).const_mul B
        |>.indicator (measurableSet_katoCubePair δ)).aemeasurable
    _ = ∫⁻ y, (B * F y) * (∫⁻ x in cube y δ, f x) := by
      apply lintegral_congr
      intro y
      rw [← lintegral_const_mul _ hf]
      rw [← lintegral_indicator (μ := volume) (s := cube y δ) (f := fun x ↦ (B * F y) * f x)
        (measurableSet_Icc : MeasurableSet (cube y δ))]
      apply lintegral_congr
      intro x
      by_cases hxy : x ∈ cube y δ
      · rw [indicator_of_mem hxy, indicator_of_mem (show (x, y) ∈
          {p : Point × Point | p.2 ∈ cube p.1 δ} from mem_katoCube_comm.mp hxy)]
        ac_rfl
      · rw [indicator_of_notMem hxy, indicator_of_notMem]
        exact fun hyx ↦ hxy (mem_katoCube_comm.mp hyx)
    _ ≤ ∫⁻ y, (B * F y) * M := lintegral_mono (fun y ↦ by gcongr; exact hM y)
    _ = B * M := by
      have hmass : ∫⁻ y, F y = 1 := by
        let v : ℝ≥0 := ⟨b⁻¹, by positivity⟩
        have hv : v ≠ 0 := by
          apply (NNReal.coe_pos.mp (show 0 < (v : ℝ) from inv_pos.mpr hb)).ne'
        have hpar : (2 * (v : ℝ))⁻¹ = b / 2 := by
          change (2 * b⁻¹)⁻¹ = b / 2
          field_simp
        have hlaw := gaussian_pi_eq q hv
        rw [hpar] at hlaw
        have he : ((volume : Measure Point).withDensity F) univ = 1 := by rw [← hlaw, measure_univ]
        rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at he
      simp_rw [mul_right_comm B _ M]
      rw [lintegral_const_mul _ hF, hmass, mul_one]
  have hA : A ≠ 0 := by exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hAt : A ≠ ∞ := ENNReal.ofReal_ne_top
  have h' : A⁻¹ * (A * (∫⁻ x, f x * ENNReal.ofReal (density b (x - q)))) ≤ A⁻¹ * (B * M) := by
    gcongr
  rw [← mul_assoc, ENNReal.inv_mul_cancel hA hAt, one_mul, ← mul_assoc] at h'
  have hden : ENNReal.ofReal (Real.exp 3 * Real.sqrt 2 ^ 3 / (2 * δ) ^ 3) = A⁻¹ * B := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity : 0 < (2 * δ) ^ 3), mul_comm]
  rwa [hden]

end
end BoseEinstein
