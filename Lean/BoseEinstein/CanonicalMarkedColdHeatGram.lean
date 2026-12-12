import BoseEinstein.TorusHeatConvolution

/-! # Positive heat-kernel majorants for short-arc tests -/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere
open scoped ENNReal

noncomputable section

/-- A square-root spatial weight on each end of the broadened free heat
kernel. The split duration is chosen so it has an exact Gram factor. -/
def coldLocalizedHeatKernel (L : SideLength) (h : ℝ) (ψ : Torus L → ℝ) (x y : Torus L) : ℝ :=
  Real.sqrt (ψ x) * (freeTorusHeatKernel L (h + h) x y).toReal * Real.sqrt (ψ y)

def coldLocalizedHeatFeature (L : SideLength) (h : ℝ) (ψ : Torus L → ℝ) (x z : Torus L) : ℝ :=
  Real.sqrt (ψ x) * (freeTorusHeatKernel L h x z).toReal

set_option maxHeartbeats 650000 in
private theorem measurable_heatProduct (L : SideLength) (h : ℝ) (x y : Torus L) :
    Measurable (fun z ↦ freeTorusHeatKernel L h x z * freeTorusHeatKernel L h y z) := by
  let K (p : Torus L × Torus L) := freeTorusHeatKernel L h p.1 p.2
  have hK : Measurable K := measurable_freeTorusHeatKernel L h
  have hRow (u : Torus L) : Measurable (fun z : Torus L ↦ freeTorusHeatKernel L h u z) := by
    have hP : Measurable (fun z : Torus L ↦ (u, z)) := measurable_const.prodMk measurable_id
    change Measurable (K ∘ (fun z : Torus L ↦ (u, z)))
    exact hK.comp hP
  exact (hRow x).mul (hRow y)

private theorem lintegral_heatProduct (L : SideLength) {h : ℝ} (hh : 0 < h) (x y : Torus L) :
    (∫⁻ z, freeTorusHeatKernel L h x z * freeTorusHeatKernel L h y z) = freeTorusHeatKernel L (h + h) x y := by
  simp_rw [freeTorusHeatKernel_symm L h y _]
  exact lintegral_freeTorusHeatKernel_convolution L hh hh x y

theorem integrable_coldLocalizedHeatFeature_mul (L : SideLength) {h : ℝ} (hh : 0 < h)
    (ψ : Torus L → ℝ) (x y : Torus L) :
    Integrable (fun z ↦ coldLocalizedHeatFeature L h ψ x z * coldLocalizedHeatFeature L h ψ y z) volume := by
  let F := fun z ↦ freeTorusHeatKernel L h x z * freeTorusHeatKernel L h y z
  have hF : Measurable F := measurable_heatProduct L h x y
  have hFin : (∫⁻ z, F z) ≠ ∞ := by
    rw [show (∫⁻ z, F z) = freeTorusHeatKernel L (h + h) x y from lintegral_heatProduct L hh x y]
    exact freeTorusHeatKernel_ne_top L (add_pos hh hh) x y
  have hInt := integrable_toReal_of_lintegral_ne_top hF.aemeasurable hFin
  convert hInt.const_mul (Real.sqrt (ψ x) * Real.sqrt (ψ y)) using 1
  funext z
  simp only [F, coldLocalizedHeatFeature, ENNReal.toReal_mul]
  ring

/-- Pointwise Gram representation of the scalar kernel in the short-arc
endpoint comparator. -/
theorem coldLocalizedHeatKernel_eq_integral_feature_mul (L : SideLength) {h : ℝ} (hh : 0 < h)
    (ψ : Torus L → ℝ) (x y : Torus L) :
    coldLocalizedHeatKernel L h ψ x y =
      ∫ z, coldLocalizedHeatFeature L h ψ x z * coldLocalizedHeatFeature L h ψ y z := by
  let F := fun z ↦ freeTorusHeatKernel L h x z * freeTorusHeatKernel L h y z
  have hF : Measurable F := measurable_heatProduct L h x y
  have hFinite : ∀ᵐ z ∂(volume : Measure (Torus L)), F z < ∞ := Eventually.of_forall (fun z ↦
    (ENNReal.mul_ne_top (freeTorusHeatKernel_ne_top L hh x z) (freeTorusHeatKernel_ne_top L hh y z)).lt_top)
  have hRewrite (z : Torus L) : coldLocalizedHeatFeature L h ψ x z * coldLocalizedHeatFeature L h ψ y z =
      (Real.sqrt (ψ x) * Real.sqrt (ψ y)) * (F z).toReal := by
    simp only [F, coldLocalizedHeatFeature, ENNReal.toReal_mul]
    ring
  simp_rw [hRewrite]
  rw [integral_const_mul, integral_toReal hF.aemeasurable hFinite,
    show (∫⁻ z, F z) = freeTorusHeatKernel L (h + h) x y from lintegral_heatProduct L hh x y]
  unfold coldLocalizedHeatKernel
  ring

/-- Every finite quadratic form of the localized heat kernel is
nonnegative, by its exact continuous Gram representation. -/
theorem coldLocalizedHeatKernel_quadratic_nonneg (L : SideLength) {h : ℝ} (hh : 0 < h)
    (ψ : Torus L → ℝ) {ι : Type*} [Fintype ι] (pos : ι → Torus L) (v : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * v j * coldLocalizedHeatKernel L h ψ (pos i) (pos j) := by
  let g (i j : ι) (z : Torus L) := v i * v j *
    (coldLocalizedHeatFeature L h ψ (pos i) z * coldLocalizedHeatFeature L h ψ (pos j) z)
  have hg (i j : ι) : Integrable (g i j) volume :=
    (integrable_coldLocalizedHeatFeature_mul L hh ψ (pos i) (pos j)).const_mul _
  have hSum (i : ι) : Integrable (fun z ↦ ∑ j, g i j z) volume :=
    integrable_finsetSum _ (fun j _ ↦ hg i j)
  simp_rw [coldLocalizedHeatKernel_eq_integral_feature_mul L hh ψ, ← integral_const_mul]
  change 0 ≤ ∑ i, ∑ j, ∫ z, g i j z
  have hSingle (i : ι) : (∑ j, ∫ z, g i j z) = ∫ z, ∑ j, g i j z :=
    (integral_finsetSum _ (fun j _ ↦ hg i j)).symm
  simp_rw [hSingle]
  rw [← integral_finsetSum _ (fun i _ ↦ hSum i)]
  apply integral_nonneg
  intro z
  change (0 : ℝ) ≤ ∑ i, ∑ j, g i j z
  have hEq : (∑ i, ∑ j, g i j z) = (∑ i, v i * coldLocalizedHeatFeature L h ψ (pos i) z) ^ 2 := by
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [g]; ring
  rw [hEq]
  positivity

/-- The diagonal integral is exactly the return heat kernel times the
integral of the spatial weight. Equivalently this is the squared integral
of the Gram factor. -/
theorem integral_coldLocalizedHeatKernel_diagonal (L : SideLength) (h : ℝ)
    (ψ : Torus L → ℝ) (hψ : ∀ x, 0 ≤ ψ x) :
    (∫ x, coldLocalizedHeatKernel L h ψ x x) =
      (freeTorusHeatKernel L (h + h) 0 0).toReal * ∫ x, ψ x := by
  have hDiag (x : Torus L) : freeTorusHeatKernel L (h + h) x x = freeTorusHeatKernel L (h + h) 0 0 := by
    unfold freeTorusHeatKernel
    exact Finset.prod_congr rfl (fun j _ ↦ by rw [sub_self, Pi.zero_apply, sub_self])
  have h (x : Torus L) : coldLocalizedHeatKernel L h ψ x x =
      (freeTorusHeatKernel L (h + h) 0 0).toReal * ψ x := by
    unfold coldLocalizedHeatKernel
    rw [hDiag, mul_comm (Real.sqrt (ψ x)), mul_assoc, ← pow_two, Real.sq_sqrt (hψ x)]
  simp_rw [h, integral_const_mul]

/-- The squared mass of the Gram factor is exactly the heat return mass
times the integral of the localization. In particular it is finite for
integrable `ψ`, giving the Hilbert--Schmidt kernel integrability. -/
theorem lintegral_coldLocalizedHeatFeature_sq (L : SideLength) {h : ℝ} (hh : 0 < h)
    {ψ : Torus L → ℝ} (hψ : Measurable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) :
    (∫⁻ p : Torus L × Torus L, ENNReal.ofReal (coldLocalizedHeatFeature L h ψ p.1 p.2 ^ 2)
      ∂((volume : Measure (Torus L)).prod volume)) =
      freeTorusHeatKernel L (h + h) 0 0 * (∫⁻ x, ENNReal.ofReal (ψ x)) := by
  let F := fun p : Torus L × Torus L ↦ coldLocalizedHeatFeature L h ψ p.1 p.2
  have hF : Measurable F := ((Real.continuous_sqrt.measurable.comp hψ).comp measurable_fst).mul
    (measurable_freeTorusHeatKernel L h).ennreal_toReal
  have hProd := lintegral_prod (μ := (volume : Measure (Torus L))) (ν := (volume : Measure (Torus L)))
    (fun p ↦ ENNReal.ofReal (F p ^ 2)) (hF.pow_const 2).ennreal_ofReal.aemeasurable
  have hSquare (x z : Torus L) : ENNReal.ofReal (F (x, z) ^ 2) = ENNReal.ofReal (ψ x) *
      (freeTorusHeatKernel L h x z * freeTorusHeatKernel L h x z) := by
    dsimp only [F, coldLocalizedHeatFeature]
    rw [mul_pow, Real.sq_sqrt (hψ₀ x), ENNReal.ofReal_mul (hψ₀ x), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (freeTorusHeatKernel_ne_top L hh x z), pow_two]
  have hDiag (x : Torus L) : freeTorusHeatKernel L (h + h) x x = freeTorusHeatKernel L (h + h) 0 0 := by
    unfold freeTorusHeatKernel
    exact Finset.prod_congr rfl (fun j _ ↦ by rw [sub_self, Pi.zero_apply, sub_self])
  change (∫⁻ p, ENNReal.ofReal (F p ^ 2) ∂((volume : Measure (Torus L)).prod volume)) = _
  rw [hProd]
  calc
    _ = ∫⁻ x, freeTorusHeatKernel L (h + h) 0 0 * ENNReal.ofReal (ψ x) := by
      apply lintegral_congr
      intro x
      simp_rw [hSquare x]
      rw [lintegral_const_mul _ (measurable_heatProduct L h x x), lintegral_heatProduct L hh x x, hDiag, mul_comm]
    _ = _ := lintegral_const_mul _ hψ.ennreal_ofReal

end
end BoseEinstein
