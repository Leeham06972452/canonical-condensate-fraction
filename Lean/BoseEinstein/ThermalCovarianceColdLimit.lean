import BoseEinstein.ThermalCovarianceFourier

/-! # The thermal Weyl covariance vanishes at diverging inverse temperature -/

namespace BoseEinstein

open Filter MeasureTheory
open scoped Topology
open private thermalBose_nonneg thermalBose_antitone from BoseEinstein.ThermalCovarianceLimit

noncomputable section

private theorem thermalWeylCovariance_nonneg (L : SideLength) {β m r R : ℝ}
    (hβ : 0 ≤ β) (hm : 0 ≤ m) {q : (Fin 3 → ℝ) → ℝ} (hq : ∀ x, 0 ≤ q x) :
    0 ≤ thermalWeylCovariance L β m r R q := by
  unfold thermalWeylCovariance
  exact div_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg
    (thermalBose_nonneg (idealModeGap_nonneg L hβ hm k)) (hq _)) (pow_nonneg L.property.le _)

private theorem thermalWeylCovariance_le_of_inverseTemperature (L : SideLength)
    {β₀ β m r R : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β) (hm : 0 ≤ m) (hr : 0 < r)
    {q : (Fin 3 → ℝ) → ℝ} (hq : ∀ x, 0 ≤ q x) :
    thermalWeylCovariance L β m r R q ≤ thermalWeylCovariance L β₀ m r R q := by
  unfold thermalWeylCovariance
  apply div_le_div_of_nonneg_right _ (pow_nonneg L.property.le _)
  apply Finset.sum_le_sum
  intro k hk
  have hK :=hr.trans ((mem_thermalAnnulusModes L r R k).mp hk).1
  have hi := mul_pos rescaledKineticCoefficient_pos (sq_pos_of_pos hK)
  apply mul_le_mul_of_nonneg_right _ (hq _)
  exact thermalBose_antitone (mul_pos hβ₀ (add_pos_of_pos_of_nonneg hi hm))
    (mul_le_mul_of_nonneg_right hβ (add_nonneg hi.le hm))

private theorem continuumThermalWeylCovariance_le_bounded {β C : ℝ} (hβ : 0 < β)
    {q : (Fin 3 → ℝ) → ℝ} (hq : Continuous q) (hq₀ : ∀ x, 0 ≤ q x) (hqC : ∀ x, q x ≤ C) :
    continuumThermalWeylCovariance β q ≤ C * (zetaThreeHalves * β ^ (-(3 / 2 : ℝ))) := by
  let w (x : Fin 3 → ℝ) := boseOccupation (continuumIdealGap β 0 x)
  have hW : Integrable w := (integral_continuumIdealBose hβ).1
  have hW₀ (x : Fin 3 → ℝ) : 0 ≤ w x :=
    thermalBose_nonneg (mul_nonneg hβ.le (add_nonneg
      (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) le_rfl))
  have hC : 0 ≤ C := (hq₀ 0).trans (hqC 0)
  have hCmp : Integrable (fun x ↦ C * w x) := hW.const_mul C
  have hI : Integrable (fun x ↦ w x * q x) := hCmp.mono'
    (hW.aestronglyMeasurable.mul hq.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hW₀ x) (hq₀ x)), mul_comm (C : ℝ)]
      exact mul_le_mul_of_nonneg_left (hqC x) (hW₀ x))
  have hInt := integral_mono hI hCmp (fun x ↦ by
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hqC x) (hW₀ x))
  rw [integral_const_mul, (integral_continuumIdealBose hβ).2] at hInt
  unfold continuumThermalWeylCovariance
  apply (div_le_iff₀ (pow_pos (mul_pos (by norm_num) Real.pi_pos) 3)).mpr
  exact hInt.trans_eq (by ring)

/-- The finite-box covariance tends to zero as the inverse temperature
diverges. The positive low cutoff keeps all selected momenta nonzero. -/
theorem tendsto_thermalWeylCovariance_cold {ι : Type*} {l : Filter ι}
    {L : ι → SideLength} {β m r R : ι → ℝ}
    (hL : Tendsto (fun i ↦ (L i).val) l atTop) (hβ : Tendsto β l atTop)
    (hm : ∀ i, 0 ≤ m i) (hm₀ : Tendsto m l (𝓝 0))
    (hr : ∀ i, 0 < r i) (hr₀ : Tendsto r l (𝓝 0)) (hR : Tendsto R l atTop)
    {q : (Fin 3 → ℝ) → ℝ} (hq : Continuous q) {C : ℝ} (hC : 0 ≤ C)
    (hq₀ : ∀ x, 0 ≤ q x) (hqC : ∀ x, q x ≤ C) :
    Tendsto (fun i ↦ thermalWeylCovariance (L i) (β i) (m i) (r i) (R i) q) l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hβ.eventually_ge_atTop 0] with i hi
    exact ha.trans_le (thermalWeylCovariance_nonneg (L i) hi (hm i) hq₀)
  · intro a ha
    have hz : Tendsto (fun t : ℝ ↦ C * (zetaThreeHalves * t ^ (-(3 / 2 : ℝ)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using ((tendsto_rpow_neg_atTop (by norm_num : 0 < (3 / 2 : ℝ))).const_mul
        zetaThreeHalves).const_mul C
    obtain ⟨t, ht, htA⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hz.eventually_lt_const ha)).exists
    have hA : continuumThermalWeylCovariance t q < a :=
      (continuumThermalWeylCovariance_le_bounded ht hq hq₀ hqC).trans_lt htA
    have hWarm := tendsto_thermalWeylCovariance (β := fun _ ↦ t) hL ht tendsto_const_nhds
      hm hm₀ hr hr₀ hR hq hC hq₀ hqC
    filter_upwards [hβ.eventually_ge_atTop t, hWarm.eventually_lt_const hA] with i hi hW
    exact (thermalWeylCovariance_le_of_inverseTemperature (L i) ht hi (hm i) (hr i) hq₀).trans_lt hW

theorem tendsto_thermalWeylCovariance_cold_fourier {ι : Type*} {l : Filter ι}
    {L : ι → SideLength} {β m r R : ι → ℝ}
    (hL : Tendsto (fun i ↦ (L i).val) l atTop) (hβ : Tendsto β l atTop)
    (hm : ∀ i, 0 ≤ m i) (hm₀ : Tendsto m l (𝓝 0)) (hr : ∀ i, 0 < r i)
    (hr₀ : Tendsto r l (𝓝 0)) (hR : Tendsto R l atTop) {f : Position → ℂ} (hf : Integrable f) :
    Tendsto (fun i ↦ thermalWeylCovariance (L i) (β i) (m i) (r i) (R i)
      (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)) l (𝓝 0) :=
  tendsto_thermalWeylCovariance_cold hL hβ hm hm₀ hr hr₀ hR
    ((continuous_thermalFourierAmplitude hf).norm.pow 2) (sq_nonneg (∫ x, ‖f x‖))
    (fun _ ↦ sq_nonneg _) (fun p ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_thermalFourierAmplitude_le f p) 2)

end
end BoseEinstein
