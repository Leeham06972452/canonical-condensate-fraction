import BoseEinstein.CanonicalSelectedHusimiLowCharacteristic
import BoseEinstein.FockHusimiWeylReplacement

/-!
# Low Fourier replacement in the actual canonical entropy estimate
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

noncomputable section

open private norm_exp_imaginary_sub_le from BoseEinstein.LocalStateWeylSpatialAverage

/-- A physical Fourier coefficient changes by at most momentum times the
first absolute spatial moment of the probe. -/
theorem norm_thermalFourierAmplitude_sub_origin_le {f : Position → ℂ} (hf : Integrable f)
    (hm : Integrable (fun x ↦ ‖x‖ * ‖f x‖)) (p : Fin 3 → ℝ) :
    ‖thermalFourierAmplitude f p - thermalFourierAmplitude f 0‖ ≤
      ‖WithLp.toLp 2 p‖ * ∫ x, ‖x‖ * ‖f x‖ := by
  let G (q : Fin 3 → ℝ) (x : Position) := Complex.exp ((↑(-⟪x, WithLp.toLp 2 q⟫_ℝ) : ℂ) * Complex.I) * f x
  have hG (q : Fin 3 → ℝ) : Integrable (G q) volume := by
    apply hf.mono ?_ (Eventually.of_forall (fun x ↦ by
      change ‖Complex.exp ((↑(-⟪x, WithLp.toLp 2 q⟫_ℝ) : ℂ) * Complex.I) * f x‖ ≤ ‖f x‖
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]))
    have hphase : Continuous (fun x : Position ↦
        Complex.exp ((↑(-⟪x, WithLp.toLp 2 q⟫_ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const).neg).mul continuous_const)
    exact hphase.measurable.aestronglyMeasurable.mul hf.aestronglyMeasurable
  rw [thermalFourierAmplitude_eq, thermalFourierAmplitude_eq]
  change ‖(∫ x, G p x) - ∫ x, G 0 x‖ ≤ _
  rw [← integral_sub (hG p) (hG 0), ← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae ((hG p).sub (hG 0)).norm (hm.const_mul _)
  refine Eventually.of_forall (fun x ↦ ?_)
  change ‖G p x - G 0 x‖ ≤ _
  simp only [G, WithLp.toLp_zero, inner_zero_right, neg_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, ← sub_mul, norm_mul]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ = ‖Complex.exp (Complex.I * ((-⟪x, WithLp.toLp 2 p⟫_ℝ : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((0 : ℝ) : ℂ))‖ := by
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_comm Complex.I]
    _ ≤ |-⟪x, WithLp.toLp 2 p⟫_ℝ - 0| := norm_exp_imaginary_sub_le _ _
    _ ≤ _ := by
      rw [sub_zero, abs_neg, ← Real.norm_eq_abs, mul_comm]
      exact norm_inner_le_norm (𝕜 := ℝ) _ _

/-- All momentum cutoffs, including an empty or single-mode scale, satisfy a
common volume bound with the lattice spacing as the rounding scale. -/
theorem weylLowModes_card_div_volume_le (L : SideLength) (r : ℝ) :
    ((weylLowModes L r).card : ℝ) / L.val ^ 3 ≤
      (5 * max r (thermalMomentumMesh L) / (2 * Real.pi)) ^ 3 := by
  let r' := max r (thermalMomentumMesh L)
  have hs : 0 < L.val := L.property
  have hrad : 1 ≤ momentumRadius L r' := by
    have hpos : 0 < 2 * Real.pi := by positivity
    rw [momentumRadius, le_div_iff₀ hpos, one_mul]
    calc
      _ = L.val * thermalMomentumMesh L := by
        unfold thermalMomentumMesh
        field_simp [ne_of_gt hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hs.le
  have hsub : weylLowModes L r ⊆ momentumCube L r' := by
    intro k hk
    exact mem_momentumCube_of_momentumNorm_le L k (((mem_weylLowModes L r k).mp hk).trans (le_max_left _ _))
  have hcard : ((weylLowModes L r).card : ℝ) ≤ (momentumCube L r').card := by
    exact_mod_cast Finset.card_le_card hsub
  calc
    _ ≤ (5 * momentumRadius L r') ^ 3 / L.val ^ 3 := div_le_div_of_nonneg_right
      (hcard.trans (momentumCube_card_le L hrad)) (by positivity)
    _ = _ := by
      change (5 * momentumRadius L r') ^ 3 / L.val ^ 3 = (5 * r' / (2 * Real.pi)) ^ 3
      rw [← div_pow]
      congr 1
      unfold momentumRadius
      field_simp [ne_of_gt hs]

/-- The characteristic of the single retained low field against the zero
momentum probe, in the actual low marginal. -/
def husimiLowFieldCharacteristic (L : SideLength) (S : Finset Mode) (a : ℂ)
    (z : EuclideanSpace ℂ S) : ℂ :=
  Complex.exp (Complex.I * (2 * (conj (husimiLowField L S z) * a).im : ℝ))

private theorem continuous_husimiLowFieldCharacteristic (L : SideLength) (S : Finset Mode) (a : ℂ) :
    Continuous (husimiLowFieldCharacteristic L S a) := by
  have h : Continuous (husimiLowField L S) := continuous_const.mul
    (continuous_finsetSum _ (fun j _ ↦ PiLp.continuous_apply 2 (fun _ : S ↦ ℂ) j))
  unfold husimiLowFieldCharacteristic
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.mul (Complex.continuous_im.comp
      ((Complex.continuous_conj.comp h).mul continuous_const)))))

private theorem continuous_husimiLowFourierCharacteristic (L : SideLength) (S : Finset Mode) (f : Position → ℂ) :
    Continuous (fun z : EuclideanSpace ℂ S ↦ Complex.exp (∑ k : S,
      2 * ((conj (z k) * weylProbeCoefficient L f k).im : ℂ) * Complex.I)) := by
  apply Complex.continuous_exp.comp
  apply continuous_finsetSum
  intro k _
  exact ((continuous_const.mul (Complex.continuous_ofReal.comp
    (Complex.continuous_im.comp ((Complex.continuous_conj.comp
      (PiLp.continuous_apply 2 (fun _ : S ↦ ℂ) k)).mul continuous_const)))).mul continuous_const)

variable {b : Box} {v : Interaction}

/-- The actual marginal's error in collapsing low Fourier modes into the
physical low field. This uses only the canonical particle number and
stationarity, independently of all upper modes. -/
theorem SectorSpectralTrial.norm_integral_husimiLowFourier_sub_field_le (s : SectorSpectralTrial b v)
    (hs : s.selectedHusimiWaveStationary) (T : Finset Mode) {r : ℝ} (hr : 0 ≤ r)
    {f : Position → ℂ} (hf : Integrable f) (hm : Integrable (fun x ↦ ‖x‖ * ‖f x‖)) :
    let S := weylLowModes b.side r
    let μ := (s.selectedHusimiSplitMeasure S T).fst
    ‖(∫ z, Complex.exp (∑ k : S,
      2 * ((conj (z k) * weylProbeCoefficient b.side f k).im : ℂ) * Complex.I) ∂μ) -
      ∫ z, husimiLowFieldCharacteristic b.side S (thermalFourierAmplitude f 0) z ∂μ‖ ≤
      2 * ((r * ∫ x, ‖x‖ * ‖f x‖) * Real.sqrt (b.density +
        (5 * max r (thermalMomentumMesh b.side) / (2 * Real.pi)) ^ 3)) := by
  dsimp only
  let S := weylLowModes b.side r
  let ν := s.selectedHusimiSplitMeasure S T
  let F (z : EuclideanSpace ℂ S) := Complex.exp (∑ k : S,
    2 * ((conj (z k) * weylProbeCoefficient b.side f k).im : ℂ) * Complex.I)
  let C := husimiLowFieldCharacteristic b.side S (thermalFourierAmplitude f 0)
  let I := ∫ x, ‖x‖ * ‖f x‖
  have hI : 0 ≤ I := integral_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
  change ‖(∫ z, F z ∂ν.fst) - ∫ z, C z ∂ν.fst‖ ≤ _
  rw [show ν.fst = ν.map Prod.fst from rfl,
    integral_map measurable_fst.aemeasurable
      (continuous_husimiLowFourierCharacteristic b.side S f).measurable.aestronglyMeasurable,
    integral_map measurable_fst.aemeasurable
      (continuous_husimiLowFieldCharacteristic b.side S _).measurable.aestronglyMeasurable]
  have hc (j : S) : ‖thermalFourierAmplitude f (momentumGridPoint (thermalMomentumMesh b.side) j) -
      thermalFourierAmplitude f 0‖ ≤ r * I := by
    refine (norm_thermalFourierAmplitude_sub_origin_le hf hm _).trans ?_
    rw [← momentumEuclideanNorm_eq_norm_toLp, show
      momentumEuclideanNorm (momentumGridPoint (thermalMomentumMesh b.side) j) = momentumNorm b.side j from rfl]
    exact mul_le_mul_of_nonneg_right ((mem_weylLowModes b.side r j).mp j.property) hI
  have hF (z : EuclideanSpace ℂ S × EuclideanSpace ℂ T) :
      F z.1 = husimiSplitCharacteristic S T (fun j ↦ weylProbeCoefficient b.side f j) (fun _ ↦ 0) z := by
    unfold F husimiSplitCharacteristic
    simp only [mul_zero, Finset.sum_const_zero, add_zero, Complex.im_sum, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  rw [integral_congr_ae (Eventually.of_forall hF)]
  simp only [husimiLowFieldCharacteristic]
  have hsub := s.norm_integral_husimiSplitCharacteristic_low_sub_le hs S T _ _ (fun _ ↦ 0)
    (mul_nonneg hr hI) hc
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at hsub
  refine hsub.trans ?_
  have h := weylLowModes_card_div_volume_le b.side r
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hr hI)
  apply Real.sqrt_le_sqrt
  rw [add_div]
  exact add_le_add_right h _

end
end BoseEinstein



