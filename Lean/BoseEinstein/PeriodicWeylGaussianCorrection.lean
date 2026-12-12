import BoseEinstein.PeriodicWeylHusimiFactorization

/-!
# Exact separation of vacuum and thermal Gaussian corrections
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology

noncomputable section

/-- The Husimi noise strength of all low Fourier modes of a probe. -/
def weylLowProbeNormSq (L : SideLength) (r : ℝ) (f : Position → ℂ) : ℝ :=
  ∑ k ∈ weylLowModes L r, ‖weylProbeCoefficient L f k‖ ^ 2

/-- The low measurement noise is uniform even when its radius is no larger
than one periodic lattice spacing. -/
theorem weylLowProbeNormSq_le (L : SideLength) (r : ℝ) (f : Position → ℂ) :
    weylLowProbeNormSq L r f ≤
      (5 * max r (thermalMomentumMesh L) / (2 * Real.pi)) ^ 3 * (∫ x, ‖f x‖) ^ 2 := by
  calc
    _ ≤ ∑ k ∈ weylLowModes L r, (∫ x, ‖f x‖) ^ 2 / L.val ^ 3 :=
      Finset.sum_le_sum (fun k _ ↦ by
        rw [norm_weylProbeCoefficient_sq]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          (norm_thermalFourierAmplitude_le f _) 2) (pow_nonneg L.property.le _))
    _ = ((weylLowModes L r).card : ℝ) / L.val ^ 3 * (∫ x, ‖f x‖) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (weylLowModes_card_div_volume_le L r) (sq_nonneg _)

/-- In the physical finite-cutoff Bose characteristic the annular Husimi
noise cancels against half the total Weyl correction, leaving the vacuum
half norm and only the remaining low measurement variance. -/
theorem periodicWeyl_gaussian_correction (L : SideLength) (β m r P : ℝ) (f : Position → ℂ) :
    let A := weylLowModes L r ∪ thermalAnnulusModes L r P
    let α := WithLp.toLp 2 (fun j : A ↦ weylProbeCoefficient L f j)
    let B := ∑ j : A, ‖weylProbeCoefficient L f j‖ ^ 2
    let C := thermalWeylCovariance L β m r P (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)
    Complex.exp (⟪α, α⟫_ℂ / 2) * (Real.exp (-weylAnnulusProbeNormSq L r P f - C) : ℂ) =
      (Real.exp (-B / 2 + weylLowProbeNormSq L r f - C) : ℂ) := by
  intro A α B C
  let S := weylLowModes L r
  let T := thermalAnnulusModes L r P
  have hST : Disjoint S T := disjoint_weylLowModes_thermalAnnulusModes L r P
  have hB : B = weylLowProbeNormSq L r f + weylAnnulusProbeNormSq L r P f := by
    change (∑ j : (S ∪ T : Finset Mode), ‖weylProbeCoefficient L f j‖ ^ 2) =
      (∑ j ∈ S, ‖weylProbeCoefficient L f j‖ ^ 2) + ∑ j ∈ T, ‖weylProbeCoefficient L f j‖ ^ 2
    exact (Finset.sum_coe_sort (S ∪ T) (fun k : Mode ↦ ‖weylProbeCoefficient L f k‖ ^ 2)).trans
      (Finset.sum_union hST)
  have hNorm : ‖α‖ ^ 2 = B := by rw [PiLp.norm_sq_eq_of_L2]
  have hInner : ⟪α, α⟫_ℂ / 2 = ((B / 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat]
    congr 1
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    simpa only [Complex.ofReal_pow] using congrArg Complex.ofReal hNorm
  rw [hInner, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  linarith only [hB]

/-- The low-mode Husimi correction disappears as both the momentum radius
and the periodic lattice spacing tend to zero. -/
theorem tendsto_weylLowProbeNormSq {ι : Type*} {F : Filter ι} {L : ι → SideLength} {r : ι → ℝ}
    (hL : Tendsto (fun i ↦ (L i).val) F atTop) (hr : Tendsto r F (𝓝 0)) (f : Position → ℂ) :
    Tendsto (fun i ↦ weylLowProbeNormSq (L i) (r i) f) F (𝓝 0) := by
  have hmesh : Tendsto (fun i ↦ thermalMomentumMesh (L i)) F (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hL).const_mul (2 * Real.pi)
    simpa only [thermalMomentumMesh, div_eq_mul_inv, mul_zero, Function.comp_apply] using h
  have hmax : Tendsto (fun i ↦ max (r i) (thermalMomentumMesh (L i))) F (𝓝 0) := by
    simpa only [max_self] using hr.max hmesh
  have hU : Tendsto (fun i ↦ (5 * max (r i) (thermalMomentumMesh (L i)) / (2 * Real.pi)) ^ 3 *
      (∫ x, ‖f x‖) ^ 2) F (𝓝 0) := by
    have h := ((((hmax.const_mul 5).div_const (2 * Real.pi)).pow 3).mul_const ((∫ x, ‖f x‖) ^ 2))
    simpa only [mul_zero, zero_div, zero_pow (by norm_num : (3 : ℕ) ≠ 0), zero_mul] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU
    (fun i ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (fun i ↦ weylLowProbeNormSq_le _ _ _)

end
end BoseEinstein





