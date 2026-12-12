import BoseEinstein.CanonicalTerminalTotalCountLimit

/-! # The bounded-interaction Gibbs position law at the terminal cut -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

private theorem countable_boundedEigenIndex (b : Box) (v : BoundedRepulsion) :
    Countable (BoundedEigenIndex b v) := by
  let T : Temperature := ⟨1, zero_lt_one⟩
  let p := boltzmannWeight (boundedEigenenergy b v) T
  have hP : Summable p := (boundedBoltzmannTrace b v T).1
  have hu : Function.support p = univ :=
    Set.eq_univ_of_forall (fun i ↦ (boltzmannWeight_pos (boundedEigenenergy b v) T i).ne')
  exact Set.countable_univ_iff.mp (hu ▸ hP.countable_support)

set_option maxHeartbeats 650000 in
private theorem heatDiagonalDensity_bounded_hasSum_ae (b : Box) (v : BoundedRepulsion)
    (T : Temperature) :
    ∀ᵐ X ∂(volume : Measure (Configuration b)),
      HasSum (fun i ↦ boltzmannWeight (boundedEigenenergy b v) T i *
        ‖(boundedEigenbasis b v i).val X‖ ^ 2)
        (heatDiagonalDensity b (.bounded v) (T.val⁻¹ / 2) X) := by
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  let _ := countable_boundedEigenIndex b v
  let B := boundedEigenbasis b v
  have hCoeff (i : BoundedEigenIndex b v) :
      ∀ᵐ X ∂(volume : Measure (Configuration b)),
        ⟪projectedHeatKernelRow b (.bounded v) ht X, B i⟫_ℂ =
          (Real.exp (-t * boundedEigenenergy b v i) : ℂ) * (B i).val X := by
    let f := B i
    let z : ℂ := Real.exp (-t * boundedEigenenergy b v i)
    have hE : labelledHeat b (.bounded v) t ht f.val = z • f.val := by
      rw [labelledHeat, ← softConfigurationHeat_of_nonneg b v ht.le]
      exact softConfigurationHeat_boundedEigenbasis b v ht.le i
    filter_upwards [labelledHeat_ae_inner_heatKernelRow b (.bounded v) ht f.val,
      Lp.coeFn_smul z f.val] with X hX hZ
    change ⟪projectedHeatKernelRow b (.bounded v) ht X, f⟫_ℂ = z * f.val X
    rw [projectedHeatKernelRow, (bosonicSubmodule b).inner_orthogonalProjectionOnto_eq_of_mem_right,
      ← hX, hE]
    exact hZ
  filter_upwards [ae_all_iff.mpr hCoeff] with X hX
  let r := projectedHeatKernelRow b (.bounded v) ht X
  have hSum := (B.hasSum_inner_mul_inner r r).mapL Complex.reCLM
  rw [heatDiagonalDensity_eq_norm_sq b (.bounded v) ht X]
  convert hSum using 1
  · funext i
    change _ = Complex.re (⟪r, B i⟫_ℂ * ⟪B i, r⟫_ℂ)
    rw [← inner_conj_symm (B i) r, hX]
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
    congr 1
    simp only [boltzmannWeight, Nat.cast_ofNat, div_eq_mul_inv, t]
    congr 1
    ring
  · exact (inner_self_eq_norm_sq (𝕜 := ℂ) r).symm

/-- The normalized Feynman–Kac position marginal is the spectral spatial
mixture of the bounded-repulsion Hamiltonian. -/
theorem canonicalHalfPositionMeasure_bounded_eq_spectralSpatialMeasure (b : Box)
    (v : BoundedRepulsion) (T : Temperature) :
    canonicalHalfPositionMeasure b (.bounded v) T =
      spectralSpatialMeasure
        (fun i ↦ boltzmannWeight (boundedEigenenergy b v) T i /
          interactionPartitionFunction b (.bounded v) T)
        (fun i ↦ (boundedEigenbasis b v i).val) := by
  let _ := countable_boundedEigenIndex b v
  let Z := interactionPartitionFunction b (.bounded v) T
  have hZ : 0 < Z := boundedPartitionFunction_pos b v T
  let F (i : BoundedEigenIndex b v) (X : Configuration b) :=
    boltzmannWeight (boundedEigenenergy b v) T i * ‖(boundedEigenbasis b v i).val X‖ ^ 2
  let G (i : BoundedEigenIndex b v) (X : Configuration b) := ENNReal.ofReal (Z⁻¹ * F i X)
  have hG (i : BoundedEigenIndex b v) : Measurable (G i) :=
    (((Lp.stronglyMeasurable (boundedEigenbasis b v i).val).measurable.norm.pow_const 2
      |>.const_mul _).const_mul _).ennreal_ofReal
  have hEq (i : BoundedEigenIndex b v) (X : Configuration b) :
      ENNReal.ofReal (boltzmannWeight (boundedEigenenergy b v) T i / Z *
          ‖(boundedEigenbasis b v i).val X‖ ^ 2) = G i X := by
    congr 1
    simp only [F, div_eq_mul_inv]
    ring
  unfold spectralSpatialMeasure
  change canonicalHalfPositionMeasure b (.bounded v) T = Measure.sum (fun i ↦
    volume.withDensity (fun X ↦ ENNReal.ofReal (boltzmannWeight (boundedEigenenergy b v) T i / Z *
          ‖(boundedEigenbasis b v i).val X‖ ^ 2)))
  simp_rw [hEq]
  rw [canonicalHalfPositionMeasure, ← withDensity_tsum hG]
  apply withDensity_congr_ae
  filter_upwards [heatDiagonalDensity_bounded_hasSum_ae b v T] with X hX
  have h := hX.mul_left Z⁻¹
  rw [ENNReal.tsum_apply]
  change canonicalHalfPositionDensity b (.bounded v) T X = ∑' i, ENNReal.ofReal (Z⁻¹ * F i X)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (inv_nonneg.mpr hZ.le)
      (mul_nonneg (boltzmannWeight_pos (boundedEigenenergy b v) T i).le (sq_nonneg _)))
      h.summable, h.tsum_eq]
  change (ENNReal.ofReal Z)⁻¹ * ENNReal.ofReal _ = ENNReal.ofReal (Z⁻¹ * _)
  rw [← ENNReal.ofReal_inv_of_pos hZ]
  exact (ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)).symm

/-- Exact probabilities of the terminal particle number for bounded
repulsion, as the spectral Gibbs means of position projections. -/
theorem canonicalTerminalNumberLaw_bounded_apply (b : Box) (v : BoundedRepulsion)
    (T : Temperature) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) (j : ℕ) :
    canonicalTerminalNumberLaw b (.bounded v) T Q {j} =
      ENNReal.ofReal (∑' i, (boltzmannWeight (boundedEigenenergy b v) T i /
        interactionPartitionFunction b (.bounded v) T) *
          ∫ X in {X | localNumber Q X = j}, ‖(boundedEigenbasis b v i).val X‖ ^ 2) := by
  let Z := interactionPartitionFunction b (.bounded v) T
  have hZ : 0 < Z := boundedPartitionFunction_pos b v T
  let w (i : BoundedEigenIndex b v) := boltzmannWeight (boundedEigenenergy b v) T i / Z
  let ψ (i : BoundedEigenIndex b v) := (boundedEigenbasis b v i).val
  rw [canonicalTerminalNumberLaw, Measure.map_apply (measurable_localNumber hQ)
    (measurableSet_singleton j), canonicalHalfPositionMeasure_bounded_eq_spectralSpatialMeasure b v T]
  apply spectralSpatialMeasure_apply w ψ (fun i ↦ div_nonneg
    (boltzmannWeight_pos (boundedEigenenergy b v) T i).le hZ.le) _
    (measurable_localNumber hQ (measurableSet_singleton j))
  have hNorm (i : BoundedEigenIndex b v) : ‖ψ i‖ = 1 :=
    (boundedEigenbasis b v).orthonormal.norm_eq_one i
  simp only [hNorm, one_pow, mul_one, w]
  exact (boundedBoltzmannTrace b v T).1.div_const Z

end
end BoseEinstein
