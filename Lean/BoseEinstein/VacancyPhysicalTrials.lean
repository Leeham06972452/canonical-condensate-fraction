import BoseEinstein.VacancyRadialProduct

/-!
# Radial cutoff trials for hard spheres

The energy correction of the localized eigenvectors is bounded by a
constant times the particle count for a separated grid of sites.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
universe u

/-- A hard-sphere eigenfunction localized away from the selected hole. -/
def radialVacancyEigenTrial (b : Box) (a : {a : ℝ // 0 < a})
    (hL : 6 * a.val < b.side.val) (z : Torus b.side) (i : HardSphereEigenIndex b a) :
    hilbertFormDomain b (.hardSphere a) :=
  multiplyHilbertForm b (.hardSphere a) (radialVacancyProduct b a.val z) (radialVacancyProduct_memLp b a.val z)
    (radialVacancyProductPartial b a.val z) (radialVacancyProductPartial_memLp b a.property hL z)
    (contDiff_radialVacancyProduct_lift b a.property hL z)
    (coordinateDerivative_radialVacancyProduct b a.property hL z)
    (radialVacancyProduct_relabel b a.val z) (hardSphereEigenform b a i)

/-- The squared norm supplying the weight of one vacancy trial. -/
def radialVacancyEigenMass (b : Box) (a : {a : ℝ // 0 < a})
    (z : Torus b.side) (i : HardSphereEigenIndex b a) : ℝ :=
  ‖boundedRealMultiplication (radialVacancyProduct b a.val z) (radialVacancyProduct_memLp b a.val z)
    (hardSphereEigenvector b a i).val‖ ^ 2

/-- The kinetic correction from differentiating the trial cutoff. -/
def radialVacancyEigenError (b : Box) (a : {a : ℝ // 0 < a}) (hL : 6 * a.val < b.side.val)
    (z : Torus b.side) (i : HardSphereEigenIndex b a) : ℝ :=
  ∑ p : Direction b, ‖boundedRealMultiplication (radialVacancyProductPartial b a.val z p)
    (radialVacancyProductPartial_memLp b a.property hL z p) (hardSphereEigenvector b a i).val‖ ^ 2

theorem quadraticEnergy_radialVacancyEigenTrial (b : Box) (a : {a : ℝ // 0 < a})
    (hL : 6 * a.val < b.side.val) (z : Torus b.side) (i : HardSphereEigenIndex b a) :
    quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b (radialVacancyEigenTrial b a hL z i).val) =
      hardSphereEigenenergy b a i * radialVacancyEigenMass b a z i + radialVacancyEigenError b a hL z i := by
  have h := radialVacancyProduct_eigenEnergy b a hL i z
  rw [radialVacancyEigenTrial, hilbertJetEquiv_multiplyHilbertForm]
  have hU := congrArg (fun ψ : HardSphereL2 b a.val ↦ ψ.val.val) (hardSphereFormEmbedding_hardSphereEigenform b a i)
  change (hilbertJetEquiv b (hardSphereEigenform b a i).val).1 = (hardSphereEigenvector b a i).val at hU
  unfold radialVacancyEigenMass radialVacancyEigenError
  rw [← hU]
  exact h

private theorem radialVacancyCutoff_separated {I : Type*} (L : SideLength) {a : ℝ} (ha : 0 < a)
    (z : I → Torus L) (hSep : ∀ i k, i ≠ k → 10 * a ≤ torusDistance L (z i) (z k)) :
    ∀ x i k, i ≠ k → torusVacancyCutoff L a (z i) x < 1 → torusVacancyCutoff L a (z k) x = 1 := by
  intro x i k hik hx
  apply torusVacancyCutoff_eq_one L ha
  have hNear : torusDistance L x (z i) < 3 * a := by
    by_contra! h
    exact (ne_of_lt hx) (torusVacancyCutoff_eq_one L ha h)
  have hTri := torusDistance_triangle L (z i) x (z k)
  rw [torusDistance_comm L (z i) x] at hTri
  linarith [hSep i k hik]

/-- The total mass of a normalized eigenvector across the holes is
at least the site count minus the particle count. -/
theorem sum_radialVacancyEigenMass_ge {I : Type*} [Fintype I] (b : Box) (a : {a : ℝ // 0 < a})
    (z : I → Torus b.side) (hSep : ∀ i k, i ≠ k → 10 * a.val ≤ torusDistance b.side (z i) (z k))
    (j : HardSphereEigenIndex b a) :
    (Fintype.card I : ℝ) - b.particles ≤ ∑ i, radialVacancyEigenMass b a (z i) j :=
  sum_norm_sq_vacancyProductCutoff_ge b (fun i ↦ torusVacancyCutoff b.side a.val (z i))
    (fun i ↦ (continuous_torusVacancyCutoff b.side a.val (z i)).measurable)
    (fun i ↦ torusVacancyCutoff_mem_Icc b.side a.val (z i))
    (radialVacancyCutoff_separated b.side a.property z hSep) (hardSphereEigenvector b a j).val
    ((orthonormal_hardSphereEigenvector b a).norm_eq_one j)

set_option maxHeartbeats 900000 in
/-- Summing the kinetic corrections uses at most one site derivative
per particle and Cartesian direction. -/
theorem exists_sum_radialVacancyEigenError_le :
    ∃ C > (0 : ℝ), ∀ {I : Type u} [Fintype I] (b : Box) (a : {a : ℝ // 0 < a})
      (hL : 6 * a.val < b.side.val) (z : I → Torus b.side)
      (_ : ∀ i k, i ≠ k → 10 * a.val ≤ torusDistance b.side (z i) (z k))
      (j : HardSphereEigenIndex b a),
      (∑ i, radialVacancyEigenError b a hL (z i) j) ≤ C / a.val ^ 2 * b.particles := by
  classical
  obtain ⟨K, hK, hGrad⟩ := exists_torusVacancyPartial_le
  refine ⟨3 * K ^ 2, by positivity, ?_⟩
  intro I _ b a hL z hSep j
  let μ := (volume : Measure (Configuration b))
  let ψ := (hardSphereEigenvector b a j).val
  let D (i : I) (p : Direction b) := radialVacancyProductPartial b a.val (z i) p
  let W := (K / a.val) ^ 2
  have hW : 0 ≤ W := sq_nonneg _
  have hBound (i : I) (p : Direction b) (X : Configuration b) : |D i p X| ≤ K / a.val := by
    have hC (k : Fin b.particles) := torusVacancyCutoff_mem_Icc b.side a.val (z i) (X k)
    have hp : (∏ k ∈ Finset.univ.erase p.1, torusVacancyCutoff b.side a.val (z i) (X k)) ∈ Icc (0 : ℝ) 1 :=
      ⟨Finset.prod_nonneg (fun k _ ↦ (hC k).1), Finset.prod_le_one₀ (fun k _ ↦ (hC k).1) (fun k _ ↦ (hC k).2)⟩
    unfold D radialVacancyProductPartial
    rw [abs_mul, abs_of_nonneg hp.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hp.2).trans (hGrad b.side a.property hL (z i) (X p.1) p.2)
  have hOne (X : Configuration b) (p : Direction b) : (∑ i, D i p X ^ 2) ≤ W := by
    by_cases h : ∃ i, torusDistance b.side (X p.1) (z i) ≤ 3 * a.val
    · obtain ⟨i, hi⟩ := h
      rw [Finset.sum_eq_single i]
      · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hBound i p X) 2
      · intro k _ hk
        have hFar : 3 * a.val < torusDistance b.side (X p.1) (z k) := by
          have hTri := torusDistance_triangle b.side (z i) (X p.1) (z k)
          rw [torusDistance_comm b.side (z i) (X p.1)] at hTri
          linarith [a.property, hSep i k hk.symm]
        simp only [D, radialVacancyProductPartial, torusVacancyPartial_eq_zero b.side a.property hL p.2 hFar,
          zero_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
      · simp
    · have hZero (i : I) : D i p X = 0 := by
        have hFar : 3 * a.val < torusDistance b.side (X p.1) (z i) := lt_of_not_ge (fun h' ↦ h ⟨i, h'⟩)
        simp only [D, radialVacancyProductPartial, torusVacancyPartial_eq_zero b.side a.property hL p.2 hFar, zero_mul]
      simpa only [hZero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), Finset.sum_const_zero] using hW
  have hψI : Integrable (fun X ↦ ‖ψ X‖ ^ 2) μ := (Lp.memLp ψ).integrable_norm_pow (by norm_num)
  have hψN : (∫ X, ‖ψ X‖ ^ 2 ∂μ) = 1 := by
    have h := norm_toLp_complex_sq (Lp.memLp ψ)
    rw [Lp.toLp_coeFn, show ‖ψ‖ = 1 from (orthonormal_hardSphereEigenvector b a).norm_eq_one j, one_pow] at h
    exact h.symm
  have hI (i : I) (p : Direction b) : Integrable (fun X ↦ D i p X ^ 2 * ‖ψ X‖ ^ 2) μ := by
    have hMeas : Measurable (D i p) := measurable_radialVacancyProductPartial b a.property hL (z i) p
    apply (hψI.const_mul W).mono' ((hMeas.pow_const 2).aestronglyMeasurable.mul hψI.aestronglyMeasurable)
    exact Eventually.of_forall fun X ↦ by
      change ‖D i p X ^ 2 * ‖ψ X‖ ^ 2‖ ≤ W * ‖ψ X‖ ^ 2
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hBound i p X) 2
  have hdir : (Fintype.card (Direction b) : ℝ) = 3 * b.particles := by
    simp only [Direction, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
  calc
    _ = ∑ p : Direction b, ∑ i, ∫ X, D i p X ^ 2 * ‖ψ X‖ ^ 2 ∂μ := by
      unfold radialVacancyEigenError
      simp only [norm_sq_boundedRealMultiplication_eq_integral]
      exact Finset.sum_comm
    _ = ∑ p : Direction b, ∫ X, ∑ i, D i p X ^ 2 * ‖ψ X‖ ^ 2 ∂μ := by
      simp_rw [integral_finsetSum _ (fun i _ ↦ hI i _)]
    _ ≤ ∑ _p : Direction b, ∫ X, W * ‖ψ X‖ ^ 2 ∂μ := by
      apply Finset.sum_le_sum
      intro p _
      apply integral_mono (integrable_finsetSum _ (fun i _ ↦ hI i p)) (hψI.const_mul W)
      intro X
      change (∑ i, D i p X ^ 2 * ‖ψ X‖ ^ 2) ≤ W * ‖ψ X‖ ^ 2
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hOne X p) (sq_nonneg _)
    _ = _ := by
      rw [integral_const_mul, hψN, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hdir]
      dsimp only [W]
      rw [div_pow]
      ring

end
end BoseEinstein
