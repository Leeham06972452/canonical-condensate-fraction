import BoseEinstein.CanonicalTerminalNeumannTail
import BoseEinstein.CuttingGibbsEnergy

/-! # The normalized vector mixture of the actual sharp-cut Gibbs columns -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace
open private cutBranchColumn hasSum_cutBranchColumn_norm_sq from BoseEinstein.CanonicalTerminalOccupationProjection
open private finite_cutNeumannCell finite_cutNeumannOutside from BoseEinstein.CanonicalTerminalNeumannColumns

noncomputable section

section Normalize

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def normalizeColumn (w : H) : H := ((‖w‖ : ℂ)⁻¹) • w

private theorem norm_normalizeColumn_le_one (w : H) : ‖normalizeColumn w‖ ≤ 1 := by
  rw [normalizeColumn, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  by_cases hw : ‖w‖ = 0
  · simp [hw]
  · rw [inv_mul_cancel₀ hw]

private theorem weighted_vectorExpectation_normalizeColumn (p : ℝ) (w : H) :
    ((p * ‖w‖ ^ 2 : ℝ) : ℂ) • vectorExpectation (normalizeColumn w) =
      (p : ℂ) • vectorExpectation w := by
  apply ContinuousLinearMap.ext
  intro A
  change ((p * ‖w‖ ^ 2 : ℝ) : ℂ) * ⟪normalizeColumn w, A (normalizeColumn w)⟫_ℂ =
    (p : ℂ) * ⟪w, A w⟫_ℂ
  by_cases hw : w = 0
  · simp [hw, normalizeColumn]
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
  rw [normalizeColumn, map_smul, inner_smul_left, inner_smul_right,
    map_inv₀, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
  field_simp

end Normalize

section Columns

variable (b : Box) (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l)
  (hSub : localHalfOpenCube o l ⊆ localHalfOpenCube 0 b.side.val)
  {J : Finset (Fin b.particles) → Type*}
  (B : ∀ S, HilbertBasis (J S) ℂ (Lp ℂ 2 (cutOutsideMeasure b S (localHalfOpenCube o l))))

include hl

set_option maxHeartbeats 950000 in
private theorem cartesianCutSpectralExpectation_exists_normalized_columnMixture {I : Type*}
    (p : I → ℝ) (ψ : I → ConfigurationL2 b) (hp : ∀ i, 0 ≤ p i) (hpS : HasSum p 1)
    (hψ : ∀ i, ‖ψ i‖ = 1) :
    ∃ (w : (Σ _ : I, Σ S : Finset (Fin b.particles), J S) → ℝ)
      (u : (Σ _ : I, Σ S : Finset (Fin b.particles), J S) → CartesianCutFock (localHalfOpenCube o l)),
      (∀ j, 0 ≤ w j) ∧ HasSum w 1 ∧ (∀ j, ‖u j‖ ≤ 1) ∧
      cartesianCutSpectralExpectation b (measurableSet_localHalfOpenCube o l) hSub B p ψ = mixedLocalExpectation w u := by
  let Q := localHalfOpenCube o l
  let hQ := measurableSet_localHalfOpenCube o l
  let F := CartesianCutFock Q
  let U := Σ S : Finset (Fin b.particles), J S
  let A (S : Finset (Fin b.particles)) := physicalCutNeumannBasis b S o hl
  let C (i : I) (z : U) : F := lp.single 2 z.1.card (cutBranchColumn b hQ hSub B (ψ i) z.1 z.2)
  let w (z : Σ _ : I, U) := p z.1 * ‖C z.1 z.2‖ ^ 2
  let u (z : Σ _ : I, U) := normalizeColumn (C z.1 z.2)
  have hS (i : I) (S : Finset (Fin b.particles)) :
      HasSum (fun j : J S ↦ ‖C i ⟨S, j⟩‖ ^ 2) (‖localCubeCutRestrict b S hQ hSub (ψ i)‖ ^ 2) := by
    simpa only [C, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)] using
      hasSum_cutBranchColumn_norm_sq b hQ hSub A B (ψ i) S
  have hBranch (i : I) : Summable (fun z : U ↦ ‖C i z‖ ^ 2) :=
    (summable_sigma_of_nonneg (fun _ ↦ sq_nonneg _)).2 ⟨fun S ↦ (hS i S).summable, (hasSum_fintype _).summable⟩
  have hBranchSum (i : I) : (∑' z : U, ‖C i z‖ ^ 2) = 1 := by
    rw [(hBranch i).tsum_sigma' (fun S ↦ (hS i S).summable)]
    simp_rw [(hS i _).tsum_eq]
    rw [tsum_fintype, sum_norm_localCubeCutRestrict_sq b hQ hSub, hψ i, one_pow]
  have hw (z : Σ _ : I, U) : 0 ≤ w z := mul_nonneg (hp _) (sq_nonneg _)
  have hwFold (i : I) : (∑' z : U, w ⟨i, z⟩) = p i := by
    change (∑' z : U, p i * ‖C i z‖ ^ 2) = _
    rw [tsum_mul_left, hBranchSum, mul_one]
  have hwS : Summable w := (summable_sigma_of_nonneg hw).2
    ⟨fun i ↦ (hBranch i).mul_left (p i), by simp_rw [hwFold]; exact hpS.summable⟩
  have hw1 : HasSum w 1 := by
    have h : (∑' z, w z) = 1 := by
      rw [hwS.tsum_sigma, show (fun i ↦ ∑' z : U, w ⟨i, z⟩) = p from funext hwFold, hpS.tsum_eq]
    exact h ▸ hwS.hasSum
  refine ⟨w, u, hw, hw1, fun z ↦ norm_normalizeColumn_le_one _, ?_⟩
  let G (i : I) (z : U) := vectorExpectation (C i z)
  have hG (i : I) : Summable (G i) :=
    Summable.of_norm_bounded (hBranch i) (fun z ↦ norm_vectorExpectation_le _)
  have hW : Summable (fun z : Σ _ : I, U ↦ (p z.1 : ℂ) • G z.1 z.2) := by
    apply Summable.of_norm_bounded hwS
    intro z
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hp z.1)]
    exact mul_le_mul_of_nonneg_left (norm_vectorExpectation_le _) (hp z.1)
  have hWave (i : I) : (∑' z : U, G i z) = cartesianCutWaveExpectation b hQ hSub B (ψ i) := by
    rw [(hG i).tsum_sigma, tsum_fintype]
    rfl
  have hN (z : Σ _ : I, U) : (w z : ℂ) • vectorExpectation (u z) = (p z.1 : ℂ) • G z.1 z.2 :=
    weighted_vectorExpectation_normalizeColumn (p z.1) (C z.1 z.2)
  change cartesianCutSpectralExpectation b hQ hSub B p ψ = ∑' z : Σ _ : I, U, (w z : ℂ) • vectorExpectation (u z)
  simp_rw [hN]
  change cartesianCutSpectralExpectation b hQ hSub B p ψ = ∑' z : Σ _ : I, U, (p z.1 : ℂ) • G z.1 z.2
  rw [hW.tsum_sigma]
  have hRow (i : I) : (∑' z : U, (p i : ℂ) • G i z) = (p i : ℂ) • cartesianCutWaveExpectation b hQ hSub B (ψ i) := by
    rw [Summable.tsum_const_smul _ (hG i), hWave]
  change (∑' i, (p i : ℂ) • cartesianCutWaveExpectation b hQ hSub B (ψ i)) = _
  exact tsum_congr fun i ↦ (hRow i).symm

set_option maxHeartbeats 950000 in
/-- The physical canonical sharp-cut state is a normalized mixture of its
actual reindexed spectator columns, for either interaction. -/
theorem canonicalCartesianCutExpectation_exists_normalized_columnMixture
    (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) :
    ∃ (I : Type) (w : (Σ _ : I, Σ S : Finset (Fin b.particles), J S) → ℝ)
      (u : (Σ _ : I, Σ S : Finset (Fin b.particles), J S) → CartesianCutFock (localHalfOpenCube o l)),
      (∀ j, 0 ≤ w j) ∧ HasSum w 1 ∧ (∀ j, ‖u j‖ ≤ 1) ∧
      canonicalCartesianCutExpectation b (measurableSet_localHalfOpenCube o l) hSub B v T = mixedLocalExpectation w u := by
  cases v with
  | bounded v =>
    refine ⟨BoundedEigenIndex b v, ?_⟩
    exact cartesianCutSpectralExpectation_exists_normalized_columnMixture b o hl hSub B
      (gibbsEnergyWeight (boundedEigenenergy b v) T) (fun i ↦ (boundedEigenbasis b v i).val)
      (fun i ↦ div_nonneg (boltzmannWeight_pos _ _ i).le hZ.le)
      (hasSum_gibbsEnergyWeight _ T hZ (boundedBoltzmannTrace b v T).1) (boundedEigenbasis b v).orthonormal.norm_eq_one
  | hardSphere a =>
    refine ⟨HardSphereEigenIndex b a, ?_⟩
    exact cartesianCutSpectralExpectation_exists_normalized_columnMixture b o hl hSub B
      (gibbsEnergyWeight (hardSphereEigenenergy b a) T) (fun i ↦ (hardSphereEigenvector b a i).val)
      (fun i ↦ div_nonneg (boltzmannWeight_pos _ _ i).le hZ.le)
      (hasSum_gibbsEnergyWeight _ T hZ (hardSphereBoltzmannTrace b a T).1)
      (orthonormal_hardSphereEigenvector b a).norm_eq_one

end Columns
end
end BoseEinstein
