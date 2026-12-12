import BoseEinstein.OpenCycleEndpointAverage
import BoseEinstein.TorusUniformMesh

/-!
# Density from kernels on trimmed fine sites

Trimming the cells leaves the same volume fraction at each site.
Averaging over distinct retained site pairs gives the sixth-power
volume factor, with an error bounded by one site's mass.
-/

namespace BoseEinstein

open MeasureTheory Set

open scoped ENNReal

noncomputable section

theorem uniformInsertedRoot_torusTrimmedMeshCell (L : SideLength) {m : ℕ} (hm : 0 < m)
    (i : Fin 3 → Fin m) {w : ℝ} (hw : 0 ≤ w) (hw₁ : w ≤ 1 / 2) :
    uniformInsertedRoot L (torusTrimmedMeshCell L i w) =
      ENNReal.ofReal ((1 - 2 * w) ^ 3 / (m : ℝ) ^ 3) := by
  have hL : 0 < L.val ^ 3 := pow_pos L.property _
  have hm₀ : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  rw [uniformInsertedRoot, Measure.smul_apply, smul_eq_mul, volume_torusTrimmedMeshCell L hm i hw hw₁,
    ← ENNReal.ofReal_inv_of_pos hL, ← ENNReal.ofReal_mul (inv_nonneg.mpr hL.le)]
  congr 1
  rw [torusMeshWidth]
  field_simp [L.property.ne', hm₀]

set_option maxHeartbeats 650000 in
/-- The omitted same-site contribution costs at most the inverse cube
of the number of mesh intervals per direction. -/
theorem canonicalCondensateDensity_ge_of_trimmedMeshKernel
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    (root : Fin b.particles) {m : ℕ} (hm : 0 < m) {w c : ℝ} (hw : 0 ≤ w) (hw₁ : w ≤ 1 / 2) (hc : 0 ≤ c) :
    let μ := uniformInsertedRoot b.side
    let Q (i : Fin 3 → Fin m) := torusTrimmedMeshCell b.side i w
    let K (p : Torus b.side × Torus b.side) := canonicalOpenCycleKernel b v T p.1 p.2
    (∀ i j, i ≠ j → ENNReal.ofReal c * (μ (Q i) * μ (Q j)) ≤
      ∫⁻ p in Q i ×ˢ Q j, K p ∂μ.prod μ) →
    c * ((1 - 2 * w) ^ 6 - 1 / (m : ℝ) ^ 3) ≤ condensateDensity (canonicalOccupationLaw v) b T := by
  classical
  intro μ Q K hLower
  let r := 1 - 2 * w
  have hr : 0 ≤ r := by dsimp only [r]; linarith
  have hr₁ : r ≤ 1 := by dsimp only [r]; linarith
  have hr3 : r ^ 3 ≤ 1 := pow_le_one₀ hr hr₁
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hV (i : Fin 3 → Fin m) : (μ (Q i)).toReal = r ^ 3 / (m : ℝ) ^ 3 := by
    have h := uniformInsertedRoot_torusTrimmedMeshCell b.side hm i hw hw₁
    change μ (Q i) = ENNReal.ofReal (r ^ 3 / (m : ℝ) ^ 3) at h
    rw [h, ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hr _) (pow_nonneg hm₀.le _))]
  have hSum : (∑ i, (μ (Q i)).toReal) = r ^ 3 := by
    simp only [hV, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    exact mul_div_cancel₀ _ (pow_ne_zero _ hm₀.ne')
  have hMax (i : Fin 3 → Fin m) : (μ (Q i)).toReal ≤ 1 / (m : ℝ) ^ 3 := by
    rw [hV]
    exact div_le_div_of_nonneg_right hr3 (pow_nonneg hm₀.le _)
  have h0 := canonicalCondensateDensity_ge_of_distinctSiteKernel b v T hZ root Q
    (fun i ↦ measurableSet_torusTrimmedMeshCell b.side i w) (pairwise_disjoint_torusTrimmedMeshCell b.side hm hw)
    hc (pow_nonneg hr 3) (by positivity : 0 ≤ 1 / (m : ℝ) ^ 3)
    hSum.ge (hSum.trans_le hr3) hMax hLower
  exact (show c * ((1 - 2 * w) ^ 6 - 1 / (m : ℝ) ^ 3) = c * ((r ^ 3) ^ 2 - 1 / (m : ℝ) ^ 3) by
    dsimp only [r]
    ring).le.trans h0

end
end BoseEinstein
