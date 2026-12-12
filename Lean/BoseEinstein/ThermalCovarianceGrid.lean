import BoseEinstein.IdealAnnulusContinuum

/-!
# Cell integrals on the momentum lattice

A finitely supported lattice weight is extended as a constant on each
half-open grid cell. A nonzero lattice sample controls the length of all
points in its cell, including on cells adjacent to the origin.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

private def thermalGridCell (h : ℝ) (k : Mode) : Set (Fin 3 → ℝ) :=
  univ.pi (fun j ↦ Ico (h * (k j : ℝ)) (h * ((k j : ℝ) + 1)))

private theorem measurableSet_thermalGridCell (h : ℝ) (k : Mode) :
    MeasurableSet (thermalGridCell h k) :=
  MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ico)

private theorem mem_thermalGridCell_iff {h : ℝ} (hh : 0 < h) (k : Mode) (x : Fin 3 → ℝ) :
    x ∈ thermalGridCell h k ↔ momentumGridIndex h x = k := by
  rw [thermalGridCell, mem_univ_pi, funext_iff]
  refine forall_congr' (fun j ↦ ?_)
  change h * (k j : ℝ) ≤ x j ∧ x j < h * ((k j : ℝ) + 1) ↔ ⌊x j / h⌋ = k j
  rw [Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh, mul_comm h (k j : ℝ),
    mul_comm h ((k j : ℝ) + 1)]

private theorem volume_thermalGridCell {h : ℝ} (hh : 0 < h) (k : Mode) :
    volume (thermalGridCell h k) = ENNReal.ofReal (h ^ 3) := by
  rw [thermalGridCell, volume_pi_pi]
  have hv (j : Fin 3) :
      (volume : Measure ℝ) (Ico (h * (k j : ℝ)) (h * ((k j : ℝ) + 1))) = ENNReal.ofReal h := by
    rw [Real.volume_Ico]
    congr 1
    ring
  simp only [hv, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hh.le]

/-- Extend finitely many lattice values as constants on their corresponding cells. -/
def momentumGridStep (h : ℝ) (A : Finset Mode) (a : Mode → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  if momentumGridIndex h x ∈ A then a (momentumGridIndex h x) else 0

private theorem momentumGridStep_eq_sum {h : ℝ} (hh : 0 < h) (A : Finset Mode) (a : Mode → ℝ) :
    momentumGridStep h A a = fun x ↦ ∑ k ∈ A, (thermalGridCell h k).indicator (fun _ ↦ a k) x := by
  classical
  funext x
  by_cases hx : momentumGridIndex h x ∈ A
  · rw [momentumGridStep, ite_eq_left hx, Finset.sum_eq_single_of_mem (momentumGridIndex h x) hx]
    · rw [indicator_of_mem ((mem_thermalGridCell_iff hh _ _).2 rfl)]
    · intro k _ hk
      rw [indicator_of_notMem (fun hmem ↦ hk (((mem_thermalGridCell_iff hh k x).1 hmem).symm))]
  · rw [momentumGridStep, ite_eq_right hx, Finset.sum_eq_zero]
    intro k hk
    rw [indicator_of_notMem (fun hmem ↦ hx (((mem_thermalGridCell_iff hh k x).1 hmem).symm ▸ hk))]

private theorem integrable_thermalGridCell {h : ℝ} (hh : 0 < h) (a : Mode → ℝ) (k : Mode) :
    Integrable ((thermalGridCell h k).indicator (fun _ ↦ a k)) volume :=
  (integrableOn_const (by rw [volume_thermalGridCell hh]; exact ENNReal.ofReal_ne_top)).integrable_indicator
    (measurableSet_thermalGridCell h k)

theorem integrable_momentumGridStep {h : ℝ} (hh : 0 < h) (A : Finset Mode) (a : Mode → ℝ) :
    Integrable (momentumGridStep h A a) volume := by
  rw [momentumGridStep_eq_sum hh]
  exact integrable_finsetSum A (fun k _ ↦ integrable_thermalGridCell hh a k)

theorem integral_momentumGridStep {h : ℝ} (hh : 0 < h) (A : Finset Mode) (a : Mode → ℝ) :
    (∫ x, momentumGridStep h A a x) = h ^ 3 * ∑ k ∈ A, a k := by
  rw [momentumGridStep_eq_sum hh, integral_finsetSum A (fun k _ ↦ integrable_thermalGridCell hh a k),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_indicator (measurableSet_thermalGridCell h k), setIntegral_const, measureReal_def,
    volume_thermalGridCell hh, ENNReal.toReal_ofReal (pow_nonneg hh.le _), smul_eq_mul]

theorem mesh_le_norm_momentumGridPoint {h : ℝ} (hh : 0 < h) {k : Mode} (hk : k ≠ 0) :
    h ≤ ‖momentumGridPoint h k‖ := by
  obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
    by_contra! hzero
    exact hk (funext hzero)
  have hAbs : (1 : ℝ) ≤ |(k j : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |k j| by
      by_cases hnonneg : 0 ≤ k j
      · rw [abs_of_nonneg hnonneg]
        omega
      · rw [abs_of_nonpos (le_of_not_ge hnonneg)]
        omega)
  calc
    h = h * 1 := (mul_one h).symm
    _ ≤ h * |(k j : ℝ)| := mul_le_mul_of_nonneg_left hAbs hh.le
    _ = ‖momentumGridPoint h k j‖ := by
      rw [momentumGridPoint, Real.norm_eq_abs, abs_mul, abs_of_pos hh]
    _ ≤ _ := norm_le_pi_norm _ j

/-- For any nonzero sample, the squared Euclidean length anywhere in the
cell is at most twelve times the squared length of its lattice point. -/
theorem momentumEuclideanNorm_sq_le_grid_sample {h : ℝ} (hh : 0 < h) (x : Fin 3 → ℝ)
    (hk : momentumGridIndex h x ≠ 0) :
    momentumEuclideanNorm x ^ 2 ≤
      12 * momentumEuclideanNorm (momentumGridPoint h (momentumGridIndex h x)) ^ 2 := by
  let y := momentumGridPoint h (momentumGridIndex h x)
  have hmesh : h ≤ ‖y‖ := mesh_le_norm_momentumGridPoint hh hk
  have hclose : ‖y - x‖ ≤ h := norm_momentumGridPoint_sub_le hh x
  have hx : ‖x‖ ≤ 2 * ‖y‖ := by
    calc
      ‖x‖ = ‖x - y + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ 2 * ‖y‖ := by rw [norm_sub_rev]; linarith
  have hcoord (j : Fin 3) : x j ^ 2 ≤ (2 * momentumEuclideanNorm y) ^ 2 := by
    rw [← sq_abs (x j)]
    apply pow_le_pow_left₀ (abs_nonneg _ ) _ 2
    calc
      |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j
      _ ≤ 2 * ‖y‖ := hx
      _ ≤ 2 * momentumEuclideanNorm y :=
        mul_le_mul_of_nonneg_left (coordinate_supNorm_le_momentumEuclideanNorm y) (by norm_num)
  rw [momentumEuclideanNorm, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))]
  calc
    _ ≤ ∑ _j : Fin 3, (2 * momentumEuclideanNorm y) ^ 2 := Finset.sum_le_sum (fun j _ ↦ hcoord j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Momentum cell samples converge to their arguments as the mesh vanishes. -/
theorem tendsto_momentumGridPoint_index {ι : Type*} {l : Filter ι} {h : ι → ℝ}
    (hh : ∀ i, 0 < h i) (ht : Tendsto h l (𝓝 0)) (x : Fin 3 → ℝ) :
    Tendsto (fun i ↦ momentumGridPoint (h i) (momentumGridIndex (h i) x)) l (𝓝 x) := by
  refine Metric.tendsto_nhds.2 (fun ε hε ↦ ?_)
  filter_upwards [(tendsto_order.1 ht).2 ε hε] with i hi
  rw [dist_eq_norm]
  exact (norm_momentumGridPoint_sub_le (hh i) x).trans_lt hi

end
end BoseEinstein
