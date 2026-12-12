import BoseEinstein.CuttingSlabGrid
import BoseEinstein.CuttingSectorApproximation

/-!
# Rounding sector weights into whole cells in a slab
-/

namespace BoseEinstein

open Filter
open scoped Topology

noncomputable section

/-- Cumulative starting fraction of a slab in an ordered collection. -/
def cuttingSlabStart {k : ℕ} (fraction : Fin k → ℝ) (i : Fin k) : ℝ :=
  ∑ j ∈ Finset.Iio i, fraction j

theorem cuttingSlabStart_nonneg {k : ℕ} {fraction : Fin k → ℝ} (h : ∀ i, 0 ≤ fraction i) (i : Fin k) :
    0 ≤ cuttingSlabStart fraction i :=
  Finset.sum_nonneg (fun j _ ↦ h j)

private theorem cuttingSlabStart_add_eq_sum {k : ℕ} (fraction : Fin k → ℝ) (i : Fin k) :
    cuttingSlabStart fraction i + fraction i = ∑ j ∈ insert i (Finset.Iio i), fraction j := by
  rw [Finset.sum_insert (by simp)]
  exact add_comm _ _

theorem cuttingSlabStart_add_le_total {k : ℕ} {fraction : Fin k → ℝ} (h : ∀ i, 0 ≤ fraction i) (i : Fin k) :
    cuttingSlabStart fraction i + fraction i ≤ ∑ j, fraction j := by
  rw [cuttingSlabStart_add_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ ↦ h j)

theorem cuttingSlabStart_ordered {k : ℕ} {fraction : Fin k → ℝ} (h : ∀ i, 0 ≤ fraction i)
    {i j : Fin k} (hij : i < j) : cuttingSlabStart fraction i + fraction i ≤ cuttingSlabStart fraction j := by
  rw [cuttingSlabStart_add_eq_sum, cuttingSlabStart]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ ↦ h p)
  intro p hp
  rcases Finset.mem_insert.1 hp with rfl | hp
  · exact Finset.mem_Iio.2 hij
  · exact Finset.mem_Iio.2 ((Finset.mem_Iio.1 hp).trans hij)

set_option maxHeartbeats 650000 in
/-- Assigning whole cells in the prescribed sector proportions gives the
same limiting particle density and free energy as the sector mixture. -/
theorem eventually_exists_cuttingSlab_sectorAllocation {I : Type*} [Fintype I] (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (number cost : I → ℝ)
    {fraction s gap η : ℝ} (hfrac : 0 ≤ fraction) (hP : 0 < s + gap) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∃ n : I → ℕ,
      (∑ i, n i) ≤ Fintype.card (CuttingSlabGrid L fraction s gap) ∧
      |(∑ i, (n i : ℝ) * number i) / L ^ 3 -
        fraction / (s + gap) ^ 3 * ∑ i, p i * number i| ≤ η ∧
      |(∑ i, (n i : ℝ) * cost i) / L ^ 3 -
        fraction / (s + gap) ^ 3 * ∑ i, p i * cost i| ≤ η := by
  let M (L : ℝ) := Fintype.card (CuttingSlabGrid L fraction s gap)
  let z := fraction / (s + gap) ^ 3
  have hM : Tendsto (fun L : ℝ ↦ (M L : ℝ) / L ^ 3) atTop (𝓝 z) :=
    tendsto_cuttingSlabGrid_card_div_volume hfrac hP
  have hInv : Tendsto (fun L : ℝ ↦ (L ^ 3)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0))
  have hNear (f : I → ℝ) : ∀ᶠ L : ℝ in atTop,
      |((M L : ℝ) / L ^ 3) * ∑ i, p i * f i - z * ∑ i, p i * f i| < η / 2 := by
    let t := ∑ i, p i * f i
    have h := Metric.tendsto_nhds.1 (hM.mul_const t) (η / 2) (by positivity)
    simpa only [Real.dist_eq] using h
  have hRound (f : I → ℝ) : ∀ᶠ L : ℝ in atTop, (∑ i, |f i|) / L ^ 3 < η / 2 := by
    have h : Tendsto (fun L : ℝ ↦ (∑ i, |f i|) / L ^ 3) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul (∑ i, |f i|)
    exact (tendsto_order.1 h).2 _ (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hNear number, hNear cost, hRound number, hRound cost]
    with L hL hN hC hRN hRC
  obtain ⟨n, hCap, _, hε⟩ := exists_rounded_sector_cell_counts p hp hp₁ (M L)
  have hLocal (f : I → ℝ) :
      |(∑ i, (n i : ℝ) * f i) / L ^ 3 - (M L : ℝ) / L ^ 3 * ∑ i, p i * f i| ≤
        (∑ i, |f i|) / L ^ 3 := by
    have hEq : (∑ i, (n i : ℝ) * f i) / L ^ 3 - (M L : ℝ) / L ^ 3 * ∑ i, p i * f i =
        ((∑ i, (n i : ℝ) * f i) - (M L : ℝ) * ∑ i, p i * f i) / L ^ 3 := by ring
    rw [hEq, abs_div, abs_of_pos (pow_pos hL 3)]
    exact div_le_div_of_nonneg_right (hε f) (pow_nonneg hL.le 3)
  have hFinal (f : I → ℝ)
      (hf : |((M L : ℝ) / L ^ 3) * ∑ i, p i * f i - z * ∑ i, p i * f i| < η / 2)
      (hf' : (∑ i, |f i|) / L ^ 3 < η / 2) :
      |(∑ i, (n i : ℝ) * f i) / L ^ 3 - z * ∑ i, p i * f i| ≤ η :=
    (abs_sub_le _ ((M L : ℝ) / L ^ 3 * ∑ i, p i * f i) _).trans
      (by linarith only [hLocal f, hf, hf'])
  exact ⟨n, hCap, hFinal number hN hRN, hFinal cost hC hRC⟩

end
end BoseEinstein
