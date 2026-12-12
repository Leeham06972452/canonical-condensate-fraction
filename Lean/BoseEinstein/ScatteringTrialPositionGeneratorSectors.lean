import BoseEinstein.CoherentPoissonPosition
import BoseEinstein.ScatteringTrialPowerSeriesUniqueness

/-!
# Multiplicative position generators determine every particle sector's diagonal tests
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal BigOperators

noncomputable section

variable {E : Type*} [MeasurableSpace E]

/-- Configurations containing exactly the indicated number of points. -/
def positionSectorSet (n : ℕ) : Set (CoherentPositionConfiguration E) := {X | X.1 = n}

private theorem measurableSet_positionSectorSet (n : ℕ) : MeasurableSet (positionSectorSet (E := E) n) := by
  have h : Measurable (Sigma.fst : CoherentPositionConfiguration E → ℕ) :=
    measurable_coherentPosition_of_sectors (fun _ ↦ measurable_const)
  exact h (measurableSet_singleton n)

private theorem measure_sum_positionSectorSet (μ : Measure (CoherentPositionConfiguration E)) :
    Measure.sum (fun n ↦ μ.restrict (positionSectorSet n)) = μ := by
  have hd : Pairwise (fun i j : ℕ ↦ Disjoint (positionSectorSet (E := E) i) (positionSectorSet j)) := by
    intro i j h
    exact disjoint_left.mpr (fun X hi hj ↦ h (hi.symm.trans hj))
  rw [← Measure.restrict_iUnion hd (fun n ↦ measurableSet_positionSectorSet n)]
  have hU : (⋃ n : ℕ, positionSectorSet (E := E) n) = univ := by
    apply eq_univ_of_forall
    intro X
    exact mem_iUnion.mpr ⟨X.1, rfl⟩
  rw [hU, Measure.restrict_univ]

private def sectorDiagonalTest (μ : Measure (CoherentPositionConfiguration E))
    (g : E → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ X in positionSectorSet n, ∏ i, g (X.2 i) ∂μ

private theorem sectorDiagonalTest_bounded (μ : Measure (CoherentPositionConfiguration E))
    {g : E → ℝ≥0∞} (hg₁ : ∀ x, g x ≤ 1) (n : ℕ) :
    sectorDiagonalTest μ g n ≤ μ univ := by
  unfold sectorDiagonalTest
  refine (lintegral_mono (fun X ↦ Finset.prod_le_one (fun i _ ↦ hg₁ (X.2 i)))).trans ?_
  rw [lintegral_const, one_mul]
  exact Measure.restrict_le_self univ

private theorem lintegral_scaledPositionDiagonal_eq_tsum (μ : Measure (CoherentPositionConfiguration E))
    {g : E → ℝ≥0∞} (hg : Measurable g) (r : ℝ≥0∞) :
    (∫⁻ X, ∏ i, r * g (X.2 i) ∂μ) = ∑' n, sectorDiagonalTest μ g n * r ^ n := by
  let F (X : CoherentPositionConfiguration E) := ∏ i, g (X.2 i)
  let G (X : CoherentPositionConfiguration E) := ∏ i, r * g (X.2 i)
  have hF : Measurable F := by
    apply measurable_coherentPosition_of_sectors
    intro n
    change Measurable (fun X : Fin n → E ↦ ∏ i, g (X i))
    exact Finset.measurable_fun_prod _ (fun i _ ↦ hg.comp (measurable_pi_apply i))
  change (∫⁻ X, G X ∂μ) = _
  rw [← measure_sum_positionSectorSet μ, lintegral_sum_measure]
  apply tsum_congr
  intro n
  have h (X : CoherentPositionConfiguration E) (hX : X ∈ positionSectorSet n) : G X = F X * r ^ n := by
    change X.1 = n at hX
    simp only [G, F, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hX,
      mul_comm]
  rw [lintegral_congr_ae ((ae_restrict_mem (measurableSet_positionSectorSet n)).mono h),
    lintegral_mul_const _ hF, measure_sum_positionSectorSet]
  rfl

/-- When two finite configuration measures have the same multiplicative
generator, every fixed particle sector has the same diagonal position
test integrals. -/
theorem lintegral_positionSector_diagonal_eq_of_generating {μ ν : Measure (CoherentPositionConfiguration E)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ g : E → ℝ≥0∞, Measurable g → (∀ x, g x ≤ 1) →
      (∫⁻ X, ∏ i, g (X.2 i) ∂μ) = ∫⁻ X, ∏ i, g (X.2 i) ∂ν)
    {g : E → ℝ≥0∞} (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) (n : ℕ) :
    (∫⁻ X in positionSectorSet n, ∏ i, g (X.2 i) ∂μ) =
      ∫⁻ X in positionSectorSet n, ∏ i, g (X.2 i) ∂ν := by
  let a (n : ℕ) := (sectorDiagonalTest μ g n).toReal
  let b (n : ℕ) := (sectorDiagonalTest ν g n).toReal
  let C := μ.real univ + ν.real univ
  have ha₀ (n : ℕ) : sectorDiagonalTest μ g n ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top μ _) (sectorDiagonalTest_bounded μ hg₁ n)
  have hb₀ (n : ℕ) : sectorDiagonalTest ν g n ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top ν _) (sectorDiagonalTest_bounded ν hg₁ n)
  have ha (n : ℕ) : ‖a n‖ ≤ C := by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono (measure_ne_top μ _) (sectorDiagonalTest_bounded μ hg₁ n)).trans
      (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  have hb (n : ℕ) : ‖b n‖ ≤ C := by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono (measure_ne_top ν _) (sectorDiagonalTest_bounded ν hg₁ n)).trans
      (le_add_of_nonneg_left ENNReal.toReal_nonneg)
  have hPower (r : ℝ) (hr : 0 < r) (hr₁ : r < 1) :
      (∑' n, a n * r ^ n) = ∑' n, b n * r ^ n := by
    let s := ENNReal.ofReal r
    have hs : s ≤ 1 := ENNReal.ofReal_le_one.mpr hr₁.le
    have hScaled := h (fun x ↦ s * g x) (measurable_const.mul hg)
      (fun x ↦ (mul_le_mul' hs (hg₁ x)).trans_eq (one_mul _))
    rw [lintegral_scaledPositionDiagonal_eq_tsum μ hg, lintegral_scaledPositionDiagonal_eq_tsum ν hg] at hScaled
    have hR := congrArg ENNReal.toReal hScaled
    rw [ENNReal.tsum_toReal_eq (fun n ↦ ENNReal.mul_ne_top (ha₀ n) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)),
      ENNReal.tsum_toReal_eq (fun n ↦ ENNReal.mul_ne_top (hb₀ n) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
      at hR
    simpa only [a, b, s, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le] using hR
  have he := boundedPowerSeries_coefficients_eq (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ha hb hPower
  have hn := congrFun he n
  change sectorDiagonalTest μ g n = sectorDiagonalTest ν g n
  rw [← ENNReal.ofReal_toReal (ha₀ n), ← ENNReal.ofReal_toReal (hb₀ n)]
  exact congrArg ENNReal.ofReal hn

end
end BoseEinstein

