import BoseEinstein.CanonicalTerminalNeumannCompactness
import BoseEinstein.HilbertSumEffects
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Bounded local position tests for close pairs in Cartesian coordinates. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Topology

noncomputable section

private abbrev Coordinate := Fin 3 → ℝ

/-- Position effect of a measurable set on a complex position space. -/
def warmTransportPositionEffect {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : Set X} (hA : MeasurableSet A) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  boundedRealMultiplication (A.indicator 1) (memLp_top_of_bound
    ((Complex.continuous_ofReal.measurable.comp (measurable_const.indicator hA)).aestronglyMeasurable) 1
    (Eventually.of_forall fun x ↦ by by_cases h : x ∈ A <;> simp [h]))

theorem ae_warmTransportPositionEffect {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : Set X} (hA : MeasurableSet A) (f : Lp ℂ 2 μ) :
    warmTransportPositionEffect hA f =ᵐ[μ] A.indicator (f : X → ℂ) := by
  filter_upwards [boundedRealMultiplication_ae (A.indicator 1) _ f] with x hx
  change warmTransportPositionEffect hA f x = _ at hx
  rw [hx]
  by_cases h : x ∈ A <;> simp [h]

theorem norm_warmTransportPositionEffect_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : Set X} (hA : MeasurableSet A) : ‖warmTransportPositionEffect (μ := μ) hA‖ ≤ 1 :=
  norm_boundedRealMultiplication_le _ _ zero_le_one
    (Eventually.of_forall fun x ↦ by by_cases h : x ∈ A <;> simp [h])

theorem norm_sq_warmTransportPositionEffect {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : Set X} (hA : MeasurableSet A) (f : Lp ℂ 2 μ) :
    ‖warmTransportPositionEffect hA f‖ ^ 2 = ∫ x in A, ‖f x‖ ^ 2 ∂μ := by
  rw [warmTransportPositionEffect, norm_sq_boundedRealMultiplication_eq_integral, ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ A <;> simp [hx]

theorem re_inner_warmTransportPositionEffect {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : Set X} (hA : MeasurableSet A) (f : Lp ℂ 2 μ) :
    (⟪f, warmTransportPositionEffect hA f⟫_ℂ).re = ‖warmTransportPositionEffect hA f‖ ^ 2 := by
  let g := warmTransportPositionEffect hA f
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_warmTransportPositionEffect hA f] with x hx
  change g x = _ at hx
  change ⟪f x, g x⟫_ℂ = ⟪g x, g x⟫_ℂ
  rw [hx]
  by_cases h : x ∈ A <;> simp [h]

/-- The pair test on the labelled positions of one Cartesian sector. -/
def warmTransportCartesianCloseSet (n : ℕ) (s : ℝ) : Set (Fin n → Coordinate) :=
  {y | ∃ i j, i ≠ j ∧ dist (y i) (y j) ≤ s}

theorem measurableSet_warmTransportCartesianCloseSet (n : ℕ) (s : ℝ) :
    MeasurableSet (warmTransportCartesianCloseSet n s) := by
  simp only [warmTransportCartesianCloseSet, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
    (MeasurableSet.const _).inter
      (measurableSet_le ((measurable_pi_apply i).dist (measurable_pi_apply j)) measurable_const)

/-- A single local effect tests for a close pair in whichever sector is occupied. -/
def warmTransportCartesianCloseEffect (Q : Set Coordinate) (s : ℝ) :
    CartesianCutFock Q →L[ℂ] CartesianCutFock Q :=
  hilbertSumEffect (fun n ↦ warmTransportPositionEffect (measurableSet_warmTransportCartesianCloseSet n s))
    zero_le_one (fun _ ↦ norm_warmTransportPositionEffect_le _)

theorem norm_warmTransportCartesianCloseEffect_le (Q : Set Coordinate) (s : ℝ) :
    ‖warmTransportCartesianCloseEffect Q s‖ ≤ 1 :=
  norm_hilbertSumEffect_le _ _ _

theorem re_inner_warmTransportCartesianCloseEffect_single (Q : Set Coordinate) (s : ℝ)
    (n : ℕ) (u : CartesianCutSector Q n) :
    (⟪(lp.single 2 n u : CartesianCutFock Q),
      warmTransportCartesianCloseEffect Q s (lp.single 2 n u)⟫_ℂ).re =
      ‖warmTransportPositionEffect (measurableSet_warmTransportCartesianCloseSet n s) u‖ ^ 2 := by
  rw [warmTransportCartesianCloseEffect, hilbertSumEffect_inner_re, tsum_eq_single n]
  · rw [lp.single_apply_self, re_inner_warmTransportPositionEffect]
  · intro j hj
    rw [lp.single_apply_ne _ _ _ hj, inner_zero_left, Complex.zero_re]

end
end BoseEinstein
