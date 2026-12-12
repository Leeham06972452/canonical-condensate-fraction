import BoseEinstein.CanonicalLocalEquilibriumWeakLimit
import BoseEinstein.CanonicalPhysicalCountTail
import BoseEinstein.SharpScatteringCanonicalCutLower
import BoseEinstein.SharpScatteringCenteredCoherentWeight

/-! # Passing the physical shell estimate to subsequential coherent mixtures -/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

/-- The side of the enlarged cube observing an isolated-shell partner. -/
def annularScatteringCutSide {l : ℝ} (hl : 0 < l) : SideLength :=
  ⟨1 + 6 * l, by linarith⟩

theorem halfOpenCoherentMixture_annular_eq {l : ℝ} (hl : 0 < l)
    (ν : Measure (ContinuousMap Position ℂ)) :
    let L := annularScatteringCutSide hl
    halfOpenCoherentMixture L ν (halfOpenFieldOrbital L measurable_localContinuousFieldCartesian
      (integrable_sq_localContinuousFieldCartesian L)) = annularContinuousFieldCoherentMixture l ν := by
  intro L
  rw [halfOpenCoherentMixture_eq_spatial]
  rfl

/-- The positive partition Gibbs shell mean, normalized to its unit partner
window, is the physical observable in the energy estimate. -/
def canonicalPhysicalAnnularShellMean (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {l : ℝ} (hl : 0 < l) : ℝ :=
  (canonicalPhysicalSectorTrial b v T hZ).sharpScatteringObservableMean
    (annularScatteringWindowOperator b hl (torusShellUnitCube b.side) (measurableSet_torusShellUnitCube b.side))

/-- Every bounded truncation of the actual annular cut is dominated by the
same physical normalized canonical shell expectation. -/
theorem canonicalPhysicalAnnularTruncation_le (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {l : ℝ} (hl : 0 < l)
    (hL : 1 + 6 * l ≤ b.side.val) (hChart : 4 * (1 + 6 * l) ≤ b.side.val)
    {J : Finset (Fin b.particles) → Type*}
    (B : ∀ S, HilbertBasis (J S) ℂ (Lp ℂ 2 (cutOutsideMeasure b S (annularScatteringCutCube l)))) (N : ℕ) :
    (canonicalCartesianCutExpectation b (measurableSet_annularScatteringCutCube l)
      (annularScatteringCutCube_subset_fundamental b.side hL) B v T
      (annularScatteringCartesianTruncation hl N)).re ≤ canonicalPhysicalAnnularShellMean b v T hZ hl := by
  have hp : 0 < 1 + 6 * l := (annularScatteringCutSide hl).property
  have hd : ∀ x ∈ annularScatteringCutCube l, ∀ y ∈ annularScatteringCutCube l,
      positionDisplacementNorm (x - y) < b.side.val / 2 :=
    annularScatteringCutCube_displacement_bound b.side hl hChart
  cases v with
  | bounded w =>
    exact canonicalBoundedCartesianCut_annularTruncation_le hl hL
      (fun S ↦ physicalCutNeumannBasis b S 0 hp) B w T N hd
  | hardSphere a =>
    exact canonicalHardSphereCartesianCut_annularTruncation_le hl hL
      (fun S ↦ physicalCutNeumannBasis b S 0 hp) B a T N hZ hd

variable {I : Type*} {filt : Filter I} (b : I → Box) (v : I → Interaction) (T : I → Temperature)
  (hZ : ∀ n, 0 < interactionPartitionFunction (b n) (v n) (T n))

/-- A fixed annular cut eventually fits the growing boxes. The state is
defined to be zero before the chart fits, which leaves the limit unchanged. -/
def eventualCanonicalAnnularCut {l : ℝ} (_hl : 0 < l)
    {J : (n : I) → Finset (Fin (b n).particles) → Type*}
    (B : ∀ n S, HilbertBasis (J n S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b n) S (annularScatteringCutCube l))))
    (n : I) : LocalExpectation (CartesianCutFock (annularScatteringCutCube l)) :=
  if h : 1 + 6 * l ≤ (b n).side.val then
    canonicalCartesianCutExpectation (b n) (measurableSet_annularScatteringCutCube l)
      (annularScatteringCutCube_subset_fundamental (b n).side h) (B n) (v n) (T n)
  else 0

/-- Restriction to boxes fitting the chart preserves the local limit. -/
theorem tendsto_eventualCanonicalAnnularCut (hL : Tendsto (fun n ↦ (b n).side.val) filt atTop)
    {l : ℝ} (hl : 0 < l) {J : (n : I) → Finset (Fin (b n).particles) → Type*}
    (B : ∀ n S, HilbertBasis (J n S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b n) S (annularScatteringCutCube l))))
    (ν : Measure (ContinuousMap Position ℂ))
    (hTail : let Q := {n : I | 1 + 6 * l ≤ (b n).side.val}
      Tendsto (fun n : Q ↦ canonicalCartesianCutExpectation (b n) (measurableSet_annularScatteringCutCube l)
        (annularScatteringCutCube_subset_fundamental (b n).side n.property) (B n)
        (v n) (T n)) (comap Subtype.val filt)
        (𝓝 (halfOpenCoherentMixture (annularScatteringCutSide hl) ν
          (halfOpenFieldOrbital (annularScatteringCutSide hl) measurable_localContinuousFieldCartesian
            (integrable_sq_localContinuousFieldCartesian (annularScatteringCutSide hl)))))) :
    Tendsto (eventualCanonicalAnnularCut b v T hl B) filt (𝓝 (annularContinuousFieldCoherentMixture l ν)) := by
  let Q := {n : I | 1 + 6 * l ≤ (b n).side.val}
  have hQ : range (Subtype.val : Q → I) ∈ filt := by
    rw [Subtype.range_coe]
    exact hL.eventually_ge_atTop (1 + 6 * l)
  rw [← map_comap_of_mem hQ, tendsto_map'_iff]
  rw [← halfOpenCoherentMixture_annular_eq hl ν]
  exact hTail.congr fun n ↦ by
    have hFit : 1 + 6 * l ≤ (b n.val).side.val := n.property
    simp only [Function.comp_apply, eventualCanonicalAnnularCut, dite_eq_left hFit]

private theorem eventualCanonicalAnnularCut_truncation_le
    (hL : Tendsto (fun n ↦ (b n).side.val) filt atTop) {l : ℝ} (hl : 0 < l)
    {J : (n : I) → Finset (Fin (b n).particles) → Type*}
    (B : ∀ n S, HilbertBasis (J n S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b n) S (annularScatteringCutCube l))))
    (N : ℕ) :
    ∀ᶠ n in filt, ENNReal.ofReal (eventualCanonicalAnnularCut b v T hl B n
      (annularScatteringCartesianTruncation hl N)).re ≤
      ENNReal.ofReal (max 0 (canonicalPhysicalAnnularShellMean (b n) (v n) (T n) (hZ n) hl)) := by
  filter_upwards [hL.eventually_ge_atTop (4 * (1 + 6 * l))] with n hn
  have hSmall : 1 + 6 * l ≤ (b n).side.val := by linarith
  rw [eventualCanonicalAnnularCut, dite_eq_left hSmall]
  exact ENNReal.ofReal_le_ofReal ((canonicalPhysicalAnnularTruncation_le (b n) (v n) (T n) (hZ n)
    hl hSmall hn (B n) N).trans (le_max_right _ _))

/-- The canonical finite-volume shell estimate bounds the true fourth
moment of a subsequential stationary continuous coherent field. No bound
on the fourth moments of the finite-volume Husimi laws is needed. -/
theorem canonicalPhysicalQuartic_le_of_annular_limits [NeBot filt]
    (hL : Tendsto (fun n ↦ (b n).side.val) filt atTop) (ν : Measure (ContinuousMap Position ℂ))
    [IsFiniteMeasure ν] (hStationary : ∀ y, ν.map (recenterContinuousField y) = ν)
    (l : ℕ → ℝ) (hl : ∀ j, 0 < l j) (hl₀ : Tendsto l atTop (𝓝 0))
    {J : (j : ℕ) → (n : I) → Finset (Fin (b n).particles) → Type*}
    (B : ∀ j n S, HilbertBasis (J j n S) ℂ
      (Lp ℂ 2 (cutOutsideMeasure (b n) S (annularScatteringCutCube (l j)))))
    (hs : ∀ j, Tendsto (eventualCanonicalAnnularCut b v T (hl j) (B j)) filt
      (𝓝 (annularContinuousFieldCoherentMixture (l j) ν)))
    (u E : I → ℝ) (hu : Tendsto u filt (𝓝 0)) (hU : ∀ n, 0 ≤ u n) {F : ℝ} (hF : 0 ≤ F)
    (hCap : ∀ ε > 0, ∀ᶠ n in filt, E n ≤ F + ε)
    (hLower : ∀ κ : ℝ, 0 < κ → κ < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ j,
      ∀ᶠ n in filt, κ * canonicalPhysicalAnnularShellMean (b n) (v n) (T n) (hZ n) (hl j) -
        C * (l j + (u n) ^ 2 / (l j) ^ 3 + (u n) ^ (3 / 16 : ℝ)) ≤ E n) :
    Integrable (fun ψ : ContinuousMap Position ℂ ↦ ‖ψ 0‖ ^ 4) ν ∧
      (∫ ψ : ContinuousMap Position ℂ, ‖ψ 0‖ ^ 4 ∂ν) ≤ F := by
  have hMoment (κ ε : ℝ) (hκ : 0 < κ) (hκ₁ : κ < 1) (hε : 0 < ε) :
      Integrable (fun ψ : ContinuousMap Position ℂ ↦ ‖ψ 0‖ ^ 4) ν ∧
        κ * (∫ ψ : ContinuousMap Position ℂ, ‖ψ 0‖ ^ 4 ∂ν) ≤ F + ε := by
    obtain ⟨C, hC, hLo⟩ := hLower κ hκ hκ₁
    let A (j : ℕ) (n : I) := max 0 (canonicalPhysicalAnnularShellMean (b n) (v n) (T n) (hZ n) (hl j))
    refine quarticExpectation_le_of_cartesianScatteringLimits ν hStationary l hl hl₀ u (fun _ ↦ F + ε)
      (C := C)
      hu hκ (add_nonneg hF hε.le) tendsto_const_nhds
      (fun j ↦ eventualCanonicalAnnularCut b v T (hl j) (B j)) hs A
      (fun j N ↦ eventualCanonicalAnnularCut_truncation_le b v T hZ hL (hl j) (B j) N) ?_
    intro j
    filter_upwards [hLo j, hCap ε hε] with n hLown hCapn
    dsimp only [A]
    by_cases hp : 0 ≤ canonicalPhysicalAnnularShellMean (b n) (v n) (T n) (hZ n) (hl j)
    · rw [max_eq_right hp]
      exact hLown.trans hCapn
    · rw [max_eq_left (le_of_lt (lt_of_not_ge hp)), mul_zero]
      have hPos : 0 ≤ C * (l j + (u n) ^ 2 / (l j) ^ 3 + (u n) ^ (3 / 16 : ℝ)) :=
        mul_nonneg hC (add_nonneg (add_nonneg (hl j).le (div_nonneg (sq_nonneg _) (pow_nonneg (hl j).le _)))
          (Real.rpow_nonneg (hU n) _))
      linarith [hF, hε.le]
  refine ⟨(hMoment (1/2) 1 (by norm_num) (by norm_num) one_pos).1, ?_⟩
  let M := ∫ ψ : ContinuousMap Position ℂ, ‖ψ 0‖ ^ 4 ∂ν
  have hM₀ : 0 ≤ M := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _
  by_contra H
  have hMF : F < M := lt_of_not_ge H
  have hM : 0 < M := hF.trans_lt hMF
  let ε := (M - F) / 3
  have hε : 0 < ε := div_pos (sub_pos.mpr hMF) (by norm_num)
  let κ := (M - ε) / M
  have hεM : ε < M := by dsimp only [ε]; linarith
  have hκ : 0 < κ := div_pos (sub_pos.mpr hεM) hM
  have hκ₁ : κ < 1 := (div_lt_one hM).mpr (sub_lt_self _ hε)
  have h := (hMoment κ ε hκ hκ₁ hε).2
  change κ * M ≤ F + ε at h
  rw [show κ * M = M - ε by exact div_mul_cancel₀ _ hM.ne'] at h
  dsimp only [ε] at h
  linarith

end
end BoseEinstein
