import BoseEinstein.CanonicalTerminalOccupationProjection
import BoseEinstein.SharpScatteringAnnularFockLower
import BoseEinstein.LocalScatteringObservableTruncation

/-!
# The annular shell observable in a common Cartesian position chart
-/

namespace BoseEinstein

open Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal InnerProductSpace

noncomputable section

/-- There is a margin of `3*l` on both sides of the unit cube. -/
def annularScatteringCutCube (l : ℝ) : Set (Fin 3 → ℝ) := localHalfOpenCube 0 (1 + 6 * l)

theorem measurableSet_annularScatteringCutCube (l : ℝ) : MeasurableSet (annularScatteringCutCube l) :=
  measurableSet_localHalfOpenCube 0 (1 + 6 * l)

/-- The unit partner window in the chart for the enlarged cube. -/
def annularScatteringPartnerCube (l : ℝ) : Set (Fin 3 → ℝ) := localHalfOpenCube (fun _ ↦ 3 * l) 1

theorem annularScatteringCutCube_subset_fundamental (L : SideLength) {l : ℝ}
    (hL : 1 + 6 * l ≤ L.val) : annularScatteringCutCube l ⊆ localHalfOpenCube 0 L.val := by
  intro x hx i hi
  exact ⟨(hx i hi).1, (hx i hi).2.trans_le (add_le_add_right hL _)⟩

/-- The torus ball relevant to isolation around a selected partner is
contained in the preimage of the same enlarged Cartesian cube. -/
theorem annularScattering_cut_of_torusDistance_le (L : SideLength) {l : ℝ}
    (hl : 0 < l) (hL : 1 + 6 * l ≤ L.val) {x y : Torus L}
    (hy : localTorusPositionLift L y ∈ annularScatteringPartnerCube l)
    (hxy : torusDistance L y x ≤ 2 * l) :
    localTorusPositionLift L x ∈ annularScatteringCutCube l := by
  let p := torusLocalPosition L y x
  let z := localTorusPositionLift L y + WithLp.ofLp p
  have hz : z ∈ annularScatteringCutCube l := by
    intro d hd
    have hy' := hy d hd
    have hp := abs_le.mp ((abs_position_apply_le_norm p d).trans ((norm_torusLocalPosition L y x).trans_le hxy))
    change 3 * l ≤ localTorusPositionLift L y d ∧ localTorusPositionLift L y d < 3 * l + 1 at hy'
    simp only [mem_Ico, Pi.zero_apply, zero_add]
    change 0 ≤ localTorusPositionLift L y d + p d ∧ localTorusPositionLift L y d + p d < 1 + 6 * l
    exact ⟨by linarith only [hl, hy'.1, hp.1], by linarith only [hl, hy'.2, hp.2]⟩
  have hProj : localTorusPositionProject L z = x := by
    rw [show z = localTorusPositionLift L y + WithLp.ofLp p from rfl, localTorusPositionProject_add,
      localTorusPositionProject_lift, add_comm]
    exact torusProjectLocalPosition_torusLocalPosition L y x
  rw [← hProj, localTorusPositionLift_project_of_mem L z (annularScatteringCutCube_subset_fundamental L hL hz)]
  exact hz

/-- The Euclidean kernel in the enlarged Cartesian cube. -/
def annularScatteringCartesianKernel (l : ℝ) (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℂ :=
  ((sharpScatteringAnnulusDensity l (WithLp.toLp 2 (p.1 - p.2)) : ℝ) : ℂ)

theorem measurable_annularScatteringCartesianKernel (l : ℝ) : Measurable (annularScatteringCartesianKernel l) :=
  Complex.continuous_ofReal.measurable.comp (NNReal.continuous_coe.measurable.comp
    ((measurable_sharpScatteringAnnulusDensity l).comp
      (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp
        (continuous_fst.sub continuous_snd)).measurable)))

/-- On a chart with no wrap in the displacement, the physical shell
kernel is exactly the common Cartesian kernel. -/
theorem annularScatteringCartesianKernel_project (L : SideLength) (l : ℝ) (x y : Fin 3 → ℝ)
    (hxy : positionDisplacementNorm (x - y) < L.val / 2) :
    torusScatteringShellKernel L (sharpScatteringAnnulusDensity l)
      (localTorusPositionProject L x, localTorusPositionProject L y) =
        annularScatteringCartesianKernel l (x, y) := by
  let p : Position := WithLp.toLp 2 (x - y)
  have hp : p ∈ ball (0 : Position) (L.val / 2) := by
    simpa only [mem_ball, dist_zero_right, positionNorm_eq_displacement] using hxy
  have hProj : torusProjectLocalPosition L (localTorusPositionProject L y) p = localTorusPositionProject L x := by
    change localTorusPositionProject L (x - y) + localTorusPositionProject L y = localTorusPositionProject L x
    rw [← localTorusPositionProject_add, sub_add_cancel]
  unfold torusScatteringShellKernel annularScatteringCartesianKernel
  simp only [p, ← hProj, torusLocalPosition_torusProjectLocalPosition_of_mem_ball L _ le_rfl hp]

/-- Overlap pairs in the common Cartesian chart. -/
def annularScatteringCartesianExclusion (l : ℝ) : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {p | positionDisplacementNorm (p.1 - p.2) ≤ 2 * l}

theorem measurableSet_annularScatteringCartesianExclusion (l : ℝ) :
    MeasurableSet (annularScatteringCartesianExclusion l) := by
  apply measurableSet_le _ measurable_const
  have hN (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : positionDisplacementNorm (p.1 - p.2) =
      ‖(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm (p.1 - p.2)‖ :=
    (positionNorm_eq_displacement _).symm
  simp_rw [hN]
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp
    (continuous_fst.sub continuous_snd)).norm.measurable

/-- The same displacement chart carries the torus isolation test to the
Cartesian isolation test. -/
theorem annularScatteringCartesianExclusion_project (L : SideLength) (l : ℝ) (x y : Fin 3 → ℝ)
    (hxy : positionDisplacementNorm (x - y) ≤ L.val / 2) :
    (localTorusPositionProject L x, localTorusPositionProject L y) ∈ torusScatteringExclusion L l ↔
      (x, y) ∈ annularScatteringCartesianExclusion l := by
  let p : Position := WithLp.toLp 2 x
  let q : Position := WithLp.toLp 2 y
  have he : ‖p - q‖ = positionDisplacementNorm (x - y) := positionNorm_eq_displacement _
  have h := torusDistance_projectLocalPosition_eq L 0 p q (he.trans_le hxy)
  have hx : torusProjectLocalPosition L 0 p = localTorusPositionProject L x := by
    funext d
    exact add_zero _
  have hy : torusProjectLocalPosition L 0 q = localTorusPositionProject L y := by
    funext d
    exact add_zero _
  rw [hx, hy, he] at h
  simp only [torusScatteringExclusion, annularScatteringCartesianExclusion, mem_ofPred_eq, h]

theorem annularScatteringCartesianKernel_rowBound {l : ℝ} (hl : 0 < l) (y : Fin 3 → ℝ) :
    (∫⁻ x, ‖annularScatteringCartesianKernel l (x, y)‖ₑ ^ 2
      ∂(volume : Measure (Fin 3 → ℝ)).restrict (annularScatteringCutCube l)) ≤
        (((sharpScatteringAnnulus_data hl).2.2.2.choose : ℝ≥0) : ℝ≥0∞) ^ 2 := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toHomeomorph.toMeasurableEquiv
  let W (x : Position) := (sharpScatteringAnnulusDensity l x : ℝ≥0∞) ^ 2
  have hW : Measurable W := (measurable_sharpScatteringAnnulusDensity l).coe_nnreal_ennreal.pow_const 2
  have hE : MeasurePreserving e.symm volume volume :=
    (PiLp.volume_preserving_ofLp (Fin 3)).symm e
  have hShift := hE.comp (measurePreserving_sub_right (volume : Measure (Fin 3 → ℝ)) y)
  have hNorm (x : Fin 3 → ℝ) : ‖annularScatteringCartesianKernel l (x, y)‖ₑ ^ 2 = W (e.symm (x - y)) := by
    simp [W, annularScatteringCartesianKernel, e, ← ofReal_norm,
      abs_of_nonneg (sharpScatteringAnnulusDensity l _).coe_nonneg]
  simp_rw [hNorm]
  exact ((lintegral_mono' Measure.restrict_le_self (fun _ ↦ le_rfl)).trans_eq
    (hShift.lintegral_comp hW)).trans (sharpScatteringAnnulus_data hl).2.2.2.choose_spec

instance annularScatteringCutCube_isFiniteMeasure (l : ℝ) :
    IsFiniteMeasure ((volume : Measure (Fin 3 → ℝ)).restrict (annularScatteringCutCube l)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (measure_mono (localHalfOpenCube_subset_closedCube 0 (1 + 6 * l))).trans_lt
    (isCompact_localClosedCube 0 (1 + 6 * l)).measure_lt_top

/-- The positive Cartesian shell operator on a single local sector. -/
def annularScatteringCartesianSectorOperator {l : ℝ} (hl : 0 < l) (n : ℕ) :
    CartesianCutSector (annularScatteringCutCube l) n →L[ℂ] CartesianCutSector (annularScatteringCutCube l) n :=
  isolatedShellSectorOperator ((volume : Measure (Fin 3 → ℝ)).restrict (annularScatteringCutCube l))
    (annularScatteringCartesianKernel l) (annularScatteringPartnerCube l) (annularScatteringCartesianExclusion l)
    (measurable_annularScatteringCartesianKernel l) (measurableSet_localHalfOpenCube _ _)
    (measurableSet_annularScatteringCartesianExclusion l) (sharpScatteringAnnulus_data hl).2.2.2.choose
    (annularScatteringCartesianKernel_rowBound hl)

/-- The symmetric shell form is a bounded observable on the common
Cartesian Fock space after a local particle-number cutoff. -/
def annularScatteringCartesianTruncation {l : ℝ} (hl : 0 < l) (N : ℕ) :
    CartesianCutFock (annularScatteringCutCube l) →L[ℂ] CartesianCutFock (annularScatteringCutCube l) :=
  isolatedShellTruncation ((volume : Measure (Fin 3 → ℝ)).restrict (annularScatteringCutCube l))
    (annularScatteringCartesianKernel l) (annularScatteringPartnerCube l) (annularScatteringCartesianExclusion l)
    (measurable_annularScatteringCartesianKernel l) (measurableSet_localHalfOpenCube _ _)
    (measurableSet_annularScatteringCartesianExclusion l) (sharpScatteringAnnulus_data hl).2.2.2.choose
    (annularScatteringCartesianKernel_rowBound hl) N

theorem annularScatteringCartesianTruncation_nonneg {l : ℝ} (hl : 0 < l) (N : ℕ)
    (u : CartesianCutFock (annularScatteringCutCube l)) :
    0 ≤ (⟪u, annularScatteringCartesianTruncation hl N u⟫_ℂ).re :=
  isolatedShellTruncation_nonneg _ _ _ _ _ _ _ _ _ N u

theorem annularScatteringCartesianTruncation_single_quadratic {l : ℝ} (hl : 0 < l) (N n : ℕ)
    (u : CartesianCutSector (annularScatteringCutCube l) n) :
    (⟪lp.single 2 n u, annularScatteringCartesianTruncation hl N (lp.single 2 n u)⟫_ℂ).re =
      if n ≤ N then (⟪u, annularScatteringCartesianSectorOperator hl n u⟫_ℂ).re else 0 := by
  unfold annularScatteringCartesianTruncation isolatedShellTruncation
  rw [lp.inner_single_left, numberSectorTruncation_apply, lp.single_apply_self]
  split <;> simp [annularScatteringCartesianSectorOperator]

end
end BoseEinstein
