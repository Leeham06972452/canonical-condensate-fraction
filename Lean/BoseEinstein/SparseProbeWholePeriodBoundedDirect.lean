import BoseEinstein.SparseProbeWholePeriodBoundedWeights
import BoseEinstein.SparseProbeWholePeriodCoarseGain

/-! Physical bounded whole-period replanting with the inverse coarse-volume gain. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge
open OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect
open private sparseWholePeriodCenteredEnd_gaussian_lower from BoseEinstein.SparseProbeWholePeriodCoarseGain

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- The replantable part of the conditional integral, including an arbitrary root test. -/
def sparseWholePeriodBoundedLiveRootMass (root : s.Active) (v : BoundedRepulsion) (w : Torus b.side → ℝ)
    (f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞)
    (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray) : ℝ≥0∞ :=
  ∫⁻ x, s.armHeat (s.sparseRootInsert root z x) *
    ∫⁻ ω, let p := (s.sparseRootInsert root z x, (ξ, ω))
      s.sparseWholePeriodBoundedLiveWeight v w p * f (s.reconstruct p)
      ∂s.armPrior (s.sparseRootInsert root z x)

/-- The exact conditional integral is the fixed exterior factor times a
live-root integral with bounded pair actions and the repulsive source. -/
theorem sparseWholePeriodRootMass_boundedTilted_eq_exterior_mul [Fintype s.Exterior]
    (root : s.Active) (v : BoundedRepulsion) (w : Torus b.side → ℝ)
    (f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞)
    (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray) :
    s.sparseWholePeriodRootMass root (.bounded v) (fun p ↦
      sparseWholePeriodFieldWeight b s.halfTime.val w p.2 * f p) z ξ =
      s.sparseWholePeriodBoundedExteriorWeight v w ξ * s.sparseWholePeriodBoundedLiveRootMass root v w f z ξ := by
  let E := s.sparseWholePeriodBoundedExteriorWeight v w ξ
  have hE : E ≠ ∞ := s.sparseWholePeriodBoundedExteriorWeight_ne_top v w ξ
  unfold sparseWholePeriodRootMass sparseWholePeriodBoundedLiveRootMass
  change _ = E * _
  rw [← lintegral_const_mul' _ _ hE]
  apply lintegral_congr
  intro x
  rw [mul_left_comm E, ← lintegral_const_mul' _ _ hE]
  congr 1
  apply lintegral_congr
  intro ω
  let p : s.PriorSample := (s.sparseRootInsert root z x, (ξ, ω))
  change wholePeriodChronologicalInteraction b (.bounded v) s.halfTime.val (s.reconstruct p).2 *
      (sparseWholePeriodFieldWeight b s.halfTime.val w (s.reconstruct p).2 * f (s.reconstruct p)) =
    E * (s.sparseWholePeriodBoundedLiveWeight v w p * f (s.reconstruct p))
  rw [← mul_assoc, s.sparseWholePeriodBoundedWeight_reconstruct v w p, mul_assoc]



set_option maxHeartbeats 1200000 in
/-- Dropping the old root tests, field and incident bounded interactions leaves exactly
the two-arm heat convolution, with both physical outer pins unchanged. -/
theorem sparseWholePeriodBoundedLiveRootMass_le_anchorHeat [Subsingleton s.Active] (root : s.Active)
    (v : BoundedRepulsion) {w : Torus b.side → ℝ} (hw : ∀ x, 0 ≤ w x)
    (f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞) (hF : ∀ p, f p ≤ 1)
    (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray) :
    s.sparseWholePeriodBoundedLiveRootMass root v w f z ξ ≤
      freeTorusHeatKernel b.side (s.armDuration.val + s.armDuration.val)
        (s.sparseWholePeriodAnchor root z true) (s.sparseWholePeriodAnchor root z false) := by
  rw [← lintegral_freeTorusHeatKernel_convolution b.side s.armDuration.property s.armDuration.property]
  unfold sparseWholePeriodBoundedLiveRootMass
  apply lintegral_mono
  intro x
  dsimp only
  rw [← s.sparseWholePeriod_armHeat_eq root z x]
  have (i : s.Arm) : IsProbabilityMeasure (freePinnedPathLaw ⟨1, b.side⟩ s.armDuration.val
      (s.armEndpoints (s.sparseRootInsert root z x) i)) := isProbabilityMeasure_freePinnedPathLaw _ s.armDuration.property _
  have hProb : IsProbabilityMeasure (s.armPrior (s.sparseRootInsert root z x)) := by
    unfold armPrior
    infer_instance
  refine mul_le_of_le_one_right zero_le ?_
  calc
    _ ≤ ∫⁻ _ω, (1 : ℝ≥0∞) ∂s.armPrior (s.sparseRootInsert root z x) :=
      lintegral_mono fun ω ↦ mul_le_one' (s.sparseWholePeriodBoundedLiveWeight_le_one v hw _)
        (hF (s.reconstruct (s.sparseRootInsert root z x, (ξ, ω))))
    _ = 1 := by rw [lintegral_const, measure_univ, mul_one]


private theorem measurable_sparseWholePeriodBoundedLiveWeight_in_arms [Fintype s.Exterior]
    (root : s.Active) (v : BoundedRepulsion) {w : Torus b.side → ℝ} (hw : Measurable w)
    (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray) (x : Torus b.side)
    :
    Measurable (fun ω : s.ArmArray ↦ s.sparseWholePeriodBoundedLiveWeight v w (s.sparseRootInsert root z x, (ξ, ω))) := by
  let E := s.sparseWholePeriodBoundedExteriorWeight v w ξ
  let p (ω : s.ArmArray) : s.PriorSample := (s.sparseRootInsert root z x, (ξ, ω))
  let W (ω : s.ArmArray) :=
    wholePeriodChronologicalInteraction b (.bounded v) s.halfTime.val (s.reconstruct (p ω)).2 *
      sparseWholePeriodFieldWeight b s.halfTime.val w (s.reconstruct (p ω)).2
  have hP : Measurable p := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hR := s.measurable_reconstruct.snd.comp hP
  have hW : Measurable W := ((measurable_wholePeriodChronologicalInteraction b _ _).comp hR).mul
    ((measurable_sparseWholePeriodFieldWeight b _ hw).comp hR)
  have hEq (ω : s.ArmArray) : W ω = E * s.sparseWholePeriodBoundedLiveWeight v w (p ω) := by
    exact s.sparseWholePeriodBoundedWeight_reconstruct v w (p ω)
  have hInv : E⁻¹ * E = 1 := ENNReal.inv_mul_cancel (s.sparseWholePeriodBoundedExteriorWeight_ne_zero v w ξ) (s.sparseWholePeriodBoundedExteriorWeight_ne_top v w ξ)
  have hFun : (fun ω ↦ E⁻¹ * W ω) = fun ω ↦ s.sparseWholePeriodBoundedLiveWeight v w (p ω) := by
    funext ω
    rw [hEq, ← mul_assoc, hInv, one_mul]
  exact hFun ▸ measurable_const.mul hW

set_option maxHeartbeats 1400000 in
/-- The exact local warm comparison. The target mass retains the two direct
windings on the probe, and the old weight is controlled by the heat between
the original anchors. `hSurvive` is the direct proposal's surviving mass. -/
theorem sparseWholePeriodRootMass_boundedTilted_compare_of_direct [Subsingleton s.Active] [Fintype s.Exterior]
    (root : s.Active) (v : BoundedRepulsion) {w : Torus b.side → ℝ} (hw : Measurable w)
    (hw₀ : ∀ x, 0 ≤ w x) (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (y₀ y₁ : Torus b.side → Point)
    (hy₀ : ∀ x ∈ D, localTorusPositionProject b.side (y₀ x) = x)
    (hy₁ : ∀ x ∈ D, localTorusPositionProject b.side (y₁ x) = x)
    {density heat survival : ℝ≥0∞} (hDensity : density ≠ ∞) (hHeat₀ : heat ≠ 0) (hHeatTop : heat ≠ ∞)
    (hHeat : freeTorusHeatKernel b.side (s.armDuration.val + s.armDuration.val)
      (s.sparseWholePeriodAnchor root z true) (s.sparseWholePeriodAnchor root z false) ≤ heat)
    (hGaussian : ∀ x ∈ D, density ≤ s.sparseWholePeriodDirectGaussian root z 0 (y₀ x) *
      s.sparseWholePeriodDirectGaussian root z 1 (y₁ x))
    (old : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞) (hOld : ∀ p, old p ≤ 1)
    (hSurvive : survival ≤ ∫⁻ x in D, ∫⁻ β, s.sparseWholePeriodBoundedLiveWeight v w
      (s.sparseRootInsert root z x, (ξ, s.sparseWholePeriodDirectArms root z (y₀ x) (y₁ x) β))
        ∂Bridge.law.prod Bridge.law) :
    let W (F : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞)
        (q : LabelledEndpoints b × WholePeriodPathArray b) :=
      sparseWholePeriodFieldWeight b s.halfTime.val w q.2 * F q
    (density * survival / heat) * s.sparseWholePeriodRootMass root (.bounded v) (W old) z ξ ≤
      s.sparseWholePeriodRootMass root (.bounded v) (W (s.sparseWholePeriodRootIn root D)) z ξ := by
  intro W
  change (density * survival / heat) * s.sparseWholePeriodRootMass root (.bounded v)
      (fun p ↦ sparseWholePeriodFieldWeight b s.halfTime.val w p.2 * old p) z ξ ≤
    s.sparseWholePeriodRootMass root (.bounded v)
      (fun p ↦ sparseWholePeriodFieldWeight b s.halfTime.val w p.2 * s.sparseWholePeriodRootIn root D p) z ξ
  rw [s.sparseWholePeriodRootMass_boundedTilted_eq_exterior_mul, s.sparseWholePeriodRootMass_boundedTilted_eq_exterior_mul]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ zero_le
  calc
    _ ≤ (density * survival / heat) * heat := mul_le_mul_of_nonneg_left
      ((s.sparseWholePeriodBoundedLiveRootMass_le_anchorHeat root v hw₀ old hOld z ξ).trans hHeat) zero_le
    _ = density * survival := by
      rw [ENNReal.div_eq_inv_mul, mul_right_comm, ENNReal.inv_mul_cancel hHeat₀ hHeatTop, one_mul]
    _ ≤ density * (∫⁻ x in D, ∫⁻ β, s.sparseWholePeriodBoundedLiveWeight v w
          (s.sparseRootInsert root z x, (ξ, s.sparseWholePeriodDirectArms root z (y₀ x) (y₁ x) β))
          ∂Bridge.law.prod Bridge.law) := mul_le_mul_of_nonneg_left hSurvive zero_le
    _ ≤ _ := by
      rw [← lintegral_const_mul' _ _ hDensity, ← lintegral_indicator hD, sparseWholePeriodBoundedLiveRootMass]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ D
      · rw [Set.indicator_of_mem hx]
        have hRead (ω : s.ArmArray) : s.sparseWholePeriodRootIn root D
            (s.reconstruct (s.sparseRootInsert root z x, (ξ, ω))) = 1 := by
          rw [sparseWholePeriodRootIn, s.sparseRootPosition_reconstruct, indicator_of_mem hx]
        simp only [hRead, mul_one]
        exact (mul_le_mul_of_nonneg_right (hGaussian x hx) zero_le).trans
          (s.sparseWholePeriodDirectContribution_le root z x (y₀ x) (y₁ x) (hy₀ x hx) (hy₁ x hx)
            (s.measurable_sparseWholePeriodBoundedLiveWeight_in_arms root v hw z ξ x))
      · rw [Set.indicator_of_notMem hx]
        exact zero_le


set_option maxHeartbeats 1600000 in
/-- The actual warm local root comparison has a uniform positive scalar
times the reciprocal coarse volume. The only stochastic input here is the
surviving weighted mass of the two proposed direct bridges. -/
theorem exists_sparseWholePeriodRootMass_boundedReplant_coarseWidth {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) [Subsingleton s.Active] [Fintype s.Exterior]
        (root : s.Active) (v : BoundedRepulsion) {w : Torus b.side → ℝ}, Measurable w → (∀ x, 0 ≤ w x) →
      ∀ {R : ℝ}, 0 < R → c₀ * R ^ 2 ≤ s.armDuration.val → s.armDuration.val ≤ c₁ * R ^ 2 →
        s.armDuration.val + s.armDuration.val ≤ b.side.val ^ 2 →
      ∀ (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray) {D : Set (Torus b.side)},
        MeasurableSet D → (∀ x ∈ D, ∀ d : Bool, torusDistance b.side (s.sparseWholePeriodAnchor root z d) x ≤ 4 * R) →
      ∀ (old : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞), (∀ p, old p ≤ 1) →
      ∀ (survival : ℝ≥0∞), (survival ≤ ∫⁻ x in D, ∫⁻ β, s.sparseWholePeriodBoundedLiveWeight v w
        (s.sparseRootInsert root z x, (ξ, s.sparseWholePeriodDirectArms root z
          (s.sparseWholePeriodCenteredEnd root z 0 x) (s.sparseWholePeriodCenteredEnd root z 1 x) β))
        ∂Bridge.law.prod Bridge.law) →
      let W (F : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞)
          (p : LabelledEndpoints b × WholePeriodPathArray b) :=
        sparseWholePeriodFieldWeight b s.halfTime.val w p.2 * F p
      (ENNReal.ofReal (c / R ^ 3) * survival) * s.sparseWholePeriodRootMass root (.bounded v) (W old) z ξ ≤
        s.sparseWholePeriodRootMass root (.bounded v) (W (s.sparseWholePeriodRootIn root D)) z ξ := by
  obtain ⟨B, hB, hHeat⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let L := (B + 1) / (Real.sqrt (2 * c₀)) ^ 3
  let G := (Real.sqrt (4 * Real.pi * c₁))⁻¹ ^ 3 * Real.exp (-(4 / c₀))
  have hL : 0 < L := div_pos (by linarith only [hB]) (pow_pos (Real.sqrt_pos.2 (by positivity)) 3)
  have hG : 0 < G := by unfold G; positivity
  refine ⟨G ^ 2 / L, div_pos (pow_pos hG 2) hL, ?_⟩
  intro b k s _ _ root v w hw hw₀ R hR hLo hHi hSide z ξ D hD hNear old hOld survival hSurvive W
  let t := s.armDuration.val
  have ht := s.armDuration.property
  let y := s.sparseWholePeriodAnchor root z true
  let z' := s.sparseWholePeriodAnchor root z false
  have hFree : freeTorusHeatKernel b.side (t + t) y z' ≤ ENNReal.ofReal (L / R ^ 3) := by
    refine (hHeat b.side (add_pos ht ht) hSide y z').trans (ENNReal.ofReal_le_ofReal ?_)
    have hS : Real.sqrt (2 * c₀) * R ≤ Real.sqrt (t + t) := by
      rw [← Real.sqrt_sq hR.le, ← Real.sqrt_mul (by positivity : 0 ≤ 2 * c₀)]
      apply Real.sqrt_le_sqrt
      change c₀ * R ^ 2 ≤ t at hLo
      nlinarith only [hLo]
    calc
      _ ≤ B / (Real.sqrt (t + t)) ^ 3 := by
        apply mul_le_of_le_one_right (by positivity)
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      _ ≤ (B + 1) / (Real.sqrt (t + t)) ^ 3 := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (B + 1) / (Real.sqrt (2 * c₀) * R) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hS 3)
      _ = L / R ^ 3 := by rw [mul_pow, div_div]
  have hGaus (x : Torus b.side) (hx : x ∈ D) (d : Fin 2) : ENNReal.ofReal (G / R ^ 3) ≤
      s.sparseWholePeriodDirectGaussian root z d (s.sparseWholePeriodCenteredEnd root z d x) :=
    sparseWholePeriodCenteredEnd_gaussian_lower s root z d x hR hc₀ hc₁ hLo hHi (hNear x hx _)
  have hGain := s.sparseWholePeriodRootMass_boundedTilted_compare_of_direct root v hw hw₀ z ξ hD
    (s.sparseWholePeriodCenteredEnd root z 0) (s.sparseWholePeriodCenteredEnd root z 1)
    (fun x _ ↦ s.sparseWholePeriodCenteredEnd_project root z 0 x)
    (fun x _ ↦ s.sparseWholePeriodCenteredEnd_project root z 1 x)
    (density := ENNReal.ofReal (G / R ^ 3) * ENNReal.ofReal (G / R ^ 3))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.ofReal_pos.2 (div_pos hL (pow_pos hR 3))).ne' ENNReal.ofReal_ne_top hFree
    (fun x hx ↦ mul_le_mul' (hGaus x hx 0) (hGaus x hx 1)) old hOld hSurvive
  have hRatio : (ENNReal.ofReal (G / R ^ 3) * ENNReal.ofReal (G / R ^ 3)) /
      ENNReal.ofReal (L / R ^ 3) = ENNReal.ofReal ((G ^ 2 / L) / R ^ 3) := by
    rw [← ENNReal.ofReal_mul (div_nonneg hG.le (pow_nonneg hR.le _)), ← ENNReal.ofReal_div_of_pos
      (div_pos hL (pow_pos hR 3))]
    congr 1
    field_simp
  dsimp only at hGain
  have hCoeff : ENNReal.ofReal (G / R ^ 3) * ENNReal.ofReal (G / R ^ 3) * survival /
      ENNReal.ofReal (L / R ^ 3) = ENNReal.ofReal ((G ^ 2 / L) / R ^ 3) * survival := by
    rw [← hRatio]
    simp only [ENNReal.div_eq_inv_mul]
    ac_rfl
  rw [hCoeff] at hGain
  exact hGain


end
end BoseEinstein.OpenArmWholePeriodStitch
