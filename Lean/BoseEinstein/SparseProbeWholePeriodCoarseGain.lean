import BoseEinstein.SparseProbeWholePeriodDirect
import BoseEinstein.StaticProbeRootCenteredGeometry

/-! The warm direct replant gain has the inverse coarse-volume coefficient. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge
open OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect
open private staticProbeCenteredDisplacement staticProbeCenteredDisplacement_project staticProbeCenteredDisplacement_sq
  from BoseEinstein.StaticProbeRootCenteredGeometry

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- The centered Euclidean endpoint of a warm replacement bridge. -/
def sparseWholePeriodCenteredEnd [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (d : Fin 2) (x : Torus b.side) : Point :=
  let y := s.sparseWholePeriodAnchor root z (sparseRootArmIndex s root d).2
  localTorusPositionLift b.side y + staticProbeCenteredDisplacement b.side y x

theorem sparseWholePeriodCenteredEnd_project [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (d : Fin 2) (x : Torus b.side) :
    localTorusPositionProject b.side (s.sparseWholePeriodCenteredEnd root z d x) = x := by
  unfold sparseWholePeriodCenteredEnd
  rw [localTorusPositionProject_add, localTorusPositionProject_lift]
  funext j
  change _ + ((staticProbeCenteredDisplacement b.side _ x j : ℝ) : AddCircle b.side.val) = x j
  rw [staticProbeCenteredDisplacement_project, add_sub_cancel]

theorem measurable_sparseWholePeriodCenteredEnd [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (d : Fin 2) :
    Measurable (s.sparseWholePeriodCenteredEnd root z d) := by
  let a := s.sparseWholePeriodAnchor root z (sparseRootArmIndex s root d).2
  apply measurable_const.add
  apply Measurable.of_eval
  intro j
  exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc b.side.val (-b.side.val / 2)).measurable.comp
    ((measurable_pi_apply j).sub (measurable_const (a := a j))))

private theorem sparseWholePeriodCenteredEnd_gaussian_lower [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (d : Fin 2) (x : Torus b.side)
    {R c₀ c₁ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hLo : c₀ * R ^ 2 ≤ s.armDuration.val) (hHi : s.armDuration.val ≤ c₁ * R ^ 2)
    (hNear : torusDistance b.side (s.sparseWholePeriodAnchor root z (sparseRootArmIndex s root d).2) x ≤ 4 * R) :
    ENNReal.ofReal (((Real.sqrt (4 * Real.pi * c₁))⁻¹ ^ 3 * Real.exp (-(4 / c₀))) / R ^ 3) ≤
      s.sparseWholePeriodDirectGaussian root z d (s.sparseWholePeriodCenteredEnd root z d x) := by
  let u := s.sparseWholePeriodAnchor root z (sparseRootArmIndex s root d).2
  let d0 := staticProbeCenteredDisplacement b.side u x
  have hDisp : (fun j ↦ s.sparseWholePeriodCenteredEnd root z d x j -
      localTorusPositionLift b.side u j) = d0 := by
    funext j
    change localTorusPositionLift b.side u j + d0 j - localTorusPositionLift b.side u j = d0 j
    ring
  change _ ≤ deletionArmDirectGaussian s.armDuration.val (fun j ↦ s.sparseWholePeriodCenteredEnd root z d x j -
    localTorusPositionLift b.side u j)
  rw [hDisp]
  apply deletionArmDirectGaussian_lower hR hc₀ hc₁ hLo hHi
  rw [staticProbeCenteredDisplacement_sq]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hNear 2

set_option maxHeartbeats 1600000 in
/-- The actual warm local root comparison has a uniform positive scalar
times the reciprocal coarse volume. The only stochastic input here is the
surviving weighted mass of the two proposed direct bridges. -/
theorem exists_sparseWholePeriodRootMass_replant_coarseWidth {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) [Subsingleton s.Active] [Fintype s.Exterior]
        (root : s.Active) (a : {r : ℝ // 0 < r}) {w : Torus b.side → ℝ}, Measurable w → (∀ x, 0 ≤ w x) →
      ∀ {R : ℝ}, 0 < R → c₀ * R ^ 2 ≤ s.armDuration.val → s.armDuration.val ≤ c₁ * R ^ 2 →
        s.armDuration.val + s.armDuration.val ≤ b.side.val ^ 2 →
      ∀ (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray) {D : Set (Torus b.side)},
        MeasurableSet D → (∀ x ∈ D, ∀ d : Bool, torusDistance b.side (s.sparseWholePeriodAnchor root z d) x ≤ 4 * R) →
      ∀ (old : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞), (∀ p, old p ≤ 1) →
      ∀ (survival : ℝ≥0∞), (survival ≤ ∫⁻ x in D, ∫⁻ β, s.sparseWholePeriodLiveWeight a.val w
        (s.sparseRootInsert root z x, (ξ, s.sparseWholePeriodDirectArms root z
          (s.sparseWholePeriodCenteredEnd root z 0 x) (s.sparseWholePeriodCenteredEnd root z 1 x) β))
        ∂Bridge.law.prod Bridge.law) →
      let W (F : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞)
          (p : LabelledEndpoints b × WholePeriodPathArray b) :=
        sparseWholePeriodFieldWeight b s.halfTime.val w p.2 * F p
      (ENNReal.ofReal (c / R ^ 3) * survival) * s.sparseWholePeriodRootMass root (.hardSphere a) (W old) z ξ ≤
        s.sparseWholePeriodRootMass root (.hardSphere a) (W (s.sparseWholePeriodRootIn root D)) z ξ := by
  obtain ⟨B, hB, hHeat⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let L := (B + 1) / (Real.sqrt (2 * c₀)) ^ 3
  let G := (Real.sqrt (4 * Real.pi * c₁))⁻¹ ^ 3 * Real.exp (-(4 / c₀))
  have hL : 0 < L := div_pos (by linarith only [hB]) (pow_pos (Real.sqrt_pos.2 (by positivity)) 3)
  have hG : 0 < G := by unfold G; positivity
  refine ⟨G ^ 2 / L, div_pos (pow_pos hG 2) hL, ?_⟩
  intro b k s _ _ root a w hw hw₀ R hR hLo hHi hSide z ξ D hD hNear old hOld survival hSurvive W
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
    s.sparseWholePeriodCenteredEnd_gaussian_lower root z d x hR hc₀ hc₁ hLo hHi (hNear x hx _)
  have hGain := s.sparseWholePeriodRootMass_tilted_compare_of_direct root a hw hw₀ z ξ hD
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
