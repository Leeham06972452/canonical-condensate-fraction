import BoseEinstein.StaticProbeRootReplantIntegrated
import BoseEinstein.SparseFieldSmoothingGaussian

/-! The coarse-width coefficient in the actual cold root replant comparison. -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open OpenArmFreezeContext
open scoped ENNReal

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

private def staticProbeCenteredDisplacement (L : SideLength) (a x : Torus L) : Point :=
  fun j ↦ ((AddCircle.equivIoc L.val (-L.val / 2)) (x j - a j)).val

private theorem staticProbeCenteredDisplacement_project (L : SideLength) (a x : Torus L) (j : Fin 3) :
    ((staticProbeCenteredDisplacement L a x j : ℝ) : AddCircle L.val) = x j - a j :=
  (AddCircle.equivIoc L.val (-L.val / 2)).symm_apply_apply (x j - a j)

private theorem staticProbeCenteredDisplacement_sq (L : SideLength) (a x : Torus L) :
    (∑ j, staticProbeCenteredDisplacement L a x j ^ 2) = (torusDistance L a x) ^ 2 := by
  rw [torusDistance, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))]
  apply Finset.sum_congr rfl
  intro j _
  have h := ((AddCircle.equivIoc L.val (-L.val / 2)) (x j - a j)).property
  have hAbs : |staticProbeCenteredDisplacement L a x j| ≤ L.val / 2 := by
    change -L.val / 2 < staticProbeCenteredDisplacement L a x j ∧
      staticProbeCenteredDisplacement L a x j ≤ -L.val / 2 + L.val at h
    exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hNorm : ‖(staticProbeCenteredDisplacement L a x j : AddCircle L.val)‖ =
      |staticProbeCenteredDisplacement L a x j| :=
    (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr
      (by simpa only [abs_of_pos L.property] using hAbs)
  rw [dist_comm, dist_eq_norm, ← staticProbeCenteredDisplacement_project, hNorm, sq_abs]

/-- Use the nearest Euclidean displacement from the anchor to the new torus root. -/
def staticProbeRootCenteredEnd (b : Box) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (d : Fin 2) (x : Torus b.side) : Point :=
  let a := staticProbeRootAnchor b τ σ root e.1.1 d
  localTorusPositionLift b.side a + staticProbeCenteredDisplacement b.side a x

/-- The centered direct lift pins exactly the proposed root. -/
theorem staticProbeRootCenteredEnd_project (b : Box) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (d : Fin 2) (x : Torus b.side) :
    localTorusPositionProject b.side (staticProbeRootCenteredEnd b τ σ root e d x) = x := by
  unfold staticProbeRootCenteredEnd
  rw [localTorusPositionProject_add, localTorusPositionProject_lift]
  funext j
  change _ + ((staticProbeCenteredDisplacement b.side _ x j : ℝ) : AddCircle b.side.val) = x j
  rw [staticProbeCenteredDisplacement_project, add_sub_cancel]

private theorem staticProbeRootCenteredEnd_gaussian_lower (b : Box) (τ σ : Equiv.Perm (Fin b.particles))
    (root : Fin b.particles) (e : SubperiodFrozenMarkExterior b (Frozen root)) (d : Fin 2) (x : Torus b.side)
    {t R a A : ℝ} (hR : 0 < R) (ha : 0 < a) (hA : 0 < A) (hLo : a * R ^ 2 ≤ t) (hHi : t ≤ A * R ^ 2)
    (hNear : torusDistance b.side (staticProbeRootAnchor b τ σ root e.1.1 d) x ≤ 4 * R) :
    ENNReal.ofReal (((Real.sqrt (4 * Real.pi * A))⁻¹ ^ 3 * Real.exp (-(4 / a))) / R ^ 3) ≤
      staticProbeRootDirectGaussian b t τ σ root e d (staticProbeRootCenteredEnd b τ σ root e d x) := by
  let u := staticProbeRootAnchor b τ σ root e.1.1 d
  let z := staticProbeCenteredDisplacement b.side u x
  have hDisp : (fun j ↦ staticProbeRootCenteredEnd b τ σ root e d x j -
      localTorusPositionLift b.side u j) = z := by
    funext j
    change localTorusPositionLift b.side u j + z j - localTorusPositionLift b.side u j = z j
    ring
  unfold staticProbeRootDirectGaussian
  change _ ≤ deletionArmDirectGaussian t (fun j ↦ staticProbeRootCenteredEnd b τ σ root e d x j -
    localTorusPositionLift b.side u j)
  rw [hDisp]
  apply deletionArmDirectGaussian_lower hR ha hA hLo hHi
  rw [staticProbeCenteredDisplacement_sq]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hNear 2

set_option maxHeartbeats 2000000 in
/-- With both anchors within four coarse widths, the true replant gain is the
surviving direct mass times a uniform positive constant over coarse-cell volume. -/
theorem exists_staticProbeRootLocalMass_replant_coarseWidth {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (b : Box) (v : Interaction) {l t R : ℝ} (_hl : 0 ≤ l) (ht : 0 < t),
        0 < R → a * R ^ 2 ≤ t → t ≤ A * R ^ 2 → t + t ≤ b.side.val ^ 2 →
      ∀ (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
        (w : Torus b.side → ℝ), Measurable w → (∀ x, 0 ≤ w x) →
      ∀ (M : ℝ), (∀ x, |w x| ≤ M) →
      ∀ (e : SubperiodFrozenMarkExterior b (Frozen root)) (D : Set (Torus b.side)), MeasurableSet D →
        (∀ x ∈ D, ∀ d : Fin 2, torusDistance b.side (staticProbeRootAnchor b τ σ root e.1.1 d) x ≤ 4 * R) →
      ∀ (old new : SubperiodFrozenMarkSample b (Frozen root) → ℝ≥0∞),
        (∀ x s, old ((e, fun _ ↦ x), s) ≤ 1) → Measurable new →
      ∀ (p : ℝ≥0∞), p ≤ staticProbeRootDirectSurvivingMass b v t τ σ root w e D
        (staticProbeRootCenteredEnd b τ σ root e 0) (staticProbeRootCenteredEnd b τ σ root e 1) new →
      (ENNReal.ofReal (c / R ^ 3) * p) * staticProbeRootLocalMass b v l ht τ σ root w old e ≤
        staticProbeRootLocalMass b v l ht τ σ root w new e := by
  obtain ⟨B, hB, hHeat⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let L := (B + 1) / (Real.sqrt (2 * a)) ^ 3
  let G := (Real.sqrt (4 * Real.pi * A))⁻¹ ^ 3 * Real.exp (-(4 / a))
  have hL : 0 < L := div_pos (by linarith only [hB]) (pow_pos (Real.sqrt_pos.2 (by positivity)) 3)
  have hG : 0 < G := by
    unfold G
    positivity
  refine ⟨G ^ 2 / L, div_pos (pow_pos hG 2) hL, ?_⟩
  intro b v l t R hl ht hR hLo hHi hSide τ σ root w hw hw₀ M hwM e D hD hNear old new hOld hNew p hp
  let fill : CanonicalSubperiodLift b := ((root, 0), 0, 0, fun _ ↦ ContinuousMap.const _ 0)
  let y := staticProbeRootAnchor b τ σ root e.1.1 0
  let z := staticProbeRootAnchor b τ σ root e.1.1 1
  have hFree : freeTorusHeatKernel b.side (t + t) y z ≤ ENNReal.ofReal (L / R ^ 3) := by
    refine (hHeat b.side (add_pos ht ht) hSide y z).trans (ENNReal.ofReal_le_ofReal ?_)
    have hS : Real.sqrt (2 * a) * R ≤ Real.sqrt (t + t) := by
      rw [← Real.sqrt_sq hR.le, ← Real.sqrt_mul (by positivity : 0 ≤ 2 * a)]
      apply Real.sqrt_le_sqrt
      nlinarith only [hLo]
    calc
      _ ≤ B / (Real.sqrt (t + t)) ^ 3 := by
        apply mul_le_of_le_one_right (by positivity)
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      _ ≤ (B + 1) / (Real.sqrt (t + t)) ^ 3 := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (B + 1) / (Real.sqrt (2 * a) * R) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hS 3)
      _ = L / R ^ 3 := by rw [mul_pow, div_div]
  have hGaus (x : Torus b.side) (hx : x ∈ D) (d : Fin 2) :
      ENNReal.ofReal (G / R ^ 3) ≤ staticProbeRootDirectGaussian b t τ σ root e d
        (staticProbeRootCenteredEnd b τ σ root e d x) :=
    staticProbeRootCenteredEnd_gaussian_lower b τ σ root e d x hR ha hA hLo hHi (hNear x hx d)
  have hGain := staticProbeRootLocalMass_replant b v hl ht τ σ root hw hw₀ hwM e fill hD
    (staticProbeRootCenteredEnd b τ σ root e 0) (staticProbeRootCenteredEnd b τ σ root e 1)
    (fun x _ ↦ staticProbeRootCenteredEnd_project b τ σ root e 0 x)
    (fun x _ ↦ staticProbeRootCenteredEnd_project b τ σ root e 1 x)
    old new hOld hNew (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.ofReal_pos.2 (div_pos hL (pow_pos hR 3))).ne' ENNReal.ofReal_ne_top hFree
    (fun x hx ↦ mul_le_mul' (hGaus x hx 0) (hGaus x hx 1)) hp
  have hRatio : (ENNReal.ofReal (G / R ^ 3) * ENNReal.ofReal (G / R ^ 3)) /
      ENNReal.ofReal (L / R ^ 3) = ENNReal.ofReal ((G ^ 2 / L) / R ^ 3) := by
    rw [← ENNReal.ofReal_mul (div_nonneg hG.le (pow_nonneg hR.le 3)),
      ← ENNReal.ofReal_div_of_pos (div_pos hL (pow_pos hR 3))]
    congr 1
    field_simp
  rw [show ENNReal.ofReal (G / R ^ 3) * ENNReal.ofReal (G / R ^ 3) * p / ENNReal.ofReal (L / R ^ 3) =
      (ENNReal.ofReal (G / R ^ 3) * ENNReal.ofReal (G / R ^ 3) / ENNReal.ofReal (L / R ^ 3)) * p from by
    simp only [ENNReal.div_eq_inv_mul]; ac_rfl, hRatio] at hGain
  exact hGain

end
end BoseEinstein
