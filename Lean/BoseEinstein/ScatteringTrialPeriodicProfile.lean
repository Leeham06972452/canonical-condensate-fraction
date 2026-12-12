import BoseEinstein.TorusLocalPosition
import BoseEinstein.CuttingPotentialTransplant
import BoseEinstein.BoundedRepulsionScattering

/-!
# Radial Jastrow factors on the position torus

An integrand supported inside half the period has the same integral in
centered torus coordinates and in physical position space.
-/

namespace BoseEinstein

open MeasureTheory Metric Set
open scoped ENNReal BigOperators

noncomputable section

private def scatteringTrialCenteredCube (L : SideLength) : Set Position :=
  (WithLp.ofLp : Position → Fin 3 → ℝ) ⁻¹'
    univ.pi (fun _ ↦ Ioc (-L.val / 2) (-L.val / 2 + L.val))

private theorem measurableSet_scatteringTrialCenteredCube (L : SideLength) :
    MeasurableSet (scatteringTrialCenteredCube L) :=
  ((measurableSet_pi Set.countable_univ).2 (Or.inl fun _ _ ↦ measurableSet_Ioc)).preimage
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable

private theorem measurePreserving_scatteringTrialCenteredPosition (L : SideLength) :
    MeasurePreserving (centeredPosition L) (volume : Measure (Torus L))
      ((volume : Measure Position).restrict (scatteringTrialCenteredCube L)) := by
  let Q : Set (Fin 3 → ℝ) := univ.pi (fun _ ↦ Ioc (-L.val / 2) (-L.val / 2 + L.val))
  let F (x : Torus L) (j : Fin 3) := ((AddCircle.equivIoc L.val (-L.val / 2)) (x j)).val
  have hF : MeasurePreserving F (volume : Measure (Torus L)) (volume.restrict Q) := by
    change MeasurePreserving F (Measure.pi fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val)))
      ((Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)).restrict Q)
    dsimp only [Q]
    rw [Measure.restrict_pi_pi]
    exact measurePreserving_pi _ _ (fun _ ↦ (measurePreserving_subtype_coe measurableSet_Ioc).comp
      (AddCircle.measurePreserving_equivIoc L.val))
  let E := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hE : MeasurePreserving E volume volume := PiLp.volume_preserving_toLp (Fin 3)
  have hRestrict := hE.restrict_preimage (measurableSet_scatteringTrialCenteredCube L)
  have hPre : E ⁻¹' scatteringTrialCenteredCube L = Q := by
    ext x
    rfl
  rw [hPre] at hRestrict
  exact hRestrict.comp hF

private theorem closedBall_subset_scatteringTrialCenteredCube (L : SideLength) {R : ℝ}
    (hR : R < L.val / 2) : closedBall (0 : Position) R ⊆ scatteringTrialCenteredCube L := by
  intro x hx
  rw [mem_closedBall, dist_zero_right] at hx
  intro j _
  have h := abs_le.mp ((abs_position_apply_le_norm x j).trans hx)
  change -L.val / 2 < x j ∧ x j ≤ -L.val / 2 + L.val
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- A radial integrand whose support fits in the centered torus cube has
the full Euclidean integral at every torus center. -/
theorem scatteringTrial_lintegral_torusDistance_eq_position (L : SideLength) (z : Torus L)
    {R : ℝ} (hR : R < L.val / 2) {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    (hSupport : ∀ r, R < r → F r = 0) :
    (∫⁻ x : Torus L, F (torusDistance L z x)) = ∫⁻ x : Position, F ‖x‖ := by
  let _ : (volume : Measure (Torus L)).IsAddRightInvariant := IsAddLeftInvariant.isAddRightInvariant
  have hShift := measurePreserving_sub_right (volume : Measure (Torus L)) z
  let G (x : Position) := F ‖x‖
  have hG : Measurable G := hF.comp continuous_norm.measurable
  have hMap := measurePreserving_scatteringTrialCenteredPosition L
  simp_rw [← norm_torusLocalPosition L z]
  change (∫⁻ x : Torus L, (G ∘ centeredPosition L) (x - z)) = ∫⁻ x : Position, G x
  rw [hShift.lintegral_comp (hG.comp hMap.measurable)]
  change (∫⁻ x : Torus L, G (centeredPosition L x)) = ∫⁻ x : Position, G x
  rw [hMap.lintegral_comp hG,
    ← lintegral_indicator (measurableSet_scatteringTrialCenteredCube L)]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ scatteringTrialCenteredCube L
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    exact (hSupport _ (lt_of_not_ge (fun h ↦ hx (closedBall_subset_scatteringTrialCenteredCube L hR
      (mem_closedBall.2 (by simpa only [dist_zero_right] using h)))))).symm

/-- A radial scattering profile evaluated at the periodic displacement. -/
def scatteringTrialPeriodicPair (L : SideLength) (f : ℝ → ℝ) (x : Torus L) : ℝ :=
  f (torusDistance L x 0)

theorem scatteringTrialPeriodicPair_sub (L : SideLength) (f : ℝ → ℝ) (x y : Torus L) :
    scatteringTrialPeriodicPair L f (x - y) = f (torusDistance L x y) := by
  apply congrArg f
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro j _
  simp only [dist_eq_norm, Pi.sub_apply, Pi.zero_apply, sub_zero]

theorem scatteringTrialPeriodicPair_even (L : SideLength) (f : ℝ → ℝ) (x : Torus L) :
    scatteringTrialPeriodicPair L f (-x) = scatteringTrialPeriodicPair L f x := by
  rw [← zero_sub x, scatteringTrialPeriodicPair_sub, torusDistance_comm]
  rfl

theorem measurable_scatteringTrialPeriodicPair (L : SideLength) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (scatteringTrialPeriodicPair L f) :=
  hf.comp ((continuous_torusDistance L).comp (continuous_id.prodMk continuous_const)).measurable

theorem scatteringTrialPeriodicPair_mem_Icc (L : SideLength) {f : ℝ → ℝ}
    (hf : ∀ r, 0 ≤ r → f r ∈ Icc (0 : ℝ) 1) (x : Torus L) :
    scatteringTrialPeriodicPair L f x ∈ Icc (0 : ℝ) 1 := hf _ (Real.sqrt_nonneg _)

theorem integral_scatteringTrialPeriodicPair_deficit_le (L : SideLength) (z : Torus L)
    {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hOne : ∀ r, R < r → f r = 1) :
    (∫⁻ x : Torus L, ENNReal.ofReal (1 - scatteringTrialPeriodicPair L f (x - z) ^ 2)) ≤
      ENNReal.ofReal (4 * Real.pi * R ^ 3) := by
  let Q : Set (Torus L) := {x | 0 ≤ torusDistance L z x ∧ torusDistance L z x ≤ R}
  have hD : Measurable (torusDistance L z) :=
    ((continuous_torusDistance L).comp (continuous_const.prodMk continuous_id)).measurable
  have hQ : MeasurableSet Q :=
    (measurableSet_le measurable_const hD).inter (measurableSet_le hD measurable_const)
  calc
    _ ≤ ∫⁻ x : Torus L, Q.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal (1 - scatteringTrialPeriodicPair L f (x - z) ^ 2) ≤ _
      rw [scatteringTrialPeriodicPair_sub, torusDistance_comm L x z]
      by_cases hx : torusDistance L z x ≤ R
      · rw [indicator_of_mem (show x ∈ Q from ⟨Real.sqrt_nonneg _, hx⟩), ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (sub_le_self _ (sq_nonneg _))
      · rw [indicator_of_notMem (show x ∉ Q from fun h ↦ hx h.2), hOne _ (lt_of_not_ge hx)]
        simp
    _ = volume Q := by rw [lintegral_indicator hQ]; simp
    _ ≤ _ := (volume_torusShell_le L z (a := 0) (R := R) le_rfl hR).trans_eq
      (congrArg ENNReal.ofReal (by ring))

/-- When the range fits in the centered cube, the existing periodic
potential has precisely its radial value at the periodic distance. -/
theorem BoundedRepulsion.periodize_eq_radial_torusDistance (v : BoundedRepulsion)
    (L : SideLength) (hR : v.range < L.val / 2) (x : Torus L) :
    v.periodize L x = v.radialValue (torusDistance L x 0) := by
  have hProject : (fun j ↦ ((centeredPosition L x j : ℝ) : AddCircle L.val)) = x := by
    funext j
    exact centralCoordinate_projects L (x j)
  have hCoord (j : Fin 3) : |centeredPosition L x j| ≤ L.val / 2 := by
    have h := ((AddCircle.equivIoc L.val (-L.val / 2)) (x j)).property
    change -L.val / 2 < centeredPosition L x j ∧ centeredPosition L x j ≤ -L.val / 2 + L.val at h
    exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  calc
    v.periodize L x = v.periodize L (fun j ↦ ((centeredPosition L x j : ℝ) : AddCircle L.val)) :=
      congrArg (v.periodize L) hProject.symm
    _ = v.value (centeredPosition L x) :=
      boundedRepulsion_periodize_coe_eq_of_fits v L _ hCoord (by linarith)
    _ = v.radialValue (torusDistance L x 0) := by
      rw [torusDistance_zero_eq_norm_centeredPosition, v.radialValue_norm]

end
end BoseEinstein
