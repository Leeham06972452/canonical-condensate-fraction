import BoseEinstein.BridgeDisintegration
import BoseEinstein.ProductDensities

/-!
# Gaussian displacement density in configuration coordinates

Flattening a cubic configuration is measure preserving. The independent
Euclidean displacements have the product of the scalar Gaussian densities.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section

/-- Write the labelled configuration as a function on particle-coordinate pairs. -/
def configurationFlat (b : Box) :
    Configuration b ≃ᵐ (Direction b → AddCircle b.side.val) where
  toFun X p := X p.1 p.2
  invFun z i j := z (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr (fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
  measurable_invFun := measurable_pi_iff.mpr (fun i ↦ measurable_pi_iff.mpr (fun j ↦ measurable_pi_apply (i, j)))

@[simp] theorem configurationFlat_apply (b : Box) (X : Configuration b) (p : Direction b) :
    configurationFlat b X p = X p.1 p.2 := rfl

theorem configurationFlat_preserving (b : Box) :
    MeasurePreserving (configurationFlat b) volume volume := by
  refine ⟨(configurationFlat b).measurable, ?_⟩
  rw [show (volume : Measure (Direction b → AddCircle b.side.val)) =
    Measure.pi (fun _ : Direction b ↦ volume) by rw [volume_pi]]
  symm
  apply Measure.pi_eq
  intro s hs
  have hpre : configurationFlat b ⁻¹' (univ.pi s) =
      univ.pi (fun i : Fin b.particles ↦ univ.pi (fun j : Fin 3 ↦ s (i, j))) := by
    ext X
    simp only [mem_preimage, mem_univ_pi, configurationFlat_apply, Prod.forall]
  rw [Measure.map_apply (configurationFlat b).measurable (MeasurableSet.univ_pi hs), hpre, volume_pi_pi]
  simp_rw [volume_pi_pi]
  exact (Fintype.prod_prod_type (fun p : Direction b ↦ volume (s p))).symm

theorem measurePreserving_configuration_sub (b : Box) (X : Configuration b) :
    MeasurePreserving (fun Y : Configuration b ↦ Y - X) volume volume := by
  let _ : (volume : Measure (Torus b.side)).IsAddLeftInvariant := by
    rw [volume_pi]
    exact Measure.pi.isAddLeftInvariant _
  let _ : (volume : Measure (Configuration b)).IsAddLeftInvariant := by
    rw [volume_pi]
    exact Measure.pi.isAddLeftInvariant _
  let _ : (volume : Measure (Configuration b)).IsAddRightInvariant := IsAddLeftInvariant.isAddRightInvariant
  refine ⟨measurable_id.sub measurable_const, ?_⟩
  simpa only [sub_eq_add_neg] using map_add_right_eq_self (volume : Measure (Configuration b)) (-X)

def displacementPDF (b : Box) (t : ℝ) (z : ConfigurationDisplacement b) : ℝ≥0∞ :=
  ∏ j, gaussianPDF 0 (2 * t).toNNReal (z j)

theorem measurable_displacementPDF (b : Box) (t : ℝ) : Measurable (displacementPDF b t) :=
  Finset.measurable_fun_prod _ (fun j _ ↦
    (measurable_gaussianPDF 0 (2 * t).toNNReal).comp (measurable_pi_apply j))

theorem displacementLaw_eq_withDensity (b : Box) {t : ℝ} (ht : 0 < t) :
    displacementLaw b t = (volume : Measure (ConfigurationDisplacement b)).withDensity (displacementPDF b t) := by
  let v := (2 * t).toNNReal
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr (by positivity : 0 < 2 * t)).ne'
  have hS : ∀ (_ : Direction b), SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 v)) := by
    intro _
    rw [← gaussianReal_of_var_ne_zero 0 hv]
    infer_instance
  have h := @prodMeasure_withDensity_eq (Direction b) ℝ _ _
    (fun _ ↦ (volume : Measure ℝ)) (fun _ ↦ inferInstance)
    (fun _ ↦ gaussianPDF 0 v) (fun _ ↦ measurable_gaussianPDF 0 v) hS
  change Measure.pi (fun _ : Direction b ↦ gaussianReal 0 v) = _
  simp_rw [gaussianReal_of_var_ne_zero 0 hv]
  rw [show (volume : Measure (ConfigurationDisplacement b)) =
    Measure.pi (fun _ : Direction b ↦ volume) by rw [volume_pi]]
  exact h

end
end BoseEinstein
