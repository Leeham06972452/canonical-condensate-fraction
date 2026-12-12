import BoseEinstein.CanonicalInteractionDilation
import BoseEinstein.PermutationTrace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The canonical partition trace under spatial dilation. -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem map_volume_canonicalDilationCircle (L s : SideLength) :
    (volume : Measure (AddCircle L.val)).map (canonicalDilationCircle L s) =
      ENNReal.ofReal s.val⁻¹ • (volume : Measure (AddCircle (canonicalDilationSide L s).val)) := by
  let L' := canonicalDilationSide L s
  let f (x : ℝ) := s.val * x
  let q (x : ℝ) := (x : AddCircle L'.val)
  let κ := ENNReal.ofReal s.val⁻¹
  have hQ := AddCircle.measurePreserving_mk L.val 0
  have hQ' := AddCircle.measurePreserving_mk L'.val 0
  have hf : Measurable f := measurable_const.mul measurable_id
  have hIco : f ⁻¹' Ioc 0 (s.val * L.val) = Ioc 0 L.val := by
    ext x
    simp only [mem_preimage, mem_Ioc, f, mul_pos_iff_of_pos_left s.property, mul_le_mul_iff_of_pos_left s.property]
  have hMap : ((volume : Measure ℝ).restrict (Ioc 0 L.val)).map f =
      κ • ((volume : Measure ℝ).restrict (Ioc 0 (s.val * L.val))) := by
    ext A hA
    rw [Measure.map_apply hf hA, Measure.restrict_apply (hf hA), Measure.smul_apply,
      smul_eq_mul, Measure.restrict_apply hA, ← hIco, ← preimage_inter]
    change (volume : Measure ℝ) ((s.val • ·) ⁻¹' (A ∩ Ioc 0 (s.val * L.val))) = _
    rw [Measure.addHaar_preimage_smul _ s.property.ne', Module.finrank_self, pow_one,
      abs_of_pos (inv_pos.2 s.property)]
  rw [← hQ.map_eq, Measure.map_map (continuous_canonicalDilationCircle L s).measurable hQ.measurable,
    show canonicalDilationCircle L s ∘ (fun x : ℝ ↦ (x : AddCircle L.val)) = q ∘ f from
      funext (canonicalDilationCircle_coe L s),
    ← Measure.map_map hQ'.measurable hf, zero_add, hMap,
    Measure.map_smul _ hQ'.measurable.aemeasurable]
  have hApplied : (volume.restrict (Ioc 0 L'.val)).map q = volume := by
    simpa only [zero_add] using hQ'.map_eq
  exact congrArg (fun m ↦ κ • m) hApplied

private theorem map_volume_canonicalDilationConfiguration (b : Box) (s : SideLength) :
    (volume : Measure (Configuration b)).map (canonicalDilationConfiguration b s) =
      (ENNReal.ofReal s.val⁻¹) ^ Fintype.card (Direction b) •
        (volume : Measure (Configuration (canonicalDilationBox b s))) := by
  let B := canonicalDilationBox b s
  let κ := ENNReal.ofReal s.val⁻¹
  have hG : (configurationFlat B) ∘ canonicalDilationConfiguration b s =
      (fun (z : Direction b → AddCircle b.side.val) j ↦ canonicalDilationCircle b.side s (z j)) ∘ configurationFlat b := rfl
  have hGm : Measurable (fun (z : Direction b → AddCircle b.side.val) j ↦
      canonicalDilationCircle b.side s (z j)) :=
    measurable_pi_iff.mpr (fun j ↦
      (continuous_canonicalDilationCircle b.side s).measurable.comp (measurable_pi_apply j))
  let μ : Measure (Configuration B) := (volume : Measure (Configuration b)).map (canonicalDilationConfiguration b s)
  let ν : Measure (Configuration B) := κ ^ Fintype.card (Direction b) • volume
  have hMap : μ.map (configurationFlat B) = ν.map (configurationFlat B) := by
    dsimp only [μ, ν]
    rw [Measure.map_map (configurationFlat B).measurable (continuous_canonicalDilationConfiguration b s).measurable,
      hG, ← Measure.map_map hGm (configurationFlat b).measurable, (configurationFlat_preserving b).map_eq,
      Measure.map_smul _ (configurationFlat B).measurable.aemeasurable, (configurationFlat_preserving B).map_eq,
      volume_pi, Measure.pi_map_pi (fun _ ↦ (continuous_canonicalDilationCircle b.side s).measurable.aemeasurable)]
    simp_rw [map_volume_canonicalDilationCircle]
    let _ : ∀ _ : Direction b, IsFiniteMeasure (κ • (volume : Measure (AddCircle B.side.val))) :=
      fun _ ↦ ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top volume univ)⟩
    apply Measure.pi_eq
    intro A hA
    rw [Measure.smul_apply, smul_eq_mul, volume_pi_pi]
    simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, κ]
    rfl
  have hInv := congrArg (fun m : Measure (Direction B → AddCircle B.side.val) ↦
    m.map (configurationFlat B).symm) hMap
  simpa only [Measure.map_map (configurationFlat B).symm.measurable (configurationFlat B).measurable,
    MeasurableEquiv.symm_comp_self, Measure.map_id] using hInv

private theorem map_endpointVolume_canonicalDilationEndpoints (b : Box) (s : SideLength) :
    (EndpointVolume b).map (canonicalDilationEndpoints b s) =
      ((ENNReal.ofReal s.val⁻¹) ^ Fintype.card (Direction b)) ^ 2 •
        EndpointVolume (canonicalDilationBox b s) := by
  let B := canonicalDilationBox b s
  let f := canonicalDilationConfiguration b s
  let μ : Measure (Configuration B) := volume
  let κ := (ENNReal.ofReal s.val⁻¹) ^ Fintype.card (Direction b)
  have hF := (continuous_canonicalDilationConfiguration b s).measurable
  change ((volume : Measure (Configuration b)).prod volume).map (Prod.map f f) = (κ ^ 2) • (μ.prod μ)
  rw [← Measure.map_prod_map _ _ hF hF, map_volume_canonicalDilationConfiguration,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, pow_two]

/-- Interaction amplitude for a spatial dilation in the native kinetic units. -/
def canonicalKineticDilationAmplitude (s : SideLength) : SideLength :=
  ⟨(s.val ^ 2)⁻¹, inv_pos.2 (pow_pos s.property 2)⟩

private theorem interactionKernel_canonicalDilation (b : Box) (v : Interaction) (s : SideLength)
    {t : ℝ} (ht : 0 < t) (p : LabelledEndpoints b) :
    interactionKernel (canonicalDilationBox b s) (v.canonicalDilation s (canonicalKineticDilationAmplitude s))
      (s.val ^ 2 * t) (canonicalDilationEndpoints b s p) =
      s.val⁻¹ ^ Fintype.card (Direction b) * interactionKernel b v t p := by
  have h := bridgeEndpointKernel_canonicalDilation b v s (canonicalKineticDilationAmplitude s) ht p
  rw [show t / (canonicalKineticDilationAmplitude s).val = s.val ^ 2 * t by
    unfold canonicalKineticDilationAmplitude; rw [div_inv_eq_mul, mul_comm]] at h
  simpa only [interactionKernel, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (inv_nonneg.2 s.property.le)]
    using congrArg ENNReal.toReal h

set_option maxHeartbeats 1200000 in
private theorem integral_permutationLoopPair_canonicalDilation (b : Box) (v : Interaction) (s : SideLength)
    {t : ℝ} (ht : 0 < t) (σ : Equiv.Perm (Fin b.particles)) :
    (∫ p, permutationLoopPair (canonicalDilationBox b s)
      (v.canonicalDilation s (canonicalKineticDilationAmplitude s)) (s.val ^ 2 * t) σ p
      ∂EndpointVolume (canonicalDilationBox b s)) =
      ∫ p, permutationLoopPair b v t σ p ∂EndpointVolume b := by
  let B := canonicalDilationBox b s
  let v' := v.canonicalDilation s (canonicalKineticDilationAmplitude s)
  let F := permutationLoopPair B v' (s.val ^ 2 * t) σ
  let f := canonicalDilationEndpoints b s
  let c := s.val⁻¹ ^ Fintype.card (Direction b)
  have hM : Measurable f := (continuous_canonicalDilationConfiguration b s).measurable.prodMap
    (continuous_canonicalDilationConfiguration b s).measurable
  have hF : Measurable F := by
    exact (measurable_interactionKernel B v' _).mul ((measurable_interactionKernel B v' _).comp
      (measurable_fst.prodMk ((relabelConfiguration B σ).measurable.comp measurable_snd)))
  have h := integral_map (μ := EndpointVolume b) hM.aemeasurable hF.aestronglyMeasurable
  rw [show (EndpointVolume b).map f = ((ENNReal.ofReal s.val⁻¹) ^ Fintype.card (Direction b)) ^ 2 •
      EndpointVolume B from map_endpointVolume_canonicalDilationEndpoints b s,
    integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (inv_nonneg.2 s.property.le), smul_eq_mul] at h
  have hPoint (p : LabelledEndpoints b) : F (f p) = c ^ 2 * permutationLoopPair b v t σ p := by
    unfold F f permutationLoopPair
    rw [interactionKernel_canonicalDilation b v s ht p,
      show ((canonicalDilationEndpoints b s p).1,
        relabelConfiguration B σ (canonicalDilationEndpoints b s p).2) =
        canonicalDilationEndpoints b s (p.1, relabelConfiguration b σ p.2) by
          apply Prod.ext
          · rfl
          · funext i
            simp only [relabelConfiguration_apply, canonicalDilationEndpoints, canonicalDilationConfiguration],
      interactionKernel_canonicalDilation b v s ht]
    unfold c
    ring
  simp_rw [hPoint, integral_const_mul] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero s.property.ne'))) h

/-- Rescaling the native kinetic and potential energies by the same factor
preserves the canonical partition function at the rescaled temperature. -/
theorem interactionPartitionFunction_canonicalDilation (b : Box) (v : Interaction) (T : Temperature) (s : SideLength) :
    let A := canonicalKineticDilationAmplitude s
    let T' : Temperature := ⟨A.val * T.val, mul_pos A.property T.property⟩
    interactionPartitionFunction (canonicalDilationBox b s) (v.canonicalDilation s A) T' =
      interactionPartitionFunction b v T := by
  intro A T'
  have ht : T'.val⁻¹ / 2 = s.val ^ 2 * (T.val⁻¹ / 2) := by
    unfold T' A canonicalKineticDilationAmplitude
    simp only [mul_inv, inv_inv]
    ring
  rw [interactionPartitionFunction_eq_symmetrizedCycleTrace, interactionPartitionFunction_eq_symmetrizedCycleTrace, ht]
  unfold symmetrizedCycleTrace
  apply congrArg (fun x : ℝ ↦ (b.particles.factorial : ℝ)⁻¹ * x)
  refine Finset.sum_congr rfl (fun σ _ ↦ ?_)
  exact integral_permutationLoopPair_canonicalDilation b v s (half_pos (inv_pos.2 T.property)) σ

end
end BoseEinstein
