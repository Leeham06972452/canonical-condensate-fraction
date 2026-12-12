import BoseEinstein.DeletionTransportAcceptedTorusMixture
import BoseEinstein.DeletionTransportProjectedTV

/-! # Pushforward of the actual resampling mixture to the retained remainder -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

noncomputable section

variable {I X Y D : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X] [MeasurableSpace Y]

/-- The surviving position array keeps all retained labels except the one
distinguished label that the accepted sampler holds in common. -/
def deletionRetainedRemainder (initial : I) (u : I → X) : {i // i ≠ initial} → X :=
  fun i ↦ u i

omit [Fintype I] [DecidableEq I] in
theorem measurable_deletionRetainedRemainder (initial : I) :
    Measurable (deletionRetainedRemainder (X := X) initial) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply i.val

/-- The pushforward of the section likelihood is the law obtained by
resampling the chosen positions from their tilted conditional kernel and
then dropping the distinguished mark. -/
theorem deletionSectionLikelihood_map_retainedRemainder
    (μ : Measure X) [IsFiniteMeasure μ] (S : Finset I) (initial : I)
    {F G : (I → X) → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hf₀ : ∀ v, 0 ≤ F v) (hInt : Integrable F (Measure.pi fun _ : I ↦ μ)) :
    let μOut := Measure.pi (fun _ : {i // i ∉ S} ↦ μ)
    let μS := Measure.pi (fun _ : S ↦ μ)
    let μI := Measure.pi (fun _ : I ↦ μ)
    let split := splitConfinedGroups (fun _ : I ↦ X) S
    let f := F ∘ split.symm
    let g := G ∘ split.symm
    let ext := deletionExteriorMeasure μOut μS f
    let base := μI.withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity μI F u))
    let R := deletionSectionLikelihood (fun _ : I ↦ μ) S F G
    (∀ᵐ y ∂ext, 0 < ∫ v, g (y, v) ∂μS) →
    (∀ᵐ y ∂ext, ∀ᵐ v ∂μS, f (y, v) = 0 → g (y, v) = 0) →
    (base.withDensity (fun u ↦ ENNReal.ofReal (R u))).map (deletionRetainedRemainder initial) =
      (ext ⊗ₘ deletionExteriorConditional μS g).map
        (deletionRetainedRemainder initial ∘ split.symm) := by
  intro μOut μS μI split f g ext base R hZ hSupp
  have hSplit : (base.withDensity (fun u ↦ ENNReal.ofReal (R u))).map split =
      ext ⊗ₘ deletionExteriorConditional μS g :=
    deletionSectionLikelihood_withDensity_map_split (fun _ : I ↦ μ) S hF hG hf₀ hInt hZ hSupp
  rw [← hSplit, Measure.map_map ((measurable_deletionRetainedRemainder initial).comp split.symm.measurable)
    split.measurable]
  simp only [Function.comp_assoc, MeasurableEquiv.symm_comp_self, Function.comp_id]

omit [Fintype I] [DecidableEq I] in
/-- Projecting the weighted density and mixing the individual projected
positive laws are exactly the same operation on the finite draw family. -/
theorem averagedDeletionLikelihood_map_eq_sum
    (π : Measure X) (s : Finset D) (w : D → ℝ) (R : D → X → ℝ)
    (hw : ∀ d ∈ s, 0 ≤ w d) (hr : ∀ d ∈ s, ∀ x, 0 ≤ R d x)
    (hR : ∀ d ∈ s, Measurable (R d))
    (φ : X → Y) (hφ : Measurable φ) :
    (π.withDensity (fun x ↦ ENNReal.ofReal (averagedDeletionLikelihood s w R x))).map φ =
      ∑ d ∈ s, ENNReal.ofReal (w d) • (π.withDensity (fun x ↦ ENNReal.ofReal (R d x))).map φ := by
  classical
  have hAt (x : X) :
      ENNReal.ofReal (averagedDeletionLikelihood s w R x) =
        ∑ d ∈ s, ENNReal.ofReal (w d) * ENNReal.ofReal (R d x) := by
    unfold averagedDeletionLikelihood
    rw [ENNReal.ofReal_sum_of_nonneg (fun d hd ↦ mul_nonneg (hw d hd) (hr d hd x))]
    exact Finset.sum_congr rfl fun d hd ↦ ENNReal.ofReal_mul (hw d hd)
  ext t ht
  rw [Measure.map_apply hφ ht, withDensity_apply _ (hφ ht), Measure.finsetSum_apply]
  simp_rw [hAt]
  rw [lintegral_finsetSum s (f := fun d x ↦ ENNReal.ofReal (w d) * ENNReal.ofReal (R d x))
    (fun d hd ↦ measurable_const.mul (hR d hd).ennreal_ofReal)]
  apply Finset.sum_congr rfl
  intro d hd
  rw [lintegral_const_mul _ (hR d hd).ennreal_ofReal, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply hφ ht, withDensity_apply _ (hφ ht)]

omit [Fintype I] [DecidableEq I] in
/-- The centered finite-volume second moment controls the projected
discrepancy after deleting the distinguished retained label. -/
theorem deletionRetainedRemainder_totalVariation_le (initial : I) {π : Measure (I → X)}
    [IsProbabilityMeasure π] {R : (I → X) → ℝ} {C : ℝ}
    (hR : Integrable R π) (hSq : Integrable (fun u ↦ (R u - 1) ^ 2) π)
    (hC : (∫ u, (R u - 1) ^ 2 ∂π) ≤ C) :
    SignedMeasure.totalVariation
      ((π.withDensityᵥ R).map (deletionRetainedRemainder initial) -
        π.toSignedMeasure.map (deletionRetainedRemainder initial)) Set.univ ≤
      ENNReal.ofReal (Real.sqrt C) := by
  have hBase : π.withDensityᵥ (fun _ ↦ (1 : ℝ)) = π.toSignedMeasure := by
    rw [← deletion_withDensity_toSignedMeasure (integrable_const _)
      (Filter.Eventually.of_forall fun _ ↦ zero_le_one)]
    simp only [ENNReal.ofReal_one]
    congr 1
    exact withDensity_one
  rw [← hBase]
  apply (deletionProjected_totalVariation_le (measurable_deletionRetainedRemainder initial)
    hR (integrable_const _)).trans
  have hLp : MemLp (fun u ↦ R u - 1) 2 π :=
    (memLp_two_iff_integrable_sq (hR.sub (integrable_const _)).aestronglyMeasurable).mpr hSq
  exact ENNReal.ofReal_le_ofReal ((integral_abs_le_sqrt_secondMoment hLp).trans (Real.sqrt_le_sqrt hC))

end
end BoseEinstein
