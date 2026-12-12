import BoseEinstein.CanonicalSelectedHusimiLowFieldLaw

/-!
# The physical low-field second-moment budget
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate ENNReal

noncomputable section

open private extendLowWeights SectorSpectralTrial.husimiLowFieldMeasure_eq_map
  from BoseEinstein.CanonicalSelectedHusimiLowFieldLaw

variable {b : Box} {v : Interaction}

/-- The actual complex low field is square integrable in every fixed sector. -/
theorem SectorSpectralTrial.integrable_husimiLowField_norm_sq
    (s : SectorSpectralTrial b v) (S T : Finset Mode) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (s.husimiLowFieldMeasure S T) := by
  let A : Finset Mode := S ∪ T
  let c := extendLowWeights S T ((Real.sqrt (b.side.val ^ 3))⁻¹ : ℝ)
  let F (z : A → ℂ) := ∑ j : A, c j * z j
  have hF : Continuous F := continuous_finsetSum _ (fun j _ ↦ continuous_const.mul (continuous_apply j))
  rw [SectorSpectralTrial.husimiLowFieldMeasure_eq_map s]
  apply (integrable_map_measure (continuous_norm.pow 2).measurable.aestronglyMeasurable hF.measurable.aemeasurable).mpr
  apply (memLp_two_iff_integrable_sq_norm hF.measurable.aestronglyMeasurable).mp
  apply memLp_finsetSum
  intro j _
  exact ((memLp_two_iff_integrable_sq_norm (measurable_pi_apply j).aestronglyMeasurable).mpr
    (s.integrable_selectedHusimi_coordinate_norm_sq A j)).const_mul _

/-- Low momenta consume at most the particle density plus their volume
density of measurement noise, independently of which other modes were
measured simultaneously. -/
theorem SectorSpectralTrial.integral_husimiLowField_norm_sq_le
    (s : SectorSpectralTrial b v) (hs : s.selectedHusimiWaveStationary) (S T : Finset Mode) :
    (∫ z : ℂ, ‖z‖ ^ 2 ∂s.husimiLowFieldMeasure S T) ≤ ((b.particles : ℝ) + S.card) / b.volume := by
  classical
  let A : Finset Mode := S ∪ T
  let inc : S ↪ A := ⟨fun j ↦ ⟨j.val, Finset.mem_union_left T j.property⟩,
    fun j k h ↦ Subtype.ext (congrArg (fun y : A ↦ y.val) h)⟩
  let D : Finset A := Finset.univ.map inc
  let a := (Real.sqrt b.volume)⁻¹
  let c := extendLowWeights S T (a : ℂ)
  let F (z : A → ℂ) := ∑ j : A, c j * z j
  have ha : 0 ≤ a := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hD (j : A) : j ∈ D ↔ j.val ∈ S := by
    simp only [D, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact k.property
    · intro hj
      exact ⟨⟨j.val, hj⟩, Subtype.ext rfl⟩
  have hF : Continuous F := continuous_finsetSum _ (fun j _ ↦ continuous_const.mul (continuous_apply j))
  rw [SectorSpectralTrial.husimiLowFieldMeasure_eq_map s]
  change (∫ z : ℂ, ‖z‖ ^ 2 ∂(s.selectedHusimiMeasure A).map F) ≤ _
  have hPointMeas : Continuous (fun z : ℂ ↦ ‖z‖ ^ 2) := continuous_norm.pow 2
  rw [integral_map hF.measurable.aemeasurable hPointMeas.measurable.aestronglyMeasurable]
  have hPoint (z : A → ℂ) : ‖F z‖ ^ 2 = ‖∑ j : A, conj (z j) * c j‖ ^ 2 := by
    rw [← Complex.norm_conj (F z)]
    simp only [F, map_sum, map_mul]
    congr 2
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [mul_comm, show conj (c j) = c j by
      by_cases hj : j.val ∈ S <;> simp [c, extendLowWeights, hj]]
  refine (integral_congr_ae (Eventually.of_forall hPoint)).trans_le ?_
  refine (s.integral_selectedHusimi_linear_norm_sq_le hs A D c (M := a) (fun j hj ↦ ?_)
    (fun j hj ↦ by simp [c, extendLowWeights, (hD j).not.mp hj])).trans_eq ?_
  · simp [c, extendLowWeights, (hD j).mp hj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  · rw [show D.card = S.card from by simp [D]]
    dsimp only [a]
    rw [inv_pow, Real.sq_sqrt (show 0 ≤ b.volume from pow_nonneg b.side.property.le 3), div_eq_mul_inv, mul_comm]

end
end BoseEinstein



