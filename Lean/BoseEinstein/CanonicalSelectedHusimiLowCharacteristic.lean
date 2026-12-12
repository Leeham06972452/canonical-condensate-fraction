import BoseEinstein.CanonicalSelectedHusimiLowProbe
import BoseEinstein.LocalStateWeylSpatialAverage

/-!
# Characteristic of the physical joint low and upper Husimi outcomes
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate ENNReal

noncomputable section

open private integral_norm_le_sqrt_integral_norm_sq norm_exp_imaginary_sub_le
  from BoseEinstein.LocalStateWeylSpatialAverage

variable {b : Box} {v : Interaction}

private def husimiWeylPhase {A : Finset Mode} (c : A → ℂ) (H : (A → ℂ) → ℂ) (z : A → ℂ) : ℂ :=
  Complex.exp (Complex.I * (2 * ((∑ j, conj (z j) * c j) + H z).im : ℝ))

private theorem measurable_husimiWeylPhase {A : Finset Mode} (c : A → ℂ) {H : (A → ℂ) → ℂ}
    (hH : Measurable H) : Measurable (husimiWeylPhase c H) := by
  have h : Measurable (fun z : A → ℂ ↦ ∑ j, conj (z j) * c j) :=
    (continuous_finsetSum _ (fun j _ ↦ ((Complex.continuous_conj.comp
      (continuous_apply j)).mul continuous_const))).measurable
  exact Complex.continuous_exp.measurable.comp (measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp (measurable_const.mul
      (Complex.continuous_im.measurable.comp (h.add hH)))))

/-- The replacement of low coefficients is uniform in the measurable
upper phase, including any dependence between the two sets of outcomes. -/
private theorem SectorSpectralTrial.norm_integral_husimiWeylPhase_sub_le
    (s : SectorSpectralTrial b v) (hs : s.selectedHusimiWaveStationary)
    (A : Finset Mode) (D : Finset A) (c d : A → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hcd : ∀ j ∈ D, ‖c j - d j‖ ≤ M) (hz : ∀ j ∉ D, c j = d j)
    {H : (A → ℂ) → ℂ} (hH : Measurable H) :
    ‖(∫ z, husimiWeylPhase c H z ∂s.selectedHusimiMeasure A) -
      ∫ z, husimiWeylPhase d H z ∂s.selectedHusimiMeasure A‖ ≤
      2 * (M * Real.sqrt ((b.particles : ℝ) + D.card)) := by
  let μ := s.selectedHusimiMeasure A
  let R (z : A → ℂ) := ∑ j, conj (z j) * (c j - d j)
  have hR : MemLp R 2 μ := by
    apply memLp_finsetSum
    intro j _
    apply (memLp_two_iff_integrable_sq_norm
      (((Complex.continuous_conj.comp (continuous_apply j)).mul
        continuous_const).measurable.aestronglyMeasurable : AEStronglyMeasurable
          (fun z : A → ℂ ↦ conj (z j) * (c j - d j)) μ)).mpr
    change Integrable (fun z : A → ℂ ↦ ‖conj (z j) * (c j - d j)‖ ^ 2) μ
    simp_rw [norm_mul, Complex.norm_conj, mul_pow]
    exact (s.integrable_selectedHusimi_coordinate_norm_sq A j).mul_const _
  have hIntegrable (a : A → ℂ) : Integrable (husimiWeylPhase a H) μ := by
    apply Integrable.of_bound (measurable_husimiWeylPhase a hH).aestronglyMeasurable 1
    exact Eventually.of_forall (fun z ↦ by
      simp only [husimiWeylPhase]
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  have hPoint (z : A → ℂ) : ‖husimiWeylPhase c H z - husimiWeylPhase d H z‖ ≤ 2 * ‖R z‖ := by
    unfold husimiWeylPhase
    apply (norm_exp_imaginary_sub_le _ _).trans
    have h : (∑ j, conj (z j) * c j) + H z - ((∑ j, conj (z j) * d j) + H z) = R z := by
      simp only [R, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [← mul_sub, ← Complex.sub_im, h, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by norm_num)
  rw [← integral_sub (hIntegrable c) (hIntegrable d)]
  calc
    _ ≤ ∫ z, ‖husimiWeylPhase c H z - husimiWeylPhase d H z‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, 2 * ‖R z‖ ∂μ := integral_mono_ae ((hIntegrable c).sub (hIntegrable d)).norm
      ((hR.integrable (by norm_num)).norm.const_mul 2) (Eventually.of_forall hPoint)
    _ ≤ _ := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (integral_norm_le_sqrt_integral_norm_sq hR).trans ?_
      calc
        _ ≤ Real.sqrt (M ^ 2 * ((b.particles : ℝ) + D.card)) :=
          Real.sqrt_le_sqrt (s.integral_selectedHusimi_linear_norm_sq_le hs A D
            (fun j ↦ c j - d j) hcd (fun j hj ↦ sub_eq_zero.mpr (hz j hj)))
        _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM]

/-- The complex low field at a fixed spatial origin, with the physical
normalization by square root of volume. -/
def husimiLowField (L : SideLength) (S : Finset Mode) (z : EuclideanSpace ℂ S) : ℂ :=
  ((Real.sqrt (L.val ^ 3))⁻¹ : ℝ) * ∑ k : S, z k

/-- Test the two blocks of the simultaneous canonical measurement. -/
def husimiSplitCharacteristic (S T : Finset Mode) (a : S → ℂ) (d : T → ℂ)
    (z : EuclideanSpace ℂ S × EuclideanSpace ℂ T) : ℂ :=
  Complex.exp (Complex.I * (2 * ((∑ k : S, conj (z.1 k) * a k) +
    (∑ k : T, conj (z.2 k) * d k)).im : ℝ))

/-- Replace the low probe by its value at zero momentum with the physical
volume scaling. The bound is uniform over the upper cutoff and amplitude. -/
theorem SectorSpectralTrial.norm_integral_husimiSplitCharacteristic_low_sub_le
    (s : SectorSpectralTrial b v) (hs : s.selectedHusimiWaveStationary)
    (S T : Finset Mode) (a : S → ℂ) (a₀ : ℂ) (d : T → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ j, ‖a j - a₀‖ ≤ δ) :
    ‖(∫ z, husimiSplitCharacteristic S T
        (fun j ↦ ((Real.sqrt (b.side.val ^ 3))⁻¹ : ℝ) * a j) d z ∂s.selectedHusimiSplitMeasure S T) -
      ∫ z, Complex.exp (Complex.I * (2 * (conj (husimiLowField b.side S z.1) * a₀ +
        (∑ k : T, conj (z.2 k) * d k)).im : ℝ)) ∂s.selectedHusimiSplitMeasure S T‖ ≤
      2 * (δ * Real.sqrt (((b.particles : ℝ) + S.card) / b.side.val ^ 3)) := by
  classical
  let A : Finset Mode := S ∪ T
  let inc : S ↪ A := ⟨fun k ↦ ⟨k.val, Finset.mem_union_left T k.property⟩,
    fun j k h ↦ Subtype.ext (congrArg (fun a : A ↦ a.val) h)⟩
  let D : Finset A := Finset.univ.map inc
  let v : ℝ := (Real.sqrt (b.side.val ^ 3))⁻¹
  let extend (c : S → ℂ) (j : A) : ℂ := if hj : j.val ∈ S then (v : ℂ) * c ⟨j.val, hj⟩ else 0
  let H (z : A → ℂ) : ℂ := ∑ k : T, conj (z ⟨k.val, Finset.mem_union_right S k.property⟩) * d k
  have hv : 0 ≤ v := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hD (j : A) : j ∈ D ↔ j.val ∈ S := by
    simp only [D, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact k.property
    · intro hj
      exact ⟨⟨j.val, hj⟩, Subtype.ext rfl⟩
  have hH : Measurable H :=
    (continuous_finsetSum _ (fun k _ ↦
      (Complex.continuous_conj.comp (continuous_apply
        (⟨k.val, Finset.mem_union_right S k.property⟩ : A))).mul continuous_const)).measurable
  have hsum (c : S → ℂ) (z : A → ℂ) : (∑ j : A, conj (z j) * extend c j) =
      ∑ k : S, conj (z (inc k)) * ((v : ℂ) * c k) := by
    rw [← Finset.sum_subset (Finset.subset_univ D) (fun j _ hj ↦ by
      simp [extend, (hD j).not.mp hj])]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    have hk : (inc k).val ∈ S := k.property
    simp only [extend, dite_eq_left hk]
    rfl
  have hmeas (c : S → ℂ) : Measurable (husimiSplitCharacteristic S T c d) := by
    have hzj (k : S) : Continuous (fun z : EuclideanSpace ℂ S × EuclideanSpace ℂ T ↦ z.1 k) :=
      (PiLp.continuous_apply 2 (fun _ : S ↦ ℂ) k).comp continuous_fst
    have hzk (k : T) : Continuous (fun z : EuclideanSpace ℂ S × EuclideanSpace ℂ T ↦ z.2 k) :=
      (PiLp.continuous_apply 2 (fun _ : T ↦ ℂ) k).comp continuous_snd
    exact (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul (Complex.continuous_im.comp
        ((continuous_finsetSum _ (fun k _ ↦ (Complex.continuous_conj.comp (hzj k)).mul continuous_const)).add
          (continuous_finsetSum _ (fun k _ ↦
            (Complex.continuous_conj.comp (hzk k)).mul continuous_const)))))))).measurable
  have hp (c : S → ℂ) :
      (∫ z, husimiSplitCharacteristic S T (fun j ↦ (v : ℂ) * c j) d z ∂s.selectedHusimiSplitMeasure S T) =
        ∫ z, husimiWeylPhase (extend c) H z ∂s.selectedHusimiMeasure A := by
    rw [SectorSpectralTrial.selectedHusimiSplitMeasure, integral_map
      (measurable_splitSelectedHusimiOutcome S T).aemeasurable (hmeas _).aestronglyMeasurable]
    apply integral_congr_ae
    exact Eventually.of_forall (fun z ↦ by
      simp only [husimiWeylPhase, hsum]
      rfl)
  have hconstant (z : EuclideanSpace ℂ S × EuclideanSpace ℂ T) :
      husimiSplitCharacteristic S T (fun _ ↦ (v : ℂ) * a₀) d z =
        Complex.exp (Complex.I * (2 * (conj (husimiLowField b.side S z.1) * a₀ +
        (∑ k : T, conj (z.2 k) * d k)).im : ℝ)) := by
    unfold husimiSplitCharacteristic husimiLowField
    have hl : (∑ j : S, conj (z.1 j) * ((v : ℂ) * a₀)) =
        conj ((v : ℂ) * ∑ j : S, z.1 j) * a₀ := by
      simp only [map_mul, Complex.conj_ofReal, map_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    rw [hl]
  rw [← integral_congr_ae (Eventually.of_forall hconstant), hp a, hp (fun _ ↦ a₀)]
  have h := s.norm_integral_husimiWeylPhase_sub_le hs A D (extend a) (extend (fun _ ↦ a₀))
    (mul_nonneg hv hδ) (fun j hj ↦ by
      simp only [extend, dite_eq_left ((hD j).mp hj), ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hv]
      exact mul_le_mul_of_nonneg_left (ha _) hv)
    (fun j hj ↦ by simp [extend, (hD j).not.mp hj]) hH
  apply h.trans_eq
  rw [show D.card = S.card from by simp [D]]
  rw [Real.sqrt_div (by positivity : 0 ≤ (b.particles : ℝ) + S.card)]
  change 2 * (v * δ * Real.sqrt ((b.particles : ℝ) + S.card)) = _
  dsimp only [v]
  ring

end
end BoseEinstein

