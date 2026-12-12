import BoseEinstein.SparseFieldColdTiltedSpectral
import BoseEinstein.PartitionLowerEntropy

/-! A thermal spectral basis for both dyadic windows of the physical attractive loop. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

open private staticProbeLoopMass_pos_lt_top from BoseEinstein.StaticProbeGibbsState
open private natMultiple_pos from BoseEinstein.SparseFieldColdTiltedSpectral
open private dyadicTime_pos from BoseEinstein.StaticProbeHardSphereEigen

noncomputable section

theorem staticProbeAttractiveLoopMass_pos_lt_top (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) :
    let Z := canonicalStaticFieldLoopMeasure b v T f 1 univ
    0 < Z ∧ Z < ∞ := by
  intro Z
  let w (x : Torus b.side) := C - f x
  let hw : Measurable w := measurable_const.sub hf
  have hwC (x : Torus b.side) : |w x| ≤ C :=
    (abs_of_nonneg (sub_nonneg.mpr (hfC x))).trans_le (sub_le_self _ (hf₀ x))
  have h := staticProbeLoopMass_pos_lt_top b v T hZ hw hwC
  change 0 < Z ∧ Z < ∞
  dsimp only [Z]
  rw [canonicalStaticFieldLoopMeasure_attractive_eq_complement b v T hf hf₀ hfC, Measure.smul_apply, smul_eq_mul]
  exact ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' h.1.ne',
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2⟩

private theorem summable_heatWeights_of_staticProbeHardSphereHeat_half_eigen
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {I : Type} (U : HilbertBasis I ℂ (HardSphereL2 b a.val)) (E : I → ℝ)
    (hEigen : ∀ i, staticProbeHardSphereHeat b a hw hw₀ (half_pos (inv_pos.mpr T.property)) (U i) =
      (Real.exp (-(T.val⁻¹ / 2) * E i) : ℂ) • U i) :
    Summable (fun i ↦ Real.exp (-T.val⁻¹ * E i)) := by
  have hTrace := lintegral_staticProbeCut_eq_weightedSpectralTrace b a T hw hw₀
    (g := fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (memLp_const _)
    (fun _ _ ↦ rfl) U E hEigen
  have hOne (i : I) : (∫ X : Configuration b, ‖(U i).val.val X‖ ^ 2) = 1 := by
    rw [← OAI.IndicatorStrong.norm_sq_integral]
    change ‖U i‖ ^ 2 = 1
    rw [U.orthonormal.norm_eq_one, one_pow]
  simp only [one_pow, ENNReal.ofReal_one, lintegral_one, one_mul, hOne, mul_one] at hTrace
  have hFinite := (staticProbeLoopMass_pos_lt_top b (.hardSphere a) T hZ hw hwC).2.ne
  have hSummable := (ENNReal.hasSum_toReal (f := fun i ↦ ENNReal.ofReal (boltzmannWeight E T i))
    (hTrace ▸ hFinite)).summable
  refine hSummable.congr fun i ↦ ?_
  rw [ENNReal.toReal_ofReal (boltzmannWeight_pos E T i).le, boltzmannWeight]
  congr 1
  rw [div_eq_mul_inv]
  ring

/-- The actual attractive heat weights remain summable at every positive dyadic multiple
of the reference time, in the same basis. -/
theorem summable_staticProbeAttractiveHeatWeight_dyadicMultiple
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    {t : ℝ} (ht : 0 < t) {I : Type} (U : HilbertBasis I ℂ (HardSphereL2 b a.val)) (E : I → ℝ)
    (hEigen : ∀ i, staticProbeHardSphereHeat b a (measurable_const.sub hf)
      (fun x ↦ sub_nonneg.mpr (hfC x)) ht (U i) = (Real.exp (-t * E i) : ℂ) • U i)
    (p n : ℕ) :
    let s := ((n : ℝ) + 1) * (t * (1 / 2 : ℝ) ^ p)
    Summable (fun i ↦ Real.exp (-s * (E i - C * b.particles))) := by
  intro s
  let w (x : Torus b.side) := C - f x
  let hw : Measurable w := measurable_const.sub hf
  let hw₀ (x : Torus b.side) : 0 ≤ w x := sub_nonneg.mpr (hfC x)
  have hwC (x : Torus b.side) : |w x| ≤ C :=
    (abs_of_nonneg (hw₀ x)).trans_le (sub_le_self _ (hf₀ x))
  have hs : 0 < s := natMultiple_pos (dyadicTime_pos ht p) n
  let R : Temperature := ⟨s⁻¹, inv_pos.mpr hs⟩
  have hZ' := interactionPartitionFunction_pos_of_pos b (.hardSphere a) T R hZ
  have hRt : R.val⁻¹ = s := inv_inv s
  have hTime : ((n : ℝ) + 1) * (t * (1 / 2 : ℝ) ^ (p + 1)) = R.val⁻¹ / 2 := by
    rw [hRt, pow_succ]
    change ((n : ℝ) + 1) * (t * ((1 / 2 : ℝ) ^ p * (1 / 2))) = _
    dsimp only [s]
    ring
  let A (τ : {u : ℝ // 0 < u}) := staticProbeHardSphereHeat b a hw hw₀ τ.property
  have hAtime : (⟨_, natMultiple_pos (dyadicTime_pos ht (p + 1)) n⟩ : {u : ℝ // 0 < u}) =
      ⟨R.val⁻¹ / 2, half_pos (inv_pos.mpr R.property)⟩ := Subtype.ext hTime
  have hR (i : I) : A ⟨R.val⁻¹ / 2, half_pos (inv_pos.mpr R.property)⟩ (U i) =
      (Real.exp (-(R.val⁻¹ / 2) * E i) : ℂ) • U i := by
    have h := staticProbeHardSphereHeat_dyadicMultiple_apply_of_apply b a hw hw₀ hwC ht (U i) (hEigen i) (p + 1) n
    change A ⟨_, natMultiple_pos (dyadicTime_pos ht (p + 1)) n⟩ (U i) = _ at h
    rw [hAtime] at h
    simpa only [hTime, mul_assoc] using h
  have hS := summable_heatWeights_of_staticProbeHardSphereHeat_half_eigen b a R hZ' hw hw₀ hwC U E hR
  rw [hRt] at hS
  refine (hS.mul_left (Real.exp (s * C * b.particles))).congr fun i ↦ ?_
  rw [← Real.exp_add]
  congr 1
  ring

end
end BoseEinstein
