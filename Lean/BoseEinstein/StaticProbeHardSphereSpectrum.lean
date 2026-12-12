import BoseEinstein.StaticProbeHardSphereHeat

/-! Compactness and short-time control of the physical tilted heat. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

open private staticInteractionWeight_le_one staticInteractionWeight_memLp from BoseEinstein.StaticProbePathOperator
open private norm_staticFieldHalfOccupation_le from BoseEinstein.SparseFieldPressureCanonical
open private hardSphereHeatWeight norm_hardSphereHeatWeight_le_one heatDiagonalInBasis from BoseEinstein.HardSphereHeat

noncomputable section

private theorem norm_staticProbePathOperator_le_one (b : Box) (v : Interaction)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {t : ℝ} (ht : 0 < t) :
    ‖staticProbePathOperator b v hw hw₀ ht‖ ≤ 1 := by
  let U := (endpointPull b.particles b.side t 0).toContinuousLinearMap
  let V := (endpointPull b.particles b.side t 1).toContinuousLinearMap
  let W := fun ω ↦ (staticInteractionWeight b v w t ω).toReal
  let M := boundedRealMultiplication W (staticInteractionWeight_memLp b v hw hw₀ ht)
  have hM : ‖M‖ ≤ 1 := norm_boundedRealMultiplication_le W _ zero_le_one (Eventually.of_forall (fun ω ↦ by
    rw [abs_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (staticInteractionWeight_le_one b v hw₀ ht ω)))
  change ‖(U.adjoint.comp M).comp V‖ ≤ 1
  have hU : ‖U.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact LinearIsometry.norm_toContinuousLinearMap_le _
  have hV : ‖V‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  calc
    _ ≤ ‖U.adjoint‖ * ‖M‖ * ‖V‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul hU hM (norm_nonneg _) zero_le_one) hV (norm_nonneg _) (by positivity)
    _ = _ := by norm_num

private theorem norm_staticProbePathOperator_sub_labelledHeat_le (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hC : 0 ≤ C)
    (hwC : ∀ x, |w x| ≤ C) {t : ℝ} (ht : 0 < t) :
    ‖staticProbePathOperator b (.hardSphere a) hw hw₀ ht - labelledHeat b (.hardSphere a) t ht‖ ≤
      t * (b.particles * C) := by
  let U := (endpointPull b.particles b.side t 0).toContinuousLinearMap
  let V := (endpointPull b.particles b.side t 1).toContinuousLinearMap
  let W := fun ω ↦ (staticInteractionWeight b (.hardSphere a) w t ω).toReal
  let M := boundedRealMultiplication W (staticInteractionWeight_memLp b (.hardSphere a) hw hw₀ ht)
  let K := avoidanceMultiplier b.particles b.side a.val t
  have hMk : ‖M - K‖ ≤ t * (b.particles * C) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro g
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (M g) (K g),
      boundedRealMultiplication_ae W (staticInteractionWeight_memLp b (.hardSphere a) hw hw₀ ht) g,
      avoidanceMultiplier_ae b.particles b.side a.val t g] with ω hSub hM hK
    change ‖((M - K) g) ω‖ ≤ _
    rw [sub_apply, hSub, Pi.sub_apply]
    change M g ω = _ at hM
    change K g ω = _ at hK
    rw [hM, hK]
    let A := staticFieldHalfOccupation b w ω
    by_cases h : ω ∈ staysAllowed b.particles b.side a.val
    · have hW : W ω = Real.exp (-t * A) := by
        simp only [W, staticInteractionWeight, interactionPathWeight, indicator_of_mem h, one_mul,
          wholePeriodFieldWeight, staticFieldHalfWeight, ENNReal.toReal_ofReal (Real.exp_pos _).le, A]
      rw [hW, indicator_of_mem h,
        show (Real.exp (-t * A) : ℂ) * g ω - g ω = (↑(Real.exp (-t * A) - 1) : ℂ) * g ω by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hA₀ : 0 ≤ A := integral_nonneg (fun _ ↦ Finset.sum_nonneg (fun _ _ ↦ hw₀ _))
      have hA : A ≤ b.particles * C := by
        have h' : ‖A‖ ≤ b.particles * C := norm_staticFieldHalfOccupation_le b hwC ω
        simpa only [Real.norm_of_nonneg hA₀] using h'
      have hExp : Real.exp (-t * A) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hA₀)
      rw [abs_of_nonpos (sub_nonpos.mpr hExp)]
      have hB : -(Real.exp (-t * A) - 1) ≤ t * (b.particles * C) := by
        linarith only [Real.add_one_le_exp (-t * A), mul_le_mul_of_nonneg_left hA ht.le]
      exact mul_le_mul_of_nonneg_right hB (norm_nonneg _)
    · have hW : W ω = 0 := by
        simp only [W, staticInteractionWeight, interactionPathWeight, indicator_of_notMem h, zero_mul, ENNReal.toReal_zero]
      rw [hW, indicator_of_notMem h, Complex.ofReal_zero, zero_mul, sub_zero, norm_zero]
      positivity
  have hEq : staticProbePathOperator b (.hardSphere a) hw hw₀ ht - labelledHeat b (.hardSphere a) t ht =
      (U.adjoint.comp (M - K)).comp V := by
    apply ContinuousLinearMap.ext
    intro g
    change U.adjoint (M (V g)) - U.adjoint (K (V g)) = U.adjoint (M (V g) - K (V g))
    rw [map_sub]
  rw [hEq]
  have hU : ‖U.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact LinearIsometry.norm_toContinuousLinearMap_le _
  have hV : ‖V‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  calc
    _ ≤ ‖U.adjoint‖ * ‖M - K‖ * ‖V‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (t * (b.particles * C)) * 1 :=
      mul_le_mul (mul_le_mul hU hMk (norm_nonneg _) zero_le_one) hV (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem norm_staticProbeHardSphereHeat_le_one (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {t : ℝ} (ht : 0 < t) :
    ‖staticProbeHardSphereHeat b a hw hw₀ ht‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro g
  change ‖staticProbePathOperator b (.hardSphere a) hw hw₀ ht g.val.val‖ ≤ 1 * ‖g.val.val‖
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (norm_staticProbePathOperator_le_one b (.hardSphere a) hw hw₀ ht) (norm_nonneg _))

theorem norm_staticProbeHardSphereHeat_sub_hardSphereHeat_le (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) :
    ‖staticProbeHardSphereHeat b a hw hw₀ ht - hardSphereHeat b a t ht.le‖ ≤ t * (b.particles * C) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hwC 0)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro g
  have hEq := DFunLike.congr_fun (killedTransition_comp_hardSphereZeroExtension b a ht) g
  change labelledHeat b (.hardSphere a) t ht g.val.val = (hardSphereHeat b a t ht.le g).val.val at hEq
  change ‖staticProbePathOperator b (.hardSphere a) hw hw₀ ht g.val.val - (hardSphereHeat b a t ht.le g).val.val‖ ≤
    (t * (b.particles * C)) * ‖g.val.val‖
  rw [← hEq, ← sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (norm_staticProbePathOperator_sub_labelledHeat_le b a hw hw₀ hC hwC ht) (norm_nonneg _))

theorem isCompactOperator_hardSphereHeat_pos (b : Box) (a : {a : ℝ // 0 < a})
    {t : ℝ} (ht : 0 < t) : IsCompactOperator (hardSphereHeat b a t ht.le) := by
  let T : Temperature := ⟨t⁻¹, inv_pos.mpr ht⟩
  have h := (hardSphereBoltzmannTrace b a T).1.tendsto_cofinite_zero
  have hEq (i : HardSphereEigenIndex b a) : hardSphereHeatWeight b a t i =
      (boltzmannWeight (hardSphereEigenenergy b a) T i : ℂ) := by
    unfold hardSphereHeatWeight boltzmannWeight
    change (Real.exp (-t * hardSphereEigenenergy b a i) : ℂ) =
      (Real.exp (-hardSphereEigenenergy b a i / (t⁻¹)) : ℂ)
    rw [div_inv_eq_mul, neg_mul, neg_mul, mul_comm t]
  have hW : Tendsto (hardSphereHeatWeight b a t) cofinite (𝓝 0) := by
    have h' := Complex.continuous_ofReal.continuousAt.tendsto.comp h
    convert h' using 1
    exact funext hEq
  let F := (hardSphereEigenbasis b a).repr.toContinuousLinearEquiv
  unfold hardSphereHeat heatDiagonalInBasis
  exact ((isCompactOperator_diagonalLp _ zero_le_one (norm_hardSphereHeatWeight_le_one b a ht.le) hW).comp_clm
    F.toContinuousLinearMap).clm_comp F.symm.toContinuousLinearMap

/-- The repulsive tilted heat is compact at every positive time. -/
theorem isCompactOperator_staticProbeHardSphereHeat (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) : IsCompactOperator (staticProbeHardSphereHeat b a hw hw₀ ht) := by
  let K : Set (HardSphereL2 b a.val →L[ℂ] HardSphereL2 b a.val) := { A | IsCompactOperator A }
  have hK : IsClosed K := isClosed_setOfPred_isCompactOperator
  change staticProbeHardSphereHeat b a hw hw₀ ht ∈ K
  rw [← hK.closure_eq]
  refine Metric.mem_closure_iff.mpr (fun ε hε ↦ ?_)
  let M := b.particles * C
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (hwC 0))
  let s := min (t / 2) (ε / (2 * (M + 1)))
  have hs : 0 < s := lt_min (half_pos ht) (div_pos hε (by positivity))
  have hr : 0 < t - s := sub_pos.mpr ((min_le_left _ _).trans_lt (half_lt_self ht))
  let A := staticProbeHardSphereHeat b a hw hw₀ hr
  refine ⟨A.comp (hardSphereHeat b a s hs.le), (isCompactOperator_hardSphereHeat_pos b a hs).clm_comp A, ?_⟩
  have hadd : staticProbeHardSphereHeat b a hw hw₀ ht = A.comp (staticProbeHardSphereHeat b a hw hw₀ hs) := by
    have h := staticProbeHardSphereHeat_add b a hw hw₀ hwC hr hs
    change (fun u : {x : ℝ // 0 < x} ↦ staticProbeHardSphereHeat b a hw hw₀ u.property)
      ⟨t - s + s, add_pos hr hs⟩ = _ at h
    rwa [show (⟨t - s + s, add_pos hr hs⟩ : {x : ℝ // 0 < x}) = ⟨t, ht⟩ from Subtype.ext (sub_add_cancel t s)] at h
  rw [dist_eq_norm, hadd, ← ContinuousLinearMap.comp_sub]
  calc
    _ ≤ ‖A‖ * ‖staticProbeHardSphereHeat b a hw hw₀ hs - hardSphereHeat b a s hs.le‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (s * M) := mul_le_mul (norm_staticProbeHardSphereHeat_le_one b a hw hw₀ hr)
      (norm_staticProbeHardSphereHeat_sub_hardSphereHeat_le b a hw hw₀ hwC hs) (norm_nonneg _) zero_le_one
    _ < ε := by
      rw [one_mul]
      have h := mul_le_mul_of_nonneg_right (show s ≤ ε / (2 * (M + 1)) from min_le_right _ _) hM
      apply h.trans_lt
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (M + 1))]
      nlinarith only [mul_nonneg hε.le hM, hε]

end
end BoseEinstein
