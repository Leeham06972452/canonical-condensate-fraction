import BoseEinstein.SoftPathSemigroup

/-!
# Comparison with free propagation

The time integral of the potential is bounded uniformly over paths.
This gives an operator norm estimate for the perturbation and a
quadratic Taylor remainder for the path weight.
-/

namespace BoseEinstein

open MeasureTheory Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

/-- The average pair energy along the normalized path. -/
def softPathMeanEnergy (b : Box) (v : BoundedRepulsion)
    (ω : ConfigurationPath b.particles b.side) : ℝ :=
  ∫ x : Time, (Interaction.bounded v).pairEnergy b (ω x)

theorem softPathMeanEnergy_nonneg (b : Box) (v : BoundedRepulsion)
    (ω : ConfigurationPath b.particles b.side) :
    0 ≤ softPathMeanEnergy b v ω :=
  integral_nonneg (fun _ ↦ (Interaction.bounded v).pairEnergy_nonneg b _)

theorem softPathMeanEnergy_le (b : Box) (v : BoundedRepulsion) {C : ℝ}
    (hC : ∀ X, (Interaction.bounded v).pairEnergy b X ≤ C)
    (ω : ConfigurationPath b.particles b.side) :
    softPathMeanEnergy b v ω ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := (volume : Measure Time))
    (f := fun x ↦ (Interaction.bounded v).pairEnergy b (ω x))
    (Eventually.of_forall (fun x ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg ((Interaction.bounded v).pairEnergy_nonneg b _)]
        using hC (ω x)))
  change ‖softPathMeanEnergy b v ω‖ ≤ C * (volume : Measure Time).real Set.univ at h
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one,
    Real.norm_eq_abs, abs_of_nonneg (softPathMeanEnergy_nonneg b v ω)] using h

theorem one_sub_softPathWeight_le (b : Box) (v : BoundedRepulsion)
    {t C : ℝ} (ht : 0 ≤ t) (hC : ∀ X, (Interaction.bounded v).pairEnergy b X ≤ C)
    (ω : ConfigurationPath b.particles b.side) :
    1 - softPathWeight b v t ω ≤ t * C := by
  change 1 - Real.exp (-t * softPathMeanEnergy b v ω) ≤ t * C
  have hexp := Real.add_one_le_exp (-t * softPathMeanEnergy b v ω)
  have h := mul_le_mul_of_nonneg_left (softPathMeanEnergy_le b v hC ω) ht
  linarith

private theorem exp_neg_remainder_le {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) - 1 + x ≤ x ^ 2 := by
  have hpos : 0 < 1 + x := by positivity
  have hExp : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp x])
  have hpoly : (1 + x)⁻¹ ≤ 1 - x + x ^ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [pow_nonneg hx 3]
  linarith

/-- Uniform error in the normalized first-order expansion of the weight. -/
theorem softPathWeight_firstOrder (b : Box) (v : BoundedRepulsion)
    {t C : ℝ} (ht : 0 < t) (hV : ∀ X, (Interaction.bounded v).pairEnergy b X ≤ C)
    (ω : ConfigurationPath b.particles b.side) :
    |(softPathWeight b v t ω - 1) / t + softPathMeanEnergy b v ω| ≤ t * C ^ 2 := by
  let A := softPathMeanEnergy b v ω
  have hA := softPathMeanEnergy_nonneg b v ω
  have hAC := softPathMeanEnergy_le b v hV ω
  have htA : 0 ≤ t * A := mul_nonneg ht.le hA
  have heq : (softPathWeight b v t ω - 1) / t + A =
      (Real.exp (-(t * A)) - 1 + t * A) / t := by
    change (Real.exp (-t * A) - 1) / t + A = _
    rw [neg_mul, add_div, mul_comm t A, mul_div_cancel_right₀ _ ht.ne']
  rw [heq, abs_of_nonneg (div_nonneg (by linarith [Real.add_one_le_exp (-(t * A))]) ht.le)]
  apply (div_le_iff₀ ht).2
  calc
    _ ≤ (t * A) ^ 2 := exp_neg_remainder_le htA
    _ ≤ (t * C) ^ 2 := by
      exact pow_le_pow_left₀ htA (mul_le_mul_of_nonneg_left hAC ht.le) _
    _ = _ := by ring

theorem softPathTransition_norm_le (b : Box) (v : BoundedRepulsion) {t : ℝ} (ht : 0 ≤ t) :
    ‖softPathTransition b v t ht‖ ≤ 1 := by
  have hm : ‖softPathMultiplier b v t ht‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    simpa only [one_mul] using softPathMultiplier_contraction b v t ht
  unfold softPathTransition
  calc
    _ ≤ ‖(endpointPull b.particles b.side t 0).toContinuousLinearMap.adjoint‖ *
        (‖softPathMultiplier b v t ht‖ * ‖(endpointPull b.particles b.side t 1).toContinuousLinearMap‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (1 * 1) := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _) (mul_le_mul hm
        (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_nonneg _) zero_le_one)
        (by positivity) zero_le_one
    _ = 1 := by norm_num

theorem norm_softPathTransition_sub_freeTransition_le (b : Box) (v : BoundedRepulsion)
    {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hV : ∀ X, (Interaction.bounded v).pairEnergy b X ≤ C) :
    ‖softPathTransition b v t ht - freeTransition b.particles b.side t‖ ≤ t * C := by
  let D : FreePathL2 b.particles b.side t →L[ℂ] FreePathL2 b.particles b.side t :=
    softPathMultiplier b v t ht - ContinuousLinearMap.id ℂ _
  have hD : ‖D‖ ≤ t * C := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ht hC)
    intro u
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    change ∀ᵐ ω ∂freePathLaw b.particles b.side t, ‖D u ω‖ ≤ t * C * ‖u ω‖
    have hDapp : D u = softPathMultiplier b v t ht u - u := rfl
    filter_upwards [Lp.coeFn_sub (softPathMultiplier b v t ht u) u,
      softPathMultiplier_ae_eq b v ht u] with ω hsub hw
    rw [hDapp, hsub, Pi.sub_apply, hw,
      show (softPathWeight b v t ω : ℂ) * u ω - u ω =
        ((softPathWeight b v t ω : ℂ) - 1) * u ω by ring,
      norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (softPathWeight_le_one b v ht ω)), neg_sub]
    exact mul_le_mul_of_nonneg_right (one_sub_softPathWeight_le b v ht hV ω) (norm_nonneg _)
  let J₀ := (endpointPull b.particles b.side t 0).toContinuousLinearMap
  let J₁ := (endpointPull b.particles b.side t 1).toContinuousLinearMap
  have he : softPathTransition b v t ht - freeTransition b.particles b.side t = J₀.adjoint.comp (D.comp J₁) := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [D, J₀, J₁, softPathTransition, freeTransition, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_sub]
  rw [he]
  calc
    _ ≤ ‖J₀.adjoint‖ * (‖D‖ * ‖J₁‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (t * C * 1) := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _)
        (mul_le_mul hD (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_nonneg _) (mul_nonneg ht hC))
        (by positivity) zero_le_one
    _ = _ := by ring

theorem softPathTransition_zero (b : Box) (v : BoundedRepulsion) :
    softPathTransition b v 0 (le_refl 0) = ContinuousLinearMap.id ℂ (ConfigurationL2 b) := by
  obtain ⟨C, hC, hV⟩ := (Interaction.bounded v).pairEnergy_bounded b
  have h := norm_softPathTransition_sub_freeTransition_le b v (le_refl 0) hC hV
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  rw [h]
  have hd : Dense (Submodule.span ℂ (Set.range (configurationFourierBasis b)) : Set (ConfigurationL2 b)) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, (configurationFourierBasis b).dense_span]
    rfl
  apply ContinuousLinearMap.ext_on hd
  rintro _ ⟨k, rfl⟩
  simp only [freeTransition_configurationFourierBasis b 0 (le_refl 0), neg_zero, zero_mul,
    Real.exp_zero, Complex.ofReal_one, one_smul, ContinuousLinearMap.id_apply]

end
end BoseEinstein
