import BoseEinstein.LocalExchangeOutputMarginal

/-!
# Position and energy tests on the same species marginal
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

variable {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem ofReal_sq_norm (z : ℂ) : ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

set_option maxHeartbeats 750000 in
private theorem ae_tsum_localExchangeOutputColumn_enorm_sq [Countable J]
    (B : HilbertBasis J ℂ (Lp ℂ 2 ν)) (f : Lp ℂ 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, (∑' j, ‖localExchangeOutputColumn f (B j) x‖ₑ ^ 2) =
      ∫⁻ y, ‖f (x, y)‖ₑ ^ 2 ∂ν := by
  have hI := (Lp.memLp f).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  filter_upwards [hI.prod_right_ae,
    ae_all_iff.2 (fun j ↦ localExchangeOutputColumn_ae f (B j))] with x hIx hc
  have hx : MemLp (fun y ↦ f (x, y)) 2 ν :=
    (memLp_two_iff_integrable_sq_norm ((Lp.stronglyMeasurable f).measurable.comp
      measurable_prodMk_left).aestronglyMeasurable).2 hIx
  let u := hx.toLp (fun y ↦ f (x, y))
  have hCoeff (j : J) : ⟪B j, u⟫_ℂ = localExchangeOutputColumn f (B j) x := by
    rw [L2.inner_def, hc j]
    apply integral_congr_ae
    filter_upwards [hx.coeFn_toLp] with y hy
    change u y = f (x, y) at hy
    rw [RCLike.inner_apply, hy, mul_comm]
  have hSum : HasSum (fun j ↦ ‖localExchangeOutputColumn f (B j) x‖ ^ 2) (‖u‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
      HilbertBasis.repr_apply_apply, hCoeff] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr u)
  calc
    _ = ENNReal.ofReal (‖u‖ ^ 2) := by
      simp_rw [← ofReal_sq_norm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hSum.summable, hSum.tsum_eq]
    _ = ∫⁻ y, ‖u y‖ₑ ^ 2 ∂ν := (lintegral_sq_enorm_Lp_eq u).symm
    _ = _ := lintegral_congr_ae <| hx.coeFn_toLp.mono fun _ h ↦ congrArg (‖·‖ₑ ^ 2) h

set_option maxHeartbeats 750000 in
/-- Every nonnegative measurable position test of the reduced state is
the corresponding test of the joint position law. This includes indicator
functions of arbitrary measurable sets of living-species configurations. -/
theorem lintegral_localExchangeOutputMarginal_position [Countable J]
    (B : HilbertBasis J ℂ (Lp ℂ 2 ν)) (f : Lp ℂ 2 (μ.prod ν))
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    (∑' j, ∫⁻ x, g x * ‖localExchangeOutputColumn f (B j) x‖ₑ ^ 2 ∂μ) =
      ∫⁻ p : X × Y, g p.1 * ‖f p‖ₑ ^ 2 ∂μ.prod ν := by
  have hf := (Lp.stronglyMeasurable f).measurable.enorm.pow_const (2 : ℕ)
  have hMeas (j : J) : AEMeasurable
      (fun x ↦ g x * ‖localExchangeOutputColumn f (B j) x‖ₑ ^ 2) μ :=
    (hg.mul ((Lp.stronglyMeasurable (localExchangeOutputColumn f (B j))).measurable.enorm.pow_const
      (2 : ℕ))).aemeasurable
  have hProd : AEMeasurable (fun p : X × Y ↦ g p.1 * ‖f p‖ₑ ^ 2) (μ.prod ν) :=
    ((hg.comp measurable_fst).mul hf).aemeasurable
  rw [← lintegral_tsum hMeas, lintegral_prod _ hProd]
  apply lintegral_congr_ae
  filter_upwards [ae_tsum_localExchangeOutputColumn_enorm_sq B f] with x hx
  rw [ENNReal.tsum_mul_left, hx]
  exact (lintegral_const_mul (g x) (show Measurable (fun y : Y ↦ ‖f (x, y)‖ₑ ^ 2) from
    hf.comp measurable_prodMk_left)).symm

/-- The local rank-one test for a form-basis vector. -/
def localExchangeRankOne (u : Lp ℂ 2 μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (innerSL ℂ u).smulRight u

theorem localExchangeOutputMarginal_rankOne [Countable I]
    (A : HilbertBasis I ℂ (Lp ℂ 2 μ)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (f : Lp ℂ 2 (μ.prod ν)) (u : Lp ℂ 2 μ) :
    (localExchangeOutputMarginal B f (localExchangeRankOne u)).re =
      ∑' j, ‖⟪cutProductL2 u (B j), f⟫_ℂ‖ ^ 2 := by
  have h (z : Lp ℂ 2 μ) : ⟪z, localExchangeRankOne u z⟫_ℂ = (‖⟪u, z⟫_ℂ‖ ^ 2 : ℝ) := by
    rw [localExchangeRankOne, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_smul_right, ← inner_conj_symm z u]
    exact (Complex.mul_conj _).trans (congrArg Complex.ofReal (Complex.normSq_eq_norm_sq _))
  have hS : Summable (fun j ↦
      ‖⟪cutProductL2 u (B j), f⟫_ℂ‖ ^ 2) := by
    simp_rw [← inner_localExchangeOutputColumn]
    have hBound := (hasSum_localExchangeOutputColumn_norm_sq A B f).summable.mul_left (‖u‖ ^ 2)
    apply hBound.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    intro j
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  rw [localExchangeOutputMarginal_apply A]
  simp_rw [h, inner_localExchangeOutputColumn]
  exact Complex.reCLM.map_tsum (hS.hasSum.mapL Complex.ofRealCLM).summable

set_option maxHeartbeats 750000 in
/-- For a closed form diagonalized by the local spectral tests, the
marginal energy is the integral of the left-slice form energy. The same
bounded-observable functional occurs in the rank-one tests of this formula. -/
theorem hasSum_localExchangeOutputMarginal_energy [Countable I]
    (A : HilbertBasis I ℂ (Lp ℂ 2 μ)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    {K : Type*} [Countable K] (U : K → Lp ℂ 2 μ) (E : K → ℝ) (hE : ∀ k, 0 ≤ E k)
    {F : X × Y → ℂ} (hF : Measurable F) {M : ℝ} (hM : ∀ p, ‖F p‖ ≤ M)
    {g : Y → ℝ} (hg : Integrable g ν)
    (hSlice : ∀ y, HasSum (fun k ↦ E k * ‖cutSliceCoefficient μ F (U k) y‖ ^ 2) (g y)) :
    HasSum (fun k ↦ E k *
      (localExchangeOutputMarginal B
        ((MemLp.of_bound hF.aestronglyMeasurable M (Eventually.of_forall hM) :
          MemLp F 2 (μ.prod ν)).toLp F) (localExchangeRankOne (U k))).re)
      (∫ y, g y ∂ν) := by
  let hLp : MemLp F 2 (μ.prod ν) :=
    MemLp.of_bound hF.aestronglyMeasurable M (Eventually.of_forall hM)
  let f := hLp.toLp F
  have hSum := cutProductCoefficient_left_weight_hasSum μ ν U B hF hM E hE hg hSlice
  rw [show (fun a : K × J ↦ E a.1 * ‖cutProductCoefficient μ ν F (U a.1) (B a.2)‖ ^ 2) =
      (fun a : K × J ↦ E a.1 * ‖⟪cutProductL2 (U a.1) (B a.2), f⟫_ℂ‖ ^ 2) from
      funext (fun a ↦ by rw [cutProductCoefficient_eq_inner hLp])] at hSum
  have hRows := hSum.prod_fiberwise (fun k ↦ (hSum.summable.prod_factor k).hasSum)
  refine hRows.congr_fun (fun k ↦ ?_)
  rw [localExchangeOutputMarginal_rankOne A]
  change E k * (∑' j, ‖⟪cutProductL2 (U k) (B j), f⟫_ℂ‖ ^ 2) =
    ∑' j, E k * ‖⟪cutProductL2 (U k) (B j), f⟫_ℂ‖ ^ 2
  exact tsum_mul_left.symm

end
end BoseEinstein

