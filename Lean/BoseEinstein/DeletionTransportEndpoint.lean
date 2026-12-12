import BoseEinstein.DeletionTransportLikelihood

/-!
# Comparing the transported deletion laws

After reindexing the surviving positions by the path edges, the two
conditional weights have the same surviving density. The factors from
integrating out the endpoints are close to one, even after normalization.
-/

namespace BoseEinstein

open MeasureTheory Filter

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A bounded nonnegative endpoint factor preserves integrability of the surviving weight. -/
theorem deletionEndpointWeight_integrable {f t : Ω → ℝ}
    (hf : Integrable f μ) (hf₀ : 0 ≤ᵐ[μ] f)
    (ht : AEStronglyMeasurable t μ) {ε : ℝ} (hε : ε < 1)
    (hClip : ∀ᵐ x ∂μ, 1 - ε ≤ t x ∧ t x ≤ 1) :
    Integrable (fun x ↦ f x * t x) μ := by
  refine hf.mono' (hf.aestronglyMeasurable.mul ht) ?_
  filter_upwards [hf₀, hClip] with x hx htx
  have ht₀ : 0 ≤ t x := (sub_pos.mpr hε).le.trans htx.1
  rw [Real.norm_of_nonneg (mul_nonneg hx ht₀)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left htx.2 hx

/-- Bounds on the endpoint factor need only hold on the support of the
surviving density to give an integrable product. -/
theorem deletionEndpointWeight_integrable_of_support {f t : Ω → ℝ}
    (hf : Integrable f μ) (hf₀ : 0 ≤ᵐ[μ] f)
    (ht : AEStronglyMeasurable t μ)
    (hClip : ∀ᵐ x ∂μ, f x ≠ 0 → 0 ≤ t x ∧ t x ≤ 1) :
    Integrable (fun x ↦ f x * t x) μ := by
  refine hf.mono' (hf.aestronglyMeasurable.mul ht) ?_
  filter_upwards [hf₀, hClip] with x hx htx
  by_cases h : f x = 0
  · simp [h]
  · rw [Real.norm_of_nonneg (mul_nonneg hx (htx h).1)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (htx h).2 hx

private theorem endpointWeight_mass_bounds {f t : Ω → ℝ}
    (hf : Integrable f μ) (hf₀ : 0 ≤ᵐ[μ] f)
    (ht : Integrable (fun x ↦ f x * t x) μ) {ε : ℝ}
    (hClip : ∀ᵐ x ∂μ, 1 - ε ≤ t x ∧ t x ≤ 1) :
    (1 - ε) * (∫ x, f x ∂μ) ≤ (∫ x, f x * t x ∂μ) ∧
      (∫ x, f x * t x ∂μ) ≤ ∫ x, f x ∂μ := by
  constructor
  · rw [← integral_const_mul]
    apply integral_mono_ae (hf.const_mul _) ht
    filter_upwards [hf₀, hClip] with x hx htx
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left htx.1 hx
  · apply integral_mono_ae ht hf
    filter_upwards [hf₀, hClip] with x hx htx
    simpa only [mul_one] using mul_le_mul_of_nonneg_left htx.2 hx

private theorem endpointWeight_normalized_bounds {m M t ε : ℝ} (hm : 0 < m)
    (hε : ε < 1) (hlower : (1 - ε) * m ≤ M) (hupper : M ≤ m)
    (htLower : 1 - ε ≤ t) (htUpper : t ≤ 1) :
    1 - ε ≤ t * m / M ∧ t * m / M ≤ (1 - ε)⁻¹ := by
  have hPos : 0 < 1 - ε := sub_pos.mpr hε
  have hM : 0 < M := (mul_pos hPos hm).trans_le hlower
  constructor
  · apply (le_div_iff₀ hM).mpr
    exact (mul_le_mul_of_nonneg_left hupper hPos.le).trans
      (mul_le_mul_of_nonneg_right htLower hm.le)
  · apply (div_le_iff₀ hM).mpr
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ hPos).mpr
    calc
      t * m * (1 - ε) ≤ 1 * m * (1 - ε) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htUpper hm.le) hPos.le
      _ = (1 - ε) * m := by ring
      _ ≤ M := hlower

/-- A common surviving weight gives a path-length independent total
variation bound after integrating out and normalizing the two deleted
endpoint coordinates. -/
theorem deletionEndpoint_totalVariation_le {f a b : Ω → ℝ}
    (hf : Integrable f μ) (hf₀ : 0 ≤ᵐ[μ] f) (hm : 0 < ∫ x, f x ∂μ)
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    {ε : ℝ} (hε : ε < 1)
    (haClip : ∀ᵐ x ∂μ, 1 - ε ≤ a x ∧ a x ≤ 1)
    (hbClip : ∀ᵐ x ∂μ, 1 - ε ≤ b x ∧ b x ≤ 1) :
    (∫ x, |deletionNormalizedDensity μ (fun y ↦ f y * a y) x -
        deletionNormalizedDensity μ (fun y ↦ f y * b y) x| ∂μ) ≤
      (1 - ε)⁻¹ - (1 - ε) := by
  let m := ∫ x, f x ∂μ
  let ma := ∫ x, f x * a x ∂μ
  let mb := ∫ x, f x * b x ∂μ
  let δ := (1 - ε)⁻¹ - (1 - ε)
  have haInt := deletionEndpointWeight_integrable hf hf₀ ha hε haClip
  have hbInt := deletionEndpointWeight_integrable hf hf₀ hb hε hbClip
  have haM : (1 - ε) * m ≤ ma ∧ ma ≤ m := endpointWeight_mass_bounds hf hf₀ haInt haClip
  have hbM : (1 - ε) * m ≤ mb ∧ mb ≤ m := endpointWeight_mass_bounds hf hf₀ hbInt hbClip
  have hPositive : 0 < (1 - ε) * m := mul_pos (sub_pos.mpr hε) hm
  have hPointwise (t : Ω → ℝ) (x : Ω) (ht : (∫ y, f y * t y ∂μ) ≠ 0) :
      deletionNormalizedDensity μ (fun y ↦ f y * t y) x =
        deletionNormalizedDensity μ f x * (t x * m / (∫ y, f y * t y ∂μ)) := by
    simp only [deletionNormalizedDensity]
    change f x * t x / _ = f x / m * (t x * m / _)
    have hm' : m ≠ 0 := hm.ne'
    field_simp
  have hInt : Integrable (fun x ↦ |deletionNormalizedDensity μ (fun y ↦ f y * a y) x -
      deletionNormalizedDensity μ (fun y ↦ f y * b y) x|) μ :=
    ((haInt.div_const ma).sub (hbInt.div_const mb)).abs
  have hRefInt : Integrable (fun x ↦ δ * deletionNormalizedDensity μ f x) μ :=
    (hf.div_const m).const_mul δ
  calc
    _ ≤ ∫ x, δ * deletionNormalizedDensity μ f x ∂μ := by
      apply integral_mono_ae hInt hRefInt
      filter_upwards [hf₀, haClip, hbClip] with x hx hax hbx
      have hn₀ : 0 ≤ deletionNormalizedDensity μ f x := div_nonneg hx hm.le
      have haR := endpointWeight_normalized_bounds hm hε haM.1 haM.2 hax.1 hax.2
      have hbR := endpointWeight_normalized_bounds hm hε hbM.1 hbM.2 hbx.1 hbx.2
      have hR : |a x * m / ma - b x * m / mb| ≤ δ := by
        apply abs_le.mpr
        constructor <;> dsimp only [δ] <;> linarith [haR.1, haR.2, hbR.1, hbR.2]
      rw [hPointwise a x (hPositive.trans_le haM.1).ne',
        hPointwise b x (hPositive.trans_le hbM.1).ne', ← mul_sub, abs_mul,
        abs_of_nonneg hn₀, mul_comm δ]
      exact mul_le_mul_of_nonneg_left hR hn₀
    _ = δ := by rw [integral_const_mul, deletionNormalizedDensity_integral hm.ne', mul_one]

/-- The endpoint bounds are needed only where the common surviving
weight is nonzero. -/
theorem deletionEndpoint_totalVariation_le_of_support {f a b : Ω → ℝ}
    (hf : Integrable f μ) (hfM : Measurable f) (hf₀ : 0 ≤ᵐ[μ] f)
    (hm : 0 < ∫ x, f x ∂μ) (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < 1)
    (haClip : ∀ᵐ x ∂μ, f x ≠ 0 → 1 - ε ≤ a x ∧ a x ≤ 1)
    (hbClip : ∀ᵐ x ∂μ, f x ≠ 0 → 1 - ε ≤ b x ∧ b x ≤ 1) :
    (∫ x, |deletionNormalizedDensity μ (fun y ↦ f y * a y) x -
        deletionNormalizedDensity μ (fun y ↦ f y * b y) x| ∂μ) ≤
      (1 - ε)⁻¹ - (1 - ε) := by
  classical
  let t (c : Ω → ℝ) (x : Ω) := if f x = 0 then 1 else c x
  have ht (c : Ω → ℝ) (hc : AEStronglyMeasurable c μ) : AEStronglyMeasurable (t c) μ :=
    aestronglyMeasurable_const.piecewise (measurableSet_eq_fun hfM measurable_const) hc.restrict
  have hClip (c : Ω → ℝ) (hc : ∀ᵐ x ∂μ, f x ≠ 0 → 1 - ε ≤ c x ∧ c x ≤ 1) :
      ∀ᵐ x ∂μ, 1 - ε ≤ t c x ∧ t c x ≤ 1 := by
    filter_upwards [hc] with x hx
    by_cases hz : f x = 0
    · simpa only [t, ite_eq_left hz] using And.intro (sub_le_self 1 hε₀) (le_refl (1 : ℝ))
    · simpa only [t, ite_eq_right hz] using hx hz
  have hSame (c : Ω → ℝ) : (fun x ↦ f x * t c x) = fun x ↦ f x * c x := by
    funext x
    by_cases hz : f x = 0 <;> simp [t, hz]
  simpa only [hSame] using deletionEndpoint_totalVariation_le hf hf₀ hm (ht a ha) (ht b hb) hε
    (hClip a haClip) (hClip b hbClip)

end
end BoseEinstein
