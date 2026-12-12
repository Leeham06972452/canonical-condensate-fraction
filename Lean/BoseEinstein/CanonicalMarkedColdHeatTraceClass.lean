import BoseEinstein.CanonicalMarkedColdHeatGram
import BoseEinstein.LocalExchangeOutputMarginal
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # A positive trace-class realization of the localized heat kernel -/

namespace BoseEinstein

open MeasureTheory Filter Set InnerProductSpace
open OAI.HardSphere
open scoped ENNReal InnerProductSpace ComplexConjugate

open private basis_hasSum_norm_sq from BoseEinstein.LocalExchangeOutputMarginal

noncomputable section

abbrev ColdTorusL2 (L : SideLength) := Lp ℂ 2 (volume : Measure (Torus L))
abbrev ColdTorusPairL2 (L : SideLength) := Lp ℂ 2
  ((volume : Measure (Torus L)).prod (volume : Measure (Torus L)))

private theorem measurable_coldHeatFeature (L : SideLength) (h : ℝ) {ψ : Torus L → ℝ} (hψ : Measurable ψ) :
    Measurable (fun p : Torus L × Torus L ↦ coldLocalizedHeatFeature L h ψ p.1 p.2) :=
  ((Real.continuous_sqrt.measurable.comp hψ).comp measurable_fst).mul
    (measurable_freeTorusHeatKernel L h).ennreal_toReal

private theorem integrable_coldHeatFeature_sq (L : SideLength) {h : ℝ} (hh : 0 < h)
    {ψ : Torus L → ℝ} (hψ : Measurable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) (hInt : Integrable ψ) :
    Integrable (fun p : Torus L × Torus L ↦ coldLocalizedHeatFeature L h ψ p.1 p.2 ^ 2)
      ((volume : Measure (Torus L)).prod volume) := by
  have hFinite : (∫⁻ x, ENNReal.ofReal (ψ x)) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hInt.aestronglyMeasurable (Eventually.of_forall hψ₀)).mpr hInt
  apply (lintegral_ofReal_ne_top_iff_integrable ((measurable_coldHeatFeature L h hψ).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall (fun _ ↦ sq_nonneg _))).mp
  rw [lintegral_coldLocalizedHeatFeature_sq L hh hψ hψ₀]
  exact ENNReal.mul_ne_top (freeTorusHeatKernel_ne_top L (add_pos hh hh) 0 0) hFinite

private theorem memLp_coldHeatFeature (L : SideLength) {h : ℝ} (hh : 0 < h)
    {ψ : Torus L → ℝ} (hψ : Measurable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) (hInt : Integrable ψ) :
    MemLp (fun p : Torus L × Torus L ↦ (coldLocalizedHeatFeature L h ψ p.1 p.2 : ℂ)) 2
      ((volume : Measure (Torus L)).prod volume) := by
  apply (memLp_two_iff_integrable_sq_norm (Complex.continuous_ofReal.measurable.comp
    (measurable_coldHeatFeature L h hψ)).aestronglyMeasurable).mpr
  simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    integrable_coldHeatFeature_sq L hh hψ hψ₀ hInt

/-- The Hilbert--Schmidt Gram factor as a joint square-integrable wave. -/
def coldHeatFeatureWave (L : SideLength) {h : ℝ} (hh : 0 < h) {ψ : Torus L → ℝ}
    (hψ : Measurable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) (hInt : Integrable ψ) :
    ColdTorusPairL2 L :=
  (memLp_coldHeatFeature L hh hψ hψ₀ hInt).toLp _

theorem coldHeatFeatureWave_norm_sq (L : SideLength) {h : ℝ} (hh : 0 < h) {ψ : Torus L → ℝ}
    (hψ : Measurable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) (hInt : Integrable ψ) :
    ‖coldHeatFeatureWave L hh hψ hψ₀ hInt‖ ^ 2 =
      (freeTorusHeatKernel L (h + h) 0 0).toReal * ∫ x, ψ x := by
  rw [OAI.IndicatorStrong.norm_sq_integral]
  have hEq : (∫ p, ‖coldHeatFeatureWave L hh hψ hψ₀ hInt p‖ ^ 2
      ∂((volume : Measure (Torus L)).prod volume)) =
      ∫ p : Torus L × Torus L, coldLocalizedHeatFeature L h ψ p.1 p.2 ^ 2
        ∂((volume : Measure (Torus L)).prod volume) := by
    apply integral_congr_ae
    filter_upwards [(memLp_coldHeatFeature L hh hψ hψ₀ hInt).coeFn_toLp] with p hp
    rw [show coldHeatFeatureWave L hh hψ hψ₀ hInt p = _ from hp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hEq]
  have hL := lintegral_coldLocalizedHeatFeature_sq L hh hψ hψ₀
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_coldHeatFeature_sq L hh hψ hψ₀ hInt)
      (Eventually.of_forall (fun _ ↦ sq_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hψ₀)] at hL
  apply_fun ENNReal.toReal at hL
  simpa only [ENNReal.toReal_ofReal (integral_nonneg (fun _ ↦ sq_nonneg _)), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (integral_nonneg hψ₀)] using hL

/-- Rank-one expansion of the localized heat operator, using columns
of the physical Gram factor in an arbitrary spectator basis. -/
def coldHeatGramOperator (L : SideLength) {J : Type*} (B : HilbertBasis J ℂ (ColdTorusL2 L))
    (F : ColdTorusPairL2 L) : ColdTorusL2 L →L[ℂ] ColdTorusL2 L :=
  ∑' j, rankOne ℂ (localExchangeOutputColumn F (B j)) (localExchangeOutputColumn F (B j))

theorem hasSum_norm_coldHeatGramOperator_terms (L : SideLength) {I J : Type*} [Countable I]
    (A : HilbertBasis I ℂ (ColdTorusL2 L)) (B : HilbertBasis J ℂ (ColdTorusL2 L))
    (F : ColdTorusPairL2 L) :
    HasSum (fun j ↦ ‖rankOne ℂ (localExchangeOutputColumn F (B j)) (localExchangeOutputColumn F (B j))‖)
      (‖F‖ ^ 2) := by
  simpa only [norm_rankOne, ← pow_two] using hasSum_localExchangeOutputColumn_norm_sq A B F

/-- The trace-class expansion is positive, and the quadratic form is
the sum of the squared overlaps with the Gram columns. -/
theorem coldHeatGramOperator_inner_self (L : SideLength) {I J : Type*} [Countable I]
    (A : HilbertBasis I ℂ (ColdTorusL2 L)) (B : HilbertBasis J ℂ (ColdTorusL2 L))
    (F : ColdTorusPairL2 L) (u : ColdTorusL2 L) :
    ⟪u, coldHeatGramOperator L B F u⟫_ℂ =
      ∑' j, (‖⟪localExchangeOutputColumn F (B j), u⟫_ℂ‖ ^ 2 : ℝ) := by
  let G (j : J) := rankOne ℂ (localExchangeOutputColumn F (B j)) (localExchangeOutputColumn F (B j))
  have hG : Summable G := (hasSum_norm_coldHeatGramOperator_terms L A B F).summable.of_norm
  let M : (ColdTorusL2 L →L[ℂ] ColdTorusL2 L) →L[ℂ] ℂ :=
    (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ (ColdTorusL2 L) u)
  have hNorm (j : J) : M (G j) = (‖⟪localExchangeOutputColumn F (B j), u⟫_ℂ‖ ^ 2 : ℝ) := by
    change ⟪u, rankOne ℂ (localExchangeOutputColumn F (B j)) (localExchangeOutputColumn F (B j)) u⟫_ℂ = _
    rw [rankOne_apply, inner_smul_right, ← inner_conj_symm u (localExchangeOutputColumn F (B j)),
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hReal : Summable (fun j ↦ ‖⟪localExchangeOutputColumn F (B j), u⟫_ℂ‖ ^ 2) :=
    (Complex.reCLM.summable (M.summable hG)).congr (fun j ↦ by rw [hNorm]; rfl)
  change M (∑' j, G j) = _
  rw [M.map_tsum hG, show (↑(∑' j, ‖⟪localExchangeOutputColumn F (B j), u⟫_ℂ‖ ^ 2) : ℂ) =
    ∑' j, ((‖⟪localExchangeOutputColumn F (B j), u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) from Complex.ofRealCLM.map_tsum hReal]
  exact tsum_congr hNorm

theorem isPositive_coldHeatGramOperator (L : SideLength) {I J : Type*} [Countable I]
    (A : HilbertBasis I ℂ (ColdTorusL2 L)) (B : HilbertBasis J ℂ (ColdTorusL2 L))
    (F : ColdTorusPairL2 L) :
    (coldHeatGramOperator L B F).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro u
  let r := ∑' j, ‖⟪localExchangeOutputColumn F (B j), u⟫_ℂ‖ ^ 2
  have hEq : ⟪coldHeatGramOperator L B F u, u⟫_ℂ = (r : ℂ) := by
    rw [← inner_conj_symm, coldHeatGramOperator_inner_self L A B F u]
    exact Complex.conj_ofReal r
  rw [hEq]
  change ((Complex.re (r : ℂ) : ℝ) : ℂ) = (r : ℂ) ∧ 0 ≤ Complex.re (r : ℂ)
  rw [Complex.ofReal_re]
  exact ⟨rfl, tsum_nonneg (fun _ ↦ sq_nonneg _)⟩

private theorem memLp_coldHeatFeature_row (L : SideLength) {h : ℝ} (hh : 0 < h)
    {ψ : Torus L → ℝ} (hψ : Measurable ψ) (x : Torus L) :
    MemLp (fun z ↦ (coldLocalizedHeatFeature L h ψ x z : ℂ)) 2 (volume : Measure (Torus L)) := by
  have hRow : Measurable (fun z ↦ coldLocalizedHeatFeature L h ψ x z) :=
    (measurable_coldHeatFeature L h hψ).comp (measurable_const.prodMk measurable_id)
  refine (memLp_two_iff_integrable_sq_norm (Complex.continuous_ofReal.measurable.comp hRow).aestronglyMeasurable).mpr ?_
  simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← pow_two] using
    integrable_coldLocalizedHeatFeature_mul L hh ψ x x

private def coldHeatFeatureRow (L : SideLength) {h : ℝ} (hh : 0 < h)
    {ψ : Torus L → ℝ} (hψ : Measurable ψ) (x : Torus L) : ColdTorusL2 L :=
  (memLp_coldHeatFeature_row L hh hψ x).toLp _

private theorem inner_coldHeatFeatureRow (L : SideLength) {h : ℝ} (hh : 0 < h)
    {ψ : Torus L → ℝ} (hψ : Measurable ψ) (x y : Torus L) :
    ⟪coldHeatFeatureRow L hh hψ y, coldHeatFeatureRow L hh hψ x⟫_ℂ =
      (coldLocalizedHeatKernel L h ψ x y : ℂ) := by
  rw [L2.inner_def, coldLocalizedHeatKernel_eq_integral_feature_mul L hh ψ]
  rw [show ((∫ z, coldLocalizedHeatFeature L h ψ x z * coldLocalizedHeatFeature L h ψ y z : ℝ) : ℂ) =
    ∫ z, ((coldLocalizedHeatFeature L h ψ x z * coldLocalizedHeatFeature L h ψ y z : ℝ) : ℂ) from
      integral_ofReal.symm]
  apply integral_congr_ae
  filter_upwards [(memLp_coldHeatFeature_row L hh hψ x).coeFn_toLp,
    (memLp_coldHeatFeature_row L hh hψ y).coeFn_toLp] with z hx hy
  simp only [RCLike.inner_apply, show coldHeatFeatureRow L hh hψ x z = _ from hx,
    show coldHeatFeatureRow L hh hψ y z = _ from hy, Complex.conj_ofReal, Complex.ofReal_mul]

/-- The rank-one series has the original localized heat kernel almost
everywhere. This identifies the positive trace-class operator with the
physical spatial majorant rather than only with an abstract Gram form. -/
theorem ae_hasSum_coldLocalizedHeatKernel_columns (L : SideLength) {h : ℝ} (hh : 0 < h)
    {ψ : Torus L → ℝ} (hψ : Measurable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) (hInt : Integrable ψ)
    {J : Type*} [Countable J] (B : HilbertBasis J ℂ (ColdTorusL2 L)) :
    let F := coldHeatFeatureWave L hh hψ hψ₀ hInt
    ∀ᵐ p : Torus L × Torus L ∂((volume : Measure (Torus L)).prod volume),
      HasSum (fun j ↦ localExchangeOutputColumn F (B j) p.1 * conj (localExchangeOutputColumn F (B j) p.2))
        (coldLocalizedHeatKernel L h ψ p.1 p.2 : ℂ) := by
  intro F
  let μ := (volume : Measure (Torus L))
  let Row := coldHeatFeatureRow L hh hψ
  have hF : F =ᵐ[μ.prod μ] fun p ↦ (coldLocalizedHeatFeature L h ψ p.1 p.2 : ℂ) :=
    (memLp_coldHeatFeature L hh hψ hψ₀ hInt).coeFn_toLp
  have hRow (j : J) : localExchangeOutputColumn F (B j) =ᵐ[μ] fun x ↦ ⟪B j, Row x⟫_ℂ := by
    filter_upwards [localExchangeOutputColumn_ae F (B j), Measure.ae_ae_of_ae_prod hF] with x hCol hRow
    rw [hCol, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hRow, (memLp_coldHeatFeature_row L hh hψ x).coeFn_toLp] with y hFy hRy
    rw [RCLike.inner_apply, hFy, show Row x y = _ from hRy]
    ring
  have hAll := ae_all_iff.mpr hRow
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hAll,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hAll] with p hx hy
  have hInner := inner_coldHeatFeatureRow L hh hψ p.1 p.2
  rw [← hInner]
  refine (B.hasSum_inner_mul_inner (Row p.2) (Row p.1)).congr_fun (fun j ↦ ?_)
  rw [hx j, hy j, ← inner_conj_symm (Row p.2) (B j), mul_comm]

/-- The Hilbert space used by the physical kernel admits a countable
Hilbert basis, as needed for the almost-everywhere series. -/
theorem exists_countable_coldTorusHilbertBasis (L : SideLength) :
    ∃ D : Set (ColdTorusL2 L), D.Countable ∧ Nonempty (HilbertBasis D ℂ (ColdTorusL2 L)) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  obtain ⟨D, B, _⟩ := exists_hilbertBasis ℂ (ColdTorusL2 L)
  obtain ⟨Q, hQ, hDense⟩ := TopologicalSpace.SeparableSpace.exists_countable_dense (α := ColdTorusL2 L)
  let _ : Countable Q := hQ.to_subtype
  have hClose (i : D) : ∃ q : Q, dist (B i) (q : ColdTorusL2 L) < 1 / 3 := by
    obtain ⟨q, hq, hD⟩ := hDense.exists_dist_lt (B i) (by norm_num : (0 : ℝ) < 1 / 3)
    exact ⟨⟨q, hq⟩, hD⟩
  choose q hq using hClose
  have hInj : Function.Injective q := by
    intro i j he
    by_contra hij
    have hd := dist_triangle (B i) (q i : ColdTorusL2 L) (B j)
    have hj := hq j
    rw [← he, dist_comm] at hj
    have hDist : dist (B i) (B j) < 2 / 3 := by linarith [hq i]
    rw [dist_eq_norm] at hDist
    have hOrth := norm_sub_sq (𝕜 := ℂ) (B i) (B j)
    rw [B.orthonormal.norm_eq_one i, B.orthonormal.norm_eq_one j, B.orthonormal.inner_eq_zero hij] at hOrth
    simp only [map_zero, mul_zero, sub_zero] at hOrth
    nlinarith only [hDist, hOrth, norm_nonneg (B i - B j), sq_nonneg (‖B i - B j‖ - 2 / 3)]
  exact ⟨D, hInj.countable.to_set, ⟨B⟩⟩

/-- The diagonal operator trace in an orthonormal basis is the squared
norm of the physical Gram factor. -/
theorem hasSum_coldHeatGramOperator_trace (L : SideLength) {I J : Type*} [Countable I]
    (A : HilbertBasis I ℂ (ColdTorusL2 L)) (B : HilbertBasis J ℂ (ColdTorusL2 L))
    (F : ColdTorusPairL2 L) :
    HasSum (fun i ↦ (⟪A i, coldHeatGramOperator L B F (A i)⟫_ℂ).re) (‖F‖ ^ 2) := by
  let u := fun j ↦ localExchangeOutputColumn F (B j)
  let d (i : I) (j : J) := ‖⟪u j, A i⟫_ℂ‖ ^ 2
  have hCols : Summable (fun j ↦ ‖u j‖ ^ 2) := (hasSum_localExchangeOutputColumn_norm_sq A B F).summable
  have hRows (i : I) : Summable (d i) := by
    apply Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) _ hCols
    intro j
    have hC := norm_inner_le_norm (𝕜 := ℂ) (u j) (A i)
    rw [A.orthonormal.norm_eq_one i, mul_one] at hC
    exact pow_le_pow_left₀ (norm_nonneg _) hC _
  have hNonneg (i : I) : 0 ≤ (⟪A i, coldHeatGramOperator L B F (A i)⟫_ℂ).re := by
    rw [coldHeatGramOperator_inner_self L A B F, Complex.ofReal_re]
    exact tsum_nonneg (fun _ ↦ sq_nonneg _)
  have hEq (i : I) : ENNReal.ofReal (⟪A i, coldHeatGramOperator L B F (A i)⟫_ℂ).re =
      ∑' j, ENNReal.ofReal (d i j) := by
    rw [coldHeatGramOperator_inner_self L A B F, Complex.ofReal_re,
      ← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ sq_nonneg (‖⟪u j, A i⟫_ℂ‖)) (hRows i)]
  have hCol (j : J) : (∑' i, ENNReal.ofReal (d i j)) = ENNReal.ofReal (‖u j‖ ^ 2) := by
    have h := (basis_hasSum_norm_sq A (u j)).congr_fun (fun i ↦ by rw [norm_inner_symm])
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ sq_nonneg (‖⟪u j, A i⟫_ℂ‖)) h.summable, h.tsum_eq]
  have hTotal : (∑' i, ENNReal.ofReal (⟪A i, coldHeatGramOperator L B F (A i)⟫_ℂ).re) = ENNReal.ofReal (‖F‖ ^ 2) := by
    simp_rw [hEq]
    rw [ENNReal.tsum_comm]
    simp_rw [hCol]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ sq_nonneg (‖u j‖)) hCols,
      (hasSum_localExchangeOutputColumn_norm_sq A B F).tsum_eq]
  have h := ENNReal.hasSum_toReal (f := fun i ↦ ENNReal.ofReal (⟪A i, coldHeatGramOperator L B F (A i)⟫_ℂ).re)
    (hTotal ▸ ENNReal.ofReal_ne_top)
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top), hTotal] at h
  simpa only [ENNReal.toReal_ofReal (hNonneg _), ENNReal.toReal_ofReal (sq_nonneg _)] using h

end
end BoseEinstein
