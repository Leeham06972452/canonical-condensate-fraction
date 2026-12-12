import Mathlib

/-!
# Conditional likelihood for deletion transport

The conditional partition integral includes the unchanged hard exclusions.
Tilting a density on the selected coordinates divides its pointwise ratio by
the corresponding ratio of partition integrals.
-/

namespace BoseEinstein

open MeasureTheory Filter

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A nonnegative density normalized by its partition integral. -/
def deletionNormalizedDensity (μ : Measure Ω) (f : Ω → ℝ) (x : Ω) : ℝ :=
  f x / ∫ y, f y ∂μ

/-- Likelihood of the tilted conditional density relative to the original. -/
def deletionConditionalLikelihood (μ : Measure Ω) (f g : Ω → ℝ) (x : Ω) : ℝ :=
  ((∫ y, f y ∂μ) / (∫ y, g y ∂μ)) * (g x / f x)

theorem deletionNormalizedDensity_integral {μ : Measure Ω} {f : Ω → ℝ}
    (hf : (∫ y, f y ∂μ) ≠ 0) :
    (∫ x, deletionNormalizedDensity μ f x ∂μ) = 1 := by
  simp only [deletionNormalizedDensity, integral_div, div_self hf]

/-- On the original support the likelihood tilts the normalized density,
and both sides vanish wherever the original and tilted weights vanish. -/
theorem deletionNormalizedDensity_mul_likelihood {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : (∫ y, f y ∂μ) ≠ 0) (hg : (∫ y, g y ∂μ) ≠ 0) {x : Ω}
    (hsupp : f x = 0 → g x = 0) :
    deletionNormalizedDensity μ f x * deletionConditionalLikelihood μ f g x =
      deletionNormalizedDensity μ g x := by
  unfold deletionNormalizedDensity deletionConditionalLikelihood
  by_cases hx : f x = 0
  · simp [hx, hsupp hx]
  · field_simp

/-- With positive partition integrals and support domination, the
conditional likelihood has mean one under the original density. -/
theorem integral_deletionConditionalLikelihood_mul_density
    {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : (∫ y, f y ∂μ) ≠ 0) (hg : (∫ y, g y ∂μ) ≠ 0)
    (hsupp : ∀ᵐ x ∂μ, f x = 0 → g x = 0) :
    (∫ x, deletionNormalizedDensity μ f x * deletionConditionalLikelihood μ f g x ∂μ)
      = 1 := by
  calc
    _ = ∫ x, deletionNormalizedDensity μ g x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hsupp] with x hx
      exact deletionNormalizedDensity_mul_likelihood hf hg hx
    _ = 1 := deletionNormalizedDensity_integral hg

/-- Applying the conditional likelihood as a measure density gives
exactly the tilted conditional law. -/
theorem deletionConditionalLikelihood_withDensity {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₀ : 0 ≤ᵐ[μ] f)
    (hZf : 0 < ∫ y, f y ∂μ) (hZg : 0 < ∫ y, g y ∂μ)
    (hsupp : ∀ᵐ x ∂μ, f x = 0 → g x = 0) :
    (μ.withDensity (fun x ↦ ENNReal.ofReal (deletionNormalizedDensity μ f x))).withDensity
        (fun x ↦ ENNReal.ofReal (deletionConditionalLikelihood μ f g x)) =
      μ.withDensity (fun x ↦ ENNReal.ofReal (deletionNormalizedDensity μ g x)) := by
  have hMeasF : Measurable (deletionNormalizedDensity μ f) := hf.div_const _
  have hMeasR : Measurable (deletionConditionalLikelihood μ f g) :=
    (hg.div hf).const_mul _
  rw [← withDensity_mul μ hMeasF.ennreal_ofReal hMeasR.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [hf₀, hsupp] with x hx hs
  have hn₀ : 0 ≤ deletionNormalizedDensity μ f x := div_nonneg hx hZf.le
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul hn₀,
    deletionNormalizedDensity_mul_likelihood hZf.ne' hZg.ne' hs]

/-- The unchanged exclusion indicator cancels on its support, leaving
the conditional partition ratio times the individual density ratios. -/
theorem deletionConditionalLikelihood_eq_prod_ratio {K : Type*} (μ : Measure Ω)
    (s : Finset K) (f g : K → Ω → ℝ) (cut : Ω → ℝ) (x : Ω) (hCut : cut x ≠ 0) :
    deletionConditionalLikelihood μ (fun y ↦ cut y * ∏ i ∈ s, f i y)
        (fun y ↦ cut y * ∏ i ∈ s, g i y) x =
      ((∫ y, cut y * ∏ i ∈ s, f i y ∂μ) / (∫ y, cut y * ∏ i ∈ s, g i y ∂μ)) *
        (∏ i ∈ s, g i x / f i x) := by
  unfold deletionConditionalLikelihood
  rw [mul_div_mul_left _ _ hCut, Finset.prod_div_distrib]

/-- Deleting one exclusion that removes at most an `ε` fraction of the
enlarged integral gives a lower bound on the constrained partition integral. -/
theorem deletionNormalizer_ge_of_loss {μ : Measure Ω} {f : Ω → ℝ} {A : Set Ω}
    (hf : Integrable f μ) (hA : MeasurableSet A) {ε : ℝ}
    (hLoss : (∫ x, A.indicator f x ∂μ) ≤ ε * ∫ x, f x ∂μ) :
    (1 - ε) * (∫ x, f x ∂μ) ≤ ∫ x, (Aᶜ).indicator f x ∂μ := by
  have hSplit :
      (fun x ↦ A.indicator f x + (Aᶜ).indicator f x) = f := by
    funext x
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx]
  have hInt : (∫ x, A.indicator f x + (Aᶜ).indicator f x ∂μ) =
      (∫ x, A.indicator f x ∂μ) + ∫ x, (Aᶜ).indicator f x ∂μ :=
    integral_add (hf.indicator hA) (hf.indicator hA.compl)
  rw [hSplit] at hInt
  linarith

/-- A uniform one-coordinate bound controls the mass lost to an exclusion
ball. The reference measure of the ball supplies the geometric factor. -/
theorem deletionExclusionLoss_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} {A : Set Ω} (hf : Integrable f μ) (hA : MeasurableSet A)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, f x ≤ M) :
    (∫ x, A.indicator f x ∂μ) ≤ M * μ.real A := by
  calc
    _ ≤ ∫ x, A.indicator (fun _ ↦ M) x ∂μ := by
      apply integral_mono_ae (hf.indicator hA) ((integrable_const M).indicator hA)
      filter_upwards [hM] with x hx
      by_cases h : x ∈ A
      · simpa only [Set.indicator_of_mem h] using hx
      · simp only [Set.indicator_of_notMem h, le_refl]
    _ = _ := by rw [integral_indicator_const _ hA, smul_eq_mul, mul_comm]

/-- A positive lower bound on the one-coordinate normalizer converts an
absolute exclusion-ball bound to a relative error, uniformly in the
fixed values of the other coordinates. -/
theorem deletionNormalizer_ge_of_exclusion {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} {A : Set Ω} (hf : Integrable f μ) (hA : MeasurableSet A)
    {M ε m : ℝ} (hM : ∀ᵐ x ∂μ, f x ≤ M)
    (hε : 0 ≤ ε) (hLoss : M * μ.real A ≤ ε) (hm₀ : 0 < m)
    (hm : m ≤ ∫ x, f x ∂μ) :
    (1 - ε / m) * (∫ x, f x ∂μ) ≤ ∫ x, (Aᶜ).indicator f x ∂μ := by
  apply deletionNormalizer_ge_of_loss hf hA
  refine (deletionExclusionLoss_le hf hA hM).trans (hLoss.trans ?_)
  calc
    ε = (ε / m) * m := (div_mul_cancel₀ ε hm₀.ne').symm
    _ ≤ (ε / m) * (∫ x, f x ∂μ) := mul_le_mul_of_nonneg_left hm (div_nonneg hε hm₀.le)

/-- Integrating the same relative loss bound over all other coordinates
preserves the bound. Here the partition integrals are written in the
coordinate order used to estimate the deleted edge. -/
theorem deletionNormalizer_ge_of_section_loss {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Ω} {ν : Measure Y} {f : Y → Ω → ℝ} {A : Y → Set Ω}
    (hf : ∀ᵐ y ∂ν, Integrable (f y) μ) (hA : ∀ᵐ y ∂ν, MeasurableSet (A y))
    (hInt : Integrable (fun y ↦ ∫ x, f y x ∂μ) ν)
    (hIntCompl : Integrable (fun y ↦ ∫ x, ((A y)ᶜ).indicator (f y) x ∂μ) ν)
    {ε : ℝ}
    (hLoss : ∀ᵐ y ∂ν, (∫ x, (A y).indicator (f y) x ∂μ) ≤ ε * ∫ x, f y x ∂μ) :
    (1 - ε) * (∫ y, (∫ x, f y x ∂μ) ∂ν) ≤
      ∫ y, (∫ x, ((A y)ᶜ).indicator (f y) x ∂μ) ∂ν := by
  rw [← integral_const_mul]
  apply integral_mono_ae (hInt.const_mul _) hIntCompl
  filter_upwards [hf, hA, hLoss] with y hy hyA hyLoss
  exact deletionNormalizer_ge_of_loss hy hyA hyLoss

/-- Iterating the single-edge relative loss costs one factor per deleted
edge, regardless of the total number of selected labels. -/
theorem deletionNormalizer_ge_of_edgeDeletions (Z : ℕ → ℝ) (n : ℕ) {ε : ℝ}
    (hε : ε ≤ 1) (hStep : ∀ k < n, (1 - ε) * Z (k + 1) ≤ Z k) :
    (1 - ε) ^ n * Z n ≤ Z 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        (1 - ε) ^ (n + 1) * Z (n + 1) =
            (1 - ε) ^ n * ((1 - ε) * Z (n + 1)) := by rw [pow_succ, mul_assoc]
        _ ≤ (1 - ε) ^ n * Z n :=
          mul_le_mul_of_nonneg_left (hStep n (Nat.lt_succ_self n))
            (pow_nonneg (sub_nonneg.mpr hε) _)
        _ ≤ Z 0 := ih fun k hk ↦ hStep k (Nat.lt_succ_of_lt hk)

/-- When enlarging the exclusion graph, compare the original overlap
integrand to the enlarged one by applying this to its three partition
ratios: one for the union density and one for each conditional likelihood.
The unnormalized numerators can only increase. -/
theorem deletionNormalizer_prod_ratio_le {K : Type*} (s : Finset K)
    {a a' Z Z' θ : K → ℝ}
    (ha₀ : ∀ i ∈ s, 0 ≤ a i) (ha : ∀ i ∈ s, a i ≤ a' i)
    (hZ : ∀ i ∈ s, 0 < Z i) (hZ' : ∀ i ∈ s, 0 < Z' i)
    (hθ : ∀ i ∈ s, 0 < θ i) (hSmall : ∀ i ∈ s, θ i * Z' i ≤ Z i) :
    (∏ i ∈ s, a i / Z i) ≤ (∏ i ∈ s, (θ i)⁻¹) * (∏ i ∈ s, a' i / Z' i) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun i hi ↦ div_nonneg (ha₀ i hi) (hZ i hi).le)
  intro i hi
  calc
    _ ≤ a' i / Z i := div_le_div_of_nonneg_right (ha i hi) (hZ i hi).le
    _ ≤ a' i / (θ i * Z' i) :=
      div_le_div_of_nonneg_left ((ha₀ i hi).trans (ha i hi))
        (mul_pos (hθ i hi) (hZ' i hi)) (hSmall i hi)
    _ = _ := by field_simp [(hθ i hi).ne', (hZ' i hi).ne']

/-- The accumulated normalization penalty is exponential in the number
of deleted exclusions or coincident labels that contributed factors. -/
theorem deletionNormalizer_penalty_le_exp {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2)
    (n : ℕ) : ((1 - ε)⁻¹) ^ n ≤ Real.exp (2 * ε * (n : ℝ)) := by
  have hPos : 0 < 1 - ε := by linarith
  have hInv : (1 - ε)⁻¹ ≤ 1 + 2 * ε := by
    rw [← one_div]
    apply (div_le_iff₀ hPos).mpr
    have hSmall : 0 ≤ 1 - 2 * ε := by linarith
    nlinarith [mul_nonneg hSmall hε₀]
  have hExp : 1 + 2 * ε ≤ Real.exp (2 * ε) := by linarith [Real.add_one_le_exp (2 * ε)]
  calc
    _ ≤ (Real.exp (2 * ε)) ^ n :=
      pow_le_pow_left₀ (inv_nonneg.mpr hPos.le) (hInv.trans hExp) n
    _ = _ := by rw [mul_comm (2 * ε) (n : ℝ), Real.exp_nat_mul]

/-- Conditioning a probability density to avoid an excluded set changes
any terminal-cube probability by at most the excluded mass. Here `p` is
the reference event probability, `b` is the excluded part of the event,
and `d` is the total excluded mass. -/
theorem deletionConditionalEvent_abs_sub_le {p b d : ℝ}
    (hd₀ : 0 ≤ d) (hd₁ : d < 1) (hb₀ : 0 ≤ b) (hbd : b ≤ d)
    (hbp : b ≤ p) (hpm : p - b ≤ 1 - d) :
    |(p - b) / (1 - d) - p| ≤ d := by
  let q := (p - b) / (1 - d)
  have hd : 0 < 1 - d := sub_pos.mpr hd₁
  have hq₀ : 0 ≤ q := div_nonneg (sub_nonneg.mpr hbp) hd.le
  have hq₁ : q ≤ 1 := (div_le_one hd).mpr hpm
  have hq : q * (1 - d) = p - b := div_mul_cancel₀ _ hd.ne'
  change |q - p| ≤ d
  exact abs_le.mpr ⟨by nlinarith [mul_nonneg hq₀ hd₀],
    by nlinarith [mul_le_mul_of_nonneg_left hq₁ hd₀]⟩

/-- The single-coordinate tilted likelihood has the pointwise bound used
for coincident labels. -/
theorem deletionConditionalLikelihood_le {μ : Measure Ω} {f g : Ω → ℝ} {x : Ω}
    {G ε : ℝ} (hG : 0 ≤ G) (hε : ε < 1)
    (hf : 0 ≤ f x) (hF : 0 ≤ ∫ y, f y ∂μ) (hZg : 0 < ∫ y, g y ∂μ)
    (hNorm : (1 - ε) * (∫ y, f y ∂μ) ≤ ∫ y, g y ∂μ)
    (hTilt : g x ≤ G * f x) :
    deletionConditionalLikelihood μ f g x ≤ G / (1 - ε) := by
  have hε' : 0 < 1 - ε := sub_pos.mpr hε
  have hPoint : g x / f x ≤ G := by
    rcases hf.eq_or_lt with h | h
    · simpa [← h] using hG
    · exact (div_le_iff₀ h).mpr hTilt
  have hPart : ((∫ y, f y ∂μ) / (∫ y, g y ∂μ)) ≤ (1 - ε)⁻¹ := by
    apply (div_le_iff₀ hZg).mpr
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hε').mpr (by simpa only [mul_comm] using hNorm)
  unfold deletionConditionalLikelihood
  calc
    _ ≤ ((∫ y, f y ∂μ) / (∫ y, g y ∂μ)) * G :=
      mul_le_mul_of_nonneg_left hPoint (div_nonneg hF hZg.le)
    _ ≤ (1 - ε)⁻¹ * G := mul_le_mul_of_nonneg_right hPart hG
    _ = G / (1 - ε) := inv_mul_eq_div _ _

/-- The overlap under the edge-deleted product law splits over its
independent blocks. Exclusive blocks and the unaltered anchor cost one.
Each common label with a changed density contributes a factor `G`. -/
theorem deletionOverlap_independentBlocks_le {J : Type*} [Fintype J]
    {X : J → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : (i : J) → Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (S : Finset J) (r t : (i : J) → X i → ℝ) {G : ℝ}
    (hNonneg : ∀ i, ∀ᵐ x ∂(μ i), 0 ≤ r i x * t i x)
    (hExclusive : ∀ i ∉ S, (∫ x, r i x * t i x ∂(μ i)) ≤ 1)
    (hShared : ∀ i ∈ S, (∫ x, r i x * t i x ∂(μ i)) ≤ G) :
    (∫ x : (i : J) → X i, (∏ i, r i (x i)) * (∏ i, t i (x i)) ∂(Measure.pi μ))
      ≤ G ^ S.card := by
  classical
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i x ↦ r i x * t i x)]
  calc
    _ ≤ ∏ i, if i ∈ S then G else 1 := by
      apply Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg_of_ae (hNonneg i))
      intro i _
      by_cases hi : i ∈ S
      · simpa only [ite_eq_left hi] using hShared i hi
      · simpa only [ite_eq_right hi] using hExclusive i hi
    _ = G ^ S.card := by
      have hFilter : (Finset.univ.filter fun i ↦ i ∈ S) = S := by ext; simp
      rw [← Finset.prod_filter, hFilter, Finset.prod_const]

end
end BoseEinstein
