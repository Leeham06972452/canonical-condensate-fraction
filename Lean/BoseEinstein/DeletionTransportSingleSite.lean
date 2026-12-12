import BoseEinstein.DeletionTransportLikelihood

/-!
# Uniform single-site partition bounds

A normalized site density bounded by M loses at most M times the volume
of the union of the exclusion regions of its fixed neighbors. This holds for
the original mark densities and for the edge target densities.
-/

namespace BoseEinstein

open Filter MeasureTheory

noncomputable section

variable {X I : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- A normalized single-site weight loses at most the sum of the neighbor
exclusion volumes times its upper density bound. -/
theorem deletionSingleSite_partition_ge
    (s : Finset I) (B : I → Set X) {f : X → ℝ} {M v : ℝ}
    (hf : Integrable f μ) (hNorm : (∫ x, f x ∂μ) = 1)
    (hB : ∀ i ∈ s, MeasurableSet (B i)) (hVol : ∀ i ∈ s, μ.real (B i) ≤ v)
    (hM₀ : 0 ≤ M) (hM : ∀ᵐ x ∂μ, f x ≤ M) :
    1 - M * ((s.card : ℝ) * v) ≤
      ∫ x, (⋃ i ∈ s, B i)ᶜ.indicator f x ∂μ := by
  have hCap : μ.real (⋃ i ∈ s, B i) ≤ (s.card : ℝ) * v := by
    calc
      _ ≤ ∑ i ∈ s, μ.real (B i) := measureReal_biUnion_finset_le s B
      _ ≤ ∑ i ∈ s, v := Finset.sum_le_sum hVol
      _ = _ := by simp
  have hUnion : MeasurableSet (⋃ i ∈ s, B i) := MeasurableSet.biUnion s.countable_toSet hB
  have hLoss := (deletionExclusionLoss_le hf hUnion hM).trans (mul_le_mul_of_nonneg_left hCap hM₀)
  have hPart := deletionNormalizer_ge_of_loss hf hUnion (ε := M * ((s.card : ℝ) * v))
    (by simpa only [hNorm, mul_one] using hLoss)
  simpa only [hNorm, mul_one] using hPart

/-- Adding one more edge to a conditional single-site partition loses at
most the density cap times its excluded volume relative to the surviving
mass. The existing neighbors may already impose arbitrary measurable
exclusions with the stated volume bound. -/
theorem deletionSingleSite_partition_ge_of_extra_exclusion
    (s : Finset I) (B : I → Set X) {D : Set X} {f : X → ℝ} {M v v' : ℝ}
    (hf : Integrable f μ) (hNorm : (∫ x, f x ∂μ) = 1)
    (hB : ∀ i ∈ s, MeasurableSet (B i)) (hVol : ∀ i ∈ s, μ.real (B i) ≤ v)
    (hD : MeasurableSet D) (hVol' : μ.real D ≤ v') (hv' : 0 ≤ v')
    (hM₀ : 0 ≤ M) (hM : ∀ᵐ x ∂μ, f x ≤ M)
    (hSmall : 0 < 1 - M * ((s.card : ℝ) * v)) :
    let W := (⋃ i ∈ s, B i)ᶜ.indicator f
    (1 - M * v' / (1 - M * ((s.card : ℝ) * v))) * (∫ x, W x ∂μ) ≤
      ∫ x, Dᶜ.indicator W x ∂μ := by
  intro W
  have hUnion : MeasurableSet (⋃ i ∈ s, B i) := MeasurableSet.biUnion s.countable_toSet hB
  have hW : ∀ᵐ x ∂μ, W x ≤ M := by
    filter_upwards [hM] with x hx
    by_cases h : x ∈ (⋃ i ∈ s, B i)ᶜ
    · simpa only [W, Set.indicator_of_mem h] using hx
    · simpa only [W, Set.indicator_of_notMem h] using hM₀
  exact deletionNormalizer_ge_of_exclusion (hf.indicator hUnion.compl) hD hW
    (mul_nonneg hM₀ hv') (mul_le_mul_of_nonneg_left hVol' hM₀) hSmall
    (deletionSingleSite_partition_ge s B hf hNorm hB hVol hM₀ hM)

/-- A common singleton retains only its fixed exclusions. Under its
conditional law the tilted likelihood is bounded by the original tilt
ratio divided by the surviving partition mass. -/
theorem deletionSingleSite_likelihood_le
    (s : Finset I) (B : I → Set X) {f g : X → ℝ} {M v G : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hf₀ : ∀ x, 0 ≤ f x)
    (hF : (∫ x, f x ∂μ) = 1) (hG : (∫ x, g x ∂μ) = 1)
    (hB : ∀ i ∈ s, MeasurableSet (B i)) (hVol : ∀ i ∈ s, μ.real (B i) ≤ v)
    (hM₀ : 0 ≤ M) (hM : ∀ᵐ x ∂μ, g x ≤ M)
    (hG₀ : 0 ≤ G) (hTilt : ∀ x, g x ≤ G * f x)
    (hSmall : M * ((s.card : ℝ) * v) < 1) (u : X) :
    let C := (⋃ i ∈ s, B i)ᶜ
    deletionConditionalLikelihood μ (C.indicator f) (C.indicator g) u ≤
      G / (1 - M * ((s.card : ℝ) * v)) := by
  intro C
  have hC : MeasurableSet C := (MeasurableSet.biUnion s.countable_toSet hB).compl
  have hε : 0 ≤ 1 - M * ((s.card : ℝ) * v) := (sub_pos.mpr hSmall).le
  have hAllowed : (∫ x, C.indicator f x ∂μ) ≤ 1 := by
    rw [← hF]
    exact integral_mono (hf.indicator hC) hf
      (Set.indicator_le' (fun _ _ ↦ le_rfl) (fun x _ ↦ hf₀ x))
  have hgZ : 1 - M * ((s.card : ℝ) * v) ≤ ∫ x, C.indicator g x ∂μ :=
    deletionSingleSite_partition_ge s B hg hG hB hVol hM₀ hM
  have hCf (x : X) : 0 ≤ C.indicator f x := Set.indicator_nonneg (fun y _ ↦ hf₀ y) x
  apply deletionConditionalLikelihood_le hG₀ hSmall (hCf u)
    (integral_nonneg hCf) ((sub_pos.mpr hSmall).trans_le hgZ)
  · exact ((mul_le_mul_of_nonneg_left hAllowed hε).trans_eq (mul_one _)).trans hgZ
  · by_cases hu : u ∈ C
    · simpa only [Set.indicator_of_mem hu] using hTilt u
    · simp [Set.indicator_of_notMem hu]

end
end BoseEinstein
