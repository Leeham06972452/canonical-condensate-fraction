import BoseEinstein.DeletionTransportGibbsOverlap
import BoseEinstein.DeletionTransportSingleSite

/-!
# Normalizing after fixing the exterior positions

Fixed exclusion balls give a common mask for the original and tilted unary
densities. Each masked density has positive mass when the excluded volume
and the density cap are sufficiently small.
-/

namespace BoseEinstein

open Filter MeasureTheory Set

noncomputable section

variable {X I : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- A common mask from at most `d` fixed exclusion balls leaves the stated
fraction of the original unit mass. -/
theorem deletionExteriorMass_bounds
    (s : Finset I) (B : I → Set X) {d : ℕ} (hd : s.card ≤ d)
    {f : X → ℝ} {M v : ℝ} (hf : Integrable f μ) (hf₀ : ∀ x, 0 ≤ f x)
    (hNorm : (∫ x, f x ∂μ) = 1)
    (hB : ∀ i ∈ s, MeasurableSet (B i)) (hv : 0 ≤ v) (hVol : ∀ i ∈ s, μ.real (B i) ≤ v)
    (hM₀ : 0 ≤ M) (hM : ∀ᵐ x ∂μ, f x ≤ M) :
    let W := (⋃ i ∈ s, B i)ᶜ.indicator f
    1 - M * ((d : ℝ) * v) ≤ (∫ x, W x ∂μ) ∧ (∫ x, W x ∂μ) ≤ 1 := by
  intro W
  have hMask : MeasurableSet (⋃ i ∈ s, B i)ᶜ := (MeasurableSet.biUnion s.countable_toSet hB).compl
  refine ⟨?_, ?_⟩
  · have hd' : (s.card : ℝ) ≤ d := Nat.cast_le.mpr hd
    have hCost := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd' hv) hM₀
    exact (sub_le_sub_left hCost 1).trans
      (deletionSingleSite_partition_ge s B hf hNorm hB hVol hM₀ hM)
  · rw [← hNorm]
    exact integral_mono (hf.indicator hMask) hf
      (indicator_le' (fun _ _ ↦ le_rfl) (fun x _ ↦ hf₀ x))

omit [IsFiniteMeasure μ] in
theorem measurable_deletionNormalizedExterior
    (s : Finset I) (B : I → Set X) {f : X → ℝ} (hf : Measurable f)
    (hB : ∀ i ∈ s, MeasurableSet (B i)) :
    Measurable (deletionNormalizedDensity μ ((⋃ i ∈ s, B i)ᶜ.indicator f)) := by
  have hMask : MeasurableSet (⋃ i ∈ s, B i)ᶜ := (MeasurableSet.biUnion s.countable_toSet hB).compl
  exact (hf.indicator hMask).div_const _

/-- The masked unary weight normalizes to a nonnegative, integrable density
with a uniform upper bound. -/
theorem deletionNormalizedExterior_bounds
    (s : Finset I) (B : I → Set X) {d : ℕ} (hd : s.card ≤ d)
    {f : X → ℝ} {M v : ℝ} (hf : Integrable f μ) (hf₀ : ∀ x, 0 ≤ f x)
    (hNorm : (∫ x, f x ∂μ) = 1)
    (hB : ∀ i ∈ s, MeasurableSet (B i)) (hv : 0 ≤ v) (hVol : ∀ i ∈ s, μ.real (B i) ≤ v)
    (hM₀ : 0 ≤ M) (hM : ∀ᵐ x ∂μ, f x ≤ M) (hSmall : 0 < 1 - M * ((d : ℝ) * v)) :
    let F := deletionNormalizedDensity μ ((⋃ i ∈ s, B i)ᶜ.indicator f)
    Integrable F μ ∧ (∀ x, 0 ≤ F x) ∧ (∫ x, F x ∂μ) = 1 ∧
      (∀ᵐ x ∂μ, F x ≤ M / (1 - M * ((d : ℝ) * v))) := by
  intro F
  let C := (⋃ i ∈ s, B i)ᶜ
  have hMask : MeasurableSet C := (MeasurableSet.biUnion s.countable_toSet hB).compl
  have hMass := (deletionExteriorMass_bounds s B hd hf hf₀ hNorm hB hv hVol hM₀ hM).1
  change 1 - M * ((d : ℝ) * v) ≤ (∫ x, C.indicator f x ∂μ) at hMass
  have hPos := hSmall.trans_le hMass
  refine ⟨(hf.indicator hMask).div_const _, fun x ↦ ?_, deletionNormalizedDensity_integral hPos.ne', ?_⟩
  · exact div_nonneg (indicator_nonneg (fun y _ ↦ hf₀ y) x) hPos.le
  · filter_upwards [hM] with x hx
    have hCap : C.indicator f x ≤ M := indicator_le' (fun _ _ ↦ hx) (fun _ _ ↦ hM₀) x
    calc
      F x ≤ M / (∫ y, C.indicator f y ∂μ) := div_le_div_of_nonneg_right hCap hPos.le
      _ ≤ M / (1 - M * ((d : ℝ) * v)) := div_le_div_of_nonneg_left hM₀ hSmall hMass

/-- Under the same exterior mask, normalizing the original and tilted
weights separately preserves domination up to the surviving-mass factor. -/
theorem deletionNormalizedExterior_tilt_le
    (s : Finset I) (B : I → Set X) {d : ℕ} (hd : s.card ≤ d)
    {f g : X → ℝ} {M v G : ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hF : (∫ x, f x ∂μ) = 1) (hG : (∫ x, g x ∂μ) = 1)
    (hB : ∀ i ∈ s, MeasurableSet (B i)) (hv : 0 ≤ v) (hVol : ∀ i ∈ s, μ.real (B i) ≤ v)
    (hM₀ : 0 ≤ M) (hMf : ∀ᵐ x ∂μ, f x ≤ M) (hMg : ∀ᵐ x ∂μ, g x ≤ M)
    (hG₀ : 0 ≤ G) (hTilt : ∀ x, g x ≤ G * f x)
    (hSmall : 0 < 1 - M * ((d : ℝ) * v)) (x : X) :
    let C := (⋃ i ∈ s, B i)ᶜ
    deletionNormalizedDensity μ (C.indicator g) x ≤
      (G / (1 - M * ((d : ℝ) * v))) * deletionNormalizedDensity μ (C.indicator f) x := by
  intro C
  have hMf' := deletionExteriorMass_bounds s B hd hf hf₀ hF hB hv hVol hM₀ hMf
  have hMg' := (deletionExteriorMass_bounds s B hd hg hg₀ hG hB hv hVol hM₀ hMg).1
  have hfPos : 0 < ∫ y, C.indicator f y ∂μ := hSmall.trans_le hMf'.1
  have hgPos : 0 < ∫ y, C.indicator g y ∂μ := hSmall.trans_le hMg'
  have hfMask : 0 ≤ C.indicator f x := indicator_nonneg (fun y _ ↦ hf₀ y) x
  have hMasked : C.indicator g x ≤ G * C.indicator f x := by
    by_cases hx : x ∈ C
    · simpa only [indicator_of_mem hx] using hTilt x
    · simp only [indicator_of_notMem hx, mul_zero, le_refl]
  have hBase : C.indicator f x ≤ deletionNormalizedDensity μ (C.indicator f) x :=
    (le_div_iff₀ hfPos).mpr ((mul_le_mul_of_nonneg_left hMf'.2 hfMask).trans_eq (mul_one _))
  calc
    _ ≤ (G * C.indicator f x) / (∫ y, C.indicator g y ∂μ) :=
      div_le_div_of_nonneg_right hMasked hgPos.le
    _ ≤ (G * C.indicator f x) / (1 - M * ((d : ℝ) * v)) :=
      div_le_div_of_nonneg_left (mul_nonneg hG₀ hfMask) hSmall hMg'
    _ = (G / (1 - M * ((d : ℝ) * v))) * C.indicator f x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hBase (div_nonneg hG₀ hSmall.le)

/-- A nonzero scalar cancels in a normalized density. -/
theorem deletionNormalizedDensity_const_mul {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (f : Ω → ℝ) {c : ℝ} (hc : c ≠ 0) (u : Ω) :
    deletionNormalizedDensity ν (fun x ↦ c * f x) u = deletionNormalizedDensity ν f u := by
  unfold deletionNormalizedDensity
  rw [integral_const_mul, mul_div_mul_left _ _ hc]

/-- Each of the two weights in a section likelihood can be scaled independently. -/
theorem deletionSectionLikelihood_const_mul {J : Type*} [DecidableEq J] {Ω : J → Type*}
    [∀ j, MeasurableSpace (Ω j)] (ν : (j : J) → Measure (Ω j)) (S : Finset J)
    (F G : ((j : J) → Ω j) → ℝ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (u : (j : J) → Ω j) :
    deletionSectionLikelihood ν S (fun x ↦ a * F x) (fun x ↦ b * G x) u =
      deletionSectionLikelihood ν S F G u := by
  have hScale : a / b * (b / a) = 1 := by
    rw [← mul_div_mul_comm, mul_comm b a, div_self (mul_ne_zero ha hb)]
  let ZF := deletionSectionPartition ν S F u
  let ZG := deletionSectionPartition ν S G u
  simp only [deletionSectionLikelihood, deletionSectionPartition, integral_const_mul, mul_div_mul_comm]
  change (a / b * (ZF / ZG)) * (b / a * (G u / F u)) = (ZF / ZG) * (G u / F u)
  calc
    _ = (a / b * (b / a)) * ((ZF / ZG) * (G u / F u)) := by ring
    _ = _ := by rw [hScale, one_mul]

variable {J : Type*} {V : J → Type*} [Fintype J] [∀ j, Fintype (V j)]

omit [MeasurableSpace X] in
/-- Scaling each unary factor multiplies the full Gibbs weight by the
product of those scalars. -/
theorem deletionGibbsWeight_mul_factors
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) (c : (j : J) → V j → ℝ) :
    deletionGibbsWeight E (fun j a x ↦ c j a * f j a x) H =
      fun u ↦ (∏ a : Σ j, V j, c a.1 a.2) * deletionGibbsWeight E f H u := by
  funext u
  unfold deletionGibbsWeight
  rw [Finset.prod_mul_distrib, mul_assoc]

/-- Independent unary rescalings leave the normalized Gibbs overlap unchanged. -/
theorem deletionGibbsOverlapIntegrand_mul_factors [DecidableEq J]
    (ν : (j : J) → Measure (V j → X)) (A B : Finset J)
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f g₁ g₂ : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) (c c₁ c₂ : (j : J) → V j → ℝ)
    (hc : ∀ j a, c j a ≠ 0) (hc₁ : ∀ j a, c₁ j a ≠ 0) (hc₂ : ∀ j a, c₂ j a ≠ 0)
    (u : (j : J) → V j → X) :
    deletionGibbsOverlapIntegrand ν A B
      (deletionGibbsWeight E (fun j a x ↦ c j a * f j a x) H)
      (deletionGibbsWeight E (fun j a x ↦ c₁ j a * g₁ j a x) H)
      (deletionGibbsWeight E (fun j a x ↦ c₂ j a * g₂ j a x) H) u =
    deletionGibbsOverlapIntegrand ν A B (deletionGibbsWeight E f H)
      (deletionGibbsWeight E g₁ H) (deletionGibbsWeight E g₂ H) u := by
  have hProd (d : (j : J) → V j → ℝ) (hd : ∀ j a, d j a ≠ 0) :
      (∏ a : Σ j, V j, d a.1 a.2) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hd _ _
  simp only [deletionGibbsOverlapIntegrand, deletionGibbsWeight_mul_factors,
    deletionNormalizedDensity_const_mul _ _ (hProd c hc),
    deletionSectionLikelihood_const_mul _ _ _ _ (hProd c hc) (hProd c₁ hc₁),
    deletionSectionLikelihood_const_mul _ _ _ _ (hProd c hc) (hProd c₂ hc₂)]

end
end BoseEinstein
