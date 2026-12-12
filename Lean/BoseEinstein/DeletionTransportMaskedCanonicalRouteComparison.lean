import BoseEinstein.DeletionTransportCanonicalCenteredError
import BoseEinstein.DeletionTransportRouteMaskedNormalization

/-! # The actual canonical comparison with frozen and exposed exclusions -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {A K : Type*}

/-- A local count of fixed centers controls the normalized, masked
one-body density even though the actual mask includes all fixed centers. -/
theorem deletionTorusFixedMask_normalized_bounds (L : SideLength) (anchor : A → Torus L)
    (fixed : Finset K) (center : K → Torus L) (f : A → Torus L → ℝ)
    {r s M : ℝ} {dExt : ℕ} (hs : 0 ≤ s) (hsr : s ≤ r) (hM : 0 ≤ M)
    (hf : DeletionGibbsUnaryBounds volume M (fun a (_ : Unit) ↦ f a))
    (hfPoint : ∀ a x, f a x ≤ M)
    (hSupp : ∀ a x, f a x ≠ 0 → torusDistance L (anchor a) x ≤ 6 * r)
    (hCount : ∀ a, (fixed.filter fun k ↦ torusDistance L (anchor a) (center k) ≤ 7 * r).card ≤ dExt) :
    let mask := deletionRetainedFixedAllowed L fixed center s
    let c := 1 - M * ((dExt : ℝ) * (4 * Real.pi * s ^ 3))
    let f' := fun a ↦ deletionNormalizedDensity volume (mask.indicator (f a))
    0 < c →
    (∀ a, (∫ x, mask.indicator (f a) x) ∈ Icc c 1) ∧
      DeletionGibbsUnaryBounds volume (M / c) (fun a (_ : Unit) ↦ f' a) ∧
      (∀ a x, f' a x ≤ M / c) ∧
      (∀ a x, f' a x ≠ 0 → torusDistance L (anchor a) x ≤ 6 * r) ∧
      (∀ a x, x ∈ mask → f a x ≤ f' a x) := by
  intro mask c f' hc
  let v := 4 * Real.pi * s ^ 3
  let near (a : A) := fixed.filter fun k ↦ torusDistance L (anchor a) (center k) ≤ 7 * r
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hDecomp (a : A) : mask.indicator (f a) =
      (deletionRetainedFixedAllowed L (near a) center s).indicator (f a) := by
    funext x
    by_cases hx : f a x = 0
    · classical
      simp [indicator_apply, hx]
    · have hMem := mem_deletionRetainedFixedAllowed_iff_local L fixed center hsr (hSupp a x hx)
      by_cases hm : x ∈ mask
      · rw [indicator_of_mem hm, indicator_of_mem (hMem.mp hm)]
      · rw [indicator_of_notMem hm, indicator_of_notMem (fun h ↦ hm (hMem.mpr h))]
  have hMass (a : A) : (∫ x, mask.indicator (f a) x) ∈ Icc c 1 := by
    rw [hDecomp]
    exact deletionExteriorMass_bounds (near a) (fun k ↦ deletionTorusExclusionBall L (center k) s)
      (hCount a) (hf.integrable a ()) (hf.nonneg a ()) (hf.normalized a ())
      (fun k _ ↦ measurableSet_deletionTorusExclusionBall L (center k) s)
      hv (fun k _ ↦ volume_deletionTorusExclusionBall_le L (center k) hs) hM (hf.upper a ())
  have hMaskMeas : MeasurableSet mask := measurableSet_deletionRetainedFixedAllowed L fixed center s
  have hNorm (a : A) : (∫ x, f' a x) = 1 := deletionNormalizedDensity_integral (hc.trans_le (hMass a).1).ne'
  have hNonneg (a : A) (x : Torus L) : 0 ≤ f' a x :=
    div_nonneg (indicator_nonneg (fun z _ ↦ hf.nonneg a () z) x) (hc.le.trans (hMass a).1)
  have hCap (a : A) (x : Torus L) : f' a x ≤ M / c := by
    have hCap' : mask.indicator (f a) x ≤ M :=
      indicator_le' (fun y _ ↦ hfPoint a y) (fun _ _ ↦ hM) x
    have hPos := hc.trans_le (hMass a).1
    exact (div_le_div_of_nonneg_right hCap' hPos.le).trans (div_le_div_of_nonneg_left hM hc (hMass a).1)
  refine ⟨hMass, ⟨fun a _ ↦ ((hf.measurable a ()).indicator hMaskMeas).div_const _,
    fun a _ ↦ hNorm a, fun a _ ↦ hNonneg a, fun a _ ↦ ae_of_all _ (hCap a)⟩, hCap, ?_, ?_⟩
  · intro a x hx
    apply hSupp a x
    intro h
    exact hx (by simp [f', deletionNormalizedDensity, h])
  · intro a x hx
    have hPos := hc.trans_le (hMass a).1
    change f a x ≤ mask.indicator (f a) x / _
    rw [indicator_of_mem hx, le_div_iff₀ hPos]
    exact mul_le_of_le_one_right (hf.nonneg a () x) (hMass a).2

variable [Fintype A] [DecidableEq A] {m : ℕ} (b : Box) (t : SubperiodRemainderTag b)

local notation "Pos" => Torus b.side
local notation "Left" =>
  CanonicalAvailableAnchors (subperiodSplitRecordedMarkSet b t.frozen t.selection) t.leftAssignment

/-- The route comparison applies to the physical frozen-mask base itself.
Its raw normalized arm factors are the inputs, and its edge target is
already supported on the common frozen and exposed exclusions. -/
theorem deletionCanonicalActualMaskedRouteTilts_totalVariation_le (mark : Fin (m + 1) ↪ A)
    (k : A ↪ Left) (held : {i : Left // i ∉ Set.range k} → Pos)
    (z : SubperiodFrozenMarkExterior b t.frozen)
    (recorded : CanonicalSubperiodRecordedLiveMark b t.frozen t.selection → Pos)
    (fixed : Finset K) (center : K → Pos)
    (anchor : A → Pos) (f : A → Pos → ℝ) (g : Fin m → Pos → ℝ)
    {r s M C η : ℝ} {d dExt : ℕ} (hs : 0 ≤ s) (hsr : s ≤ r) (hM : 0 ≤ M) (hC : 1 ≤ C)
    (hf : DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ f i))
    (hg : DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ g i))
    (hfPoint : ∀ a x, f a x ≤ M)
    (hfSupp : ∀ a x, f a x ≠ 0 → torusDistance b.side (anchor a) x ≤ 6 * r)
    (hgDom : ∀ i x, g i x ≤ C * f (mark i.castSucc) x ∧ g i x ≤ C * f (mark i.succ) x)
    (hgMask : ∀ i x, g i x ≠ 0 → x ∈ deletionRetainedFixedAllowed b.side fixed center s)
    (hCap : ∀ a, (deletionTorusAnchorNeighbors b.side anchor (50 * r) a).card ≤ d)
    (hCount : ∀ a, (fixed.filter fun k ↦ torusDistance b.side (anchor a) (center k) ≤ 7 * r).card ≤ dExt)
    (hη₁ : η < 1) :
    let v := 4 * Real.pi * s ^ 3
    let c := 1 - M * ((dExt : ℝ) * v)
    let M' := M / c
    let ε := M' * (d : ℝ) * v
    let S := deletionOrderedRouteSupport mark
    let μ : Measure Pos := volume
    let μA := Measure.pi (fun _ : A ↦ μ)
    let F := deletionFrozenTorusWeight b.side s fixed center f
    let π := μA.withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity μA F u))
    let R₁ := deletionSectionLikelihood (fun _ : A ↦ μ) S F
      (deletionFrozenTorusWeight b.side s fixed center (deletionRouteChange1 mark f g))
    let R₂ := deletionSectionLikelihood (fun _ : A ↦ μ) S F
      (deletionFrozenTorusWeight b.side s fixed center (deletionRouteChange2 mark f g))
    let P₁ := π.withDensity (fun u ↦ ENNReal.ofReal (R₁ u))
    let P₂ := π.withDensity (fun u ↦ ENNReal.ofReal (R₂ u))
    0 < c → 0 < 1 - M' * (((2 * d : ℕ) : ℝ) * v) →
    M' * v / (1 - M' * (((2 * d : ℕ) : ℝ) * v)) ≤ η →
    IsProbabilityMeasure π →
    ∃ (hP₁ : IsFiniteMeasure P₁) (hP₂ : IsFiniteMeasure P₂),
      SignedMeasure.totalVariation
        (@deletionCanonicalUniformRouteLaw A b t k (mark 0) held z recorded P₁ hP₁ -
          @deletionCanonicalUniformRouteLaw A b t k (mark (Fin.last m)) held z recorded P₂ hP₂)
        Set.univ ≤ ENNReal.ofReal ((1 - ε)⁻¹ - (1 - ε)) := by
  intro v c M' ε S μ μA F π R₁ R₂ P₁ P₂ hc hSmall hη hπ
  let mask := deletionRetainedFixedAllowed b.side fixed center s
  let f' (i : A) := deletionNormalizedDensity μ (mask.indicator (f i))
  obtain ⟨hMass, hf', hPoint', hSupp', hLower'⟩ := deletionTorusFixedMask_normalized_bounds b.side
    anchor fixed center f hs hsr hM hf hfPoint hfSupp hCount hc
  have hDom' (i x) : g i x ≤ C * f' (mark i.castSucc) x ∧ g i x ≤ C * f' (mark i.succ) x := by
    by_cases hx : g i x = 0
    · rw [hx]
      exact ⟨mul_nonneg (zero_le_one.trans hC) (hf'.nonneg _ () x),
        mul_nonneg (zero_le_one.trans hC) (hf'.nonneg _ () x)⟩
    · exact ⟨(hgDom i x).1.trans (mul_le_mul_of_nonneg_left (hLower' _ _ (hgMask i x hx)) (zero_le_one.trans hC)),
        (hgDom i x).2.trans (mul_le_mul_of_nonneg_left (hLower' _ _ (hgMask i x hx)) (zero_le_one.trans hC))⟩
  have hG (i : Fin m) : mask.indicator (g i) = g i := by
    funext x
    by_cases hx : x ∈ mask
    · exact indicator_of_mem hx _
    · have hz : g i x = 0 := by
        by_contra h
        exact hx (hgMask i x h)
      rw [indicator_of_notMem hx, hz]
  have hc₁ : c ≤ 1 := sub_le_self _ (mul_nonneg hM (mul_nonneg (Nat.cast_nonneg _) (by dsimp [v]; positivity)))
  have hMM' : M ≤ M' := (le_div_iff₀ hc).mpr (mul_le_of_le_one_right hM hc₁)
  have hg' : DeletionGibbsUnaryBounds μ M' (fun i (_ : Unit) ↦ g i) :=
    ⟨hg.measurable, hg.normalized, hg.nonneg, fun i a ↦ (hg.upper i a).mono fun x hx ↦ hx.trans hMM'⟩
  let bad := fun x y : Pos ↦ torusDistance b.side x y ≤ s
  let F' := deletionCompleteGibbsWeight bad f'
  let π' := μA.withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity μA F' u))
  let R₁' := deletionSectionLikelihood (fun _ : A ↦ μ) S F'
    (deletionCompleteGibbsWeight bad (deletionRouteChange1 mark f' g))
  let R₂' := deletionSectionLikelihood (fun _ : A ↦ μ) S F'
    (deletionCompleteGibbsWeight bad (deletionRouteChange2 mark f' g))
  obtain ⟨hF, hR₁, hR₂⟩ := deletionRouteMaskedNormalization μ mark bad mask f g
    (fun i ↦ (hc.trans_le (hMass i).1).ne') hG
  have hπeq : π = π' := by
    change μA.withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity μA F u)) = _
    rw [show deletionNormalizedDensity μA F = deletionNormalizedDensity μA F' from hF]
  have hπ' : IsProbabilityMeasure π' := hπeq ▸ hπ
  have hR₁eq : R₁ = R₁' := hR₁
  have hR₂eq : R₂ = R₂' := hR₂
  have h :=
    deletionCanonicalActualRouteTilts_totalVariation_le b t mark k held z recorded anchor f' g
      hs hsr (div_nonneg hM hc.le) hC hf' hg' hPoint' hSupp' hDom' hCap hSmall hη hη₁ hπ'
  change ∃ (hP₁ : IsFiniteMeasure (π'.withDensity (fun u ↦ ENNReal.ofReal (R₁' u))))
    (hP₂ : IsFiniteMeasure (π'.withDensity (fun u ↦ ENNReal.ofReal (R₂' u)))),
    SignedMeasure.totalVariation
      (@deletionCanonicalUniformRouteLaw A b t k (mark 0) held z recorded _ hP₁ -
        @deletionCanonicalUniformRouteLaw A b t k (mark (Fin.last m)) held z recorded _ hP₂)
      Set.univ ≤ ENNReal.ofReal ((1 - ε)⁻¹ - (1 - ε)) at h
  rw [← hπeq, ← hR₁eq, ← hR₂eq] at h
  exact h

end
end BoseEinstein
