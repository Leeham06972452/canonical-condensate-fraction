import BoseEinstein.DeletionTransportCanonicalRouteComparison

/-! # The accepted likelihood error after exact canonical deletion -/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {A : Type*} (b : Box) (t : SubperiodRemainderTag b)

local notation "Pos" => Torus b.side
local notation "D" => subperiodSplitRecordedMarkSet b t.frozen t.selection
local notation "Free" => CanonicalFreeMarks D
local notation "Left" => CanonicalAvailableAnchors D t.leftAssignment
local notation "root" => canonicalSubperiodFreeRoot b t
local notation "Names[" i "]" => ({a : Free // a ≠ root} ≃ {a : Left // a ≠ i})

/-- The centered second moment of one accepted likelihood bounds its error
after deleting the distinguished pair and assigning the actual surviving
canonical names. -/
theorem deletionCanonicalUniformRouteLaw_centeredError_le
    (k : A ↪ Left) (a₀ : A) (held : {j : Left // j ∉ Set.range k} → Pos)
    (z : SubperiodFrozenMarkExterior b t.frozen)
    (fixed : CanonicalSubperiodRecordedLiveMark b t.frozen t.selection → Pos)
    (π : Measure (A → Pos)) [IsProbabilityMeasure π] {R : (A → Pos) → ℝ} {C : ℝ}
    (hR : Integrable R π) (hR₀ : 0 ≤ᵐ[π] R)
    (hSq : Integrable (fun u ↦ (R u - 1) ^ 2) π)
    (hBound : (∫ u, (R u - 1) ^ 2 ∂π) ≤ C) :
    let tilt := π.withDensity (fun u ↦ ENNReal.ofReal (R u))
    ∃ hFin : IsFiniteMeasure tilt,
      SignedMeasure.totalVariation
        (@deletionCanonicalUniformRouteLaw A b t k a₀ held z fixed tilt hFin -
          deletionCanonicalUniformRouteLaw b t k a₀ held z fixed π) Set.univ ≤
        ENNReal.ofReal (Real.sqrt C) := by
  intro tilt
  have hFin : IsFiniteMeasure tilt := isFiniteMeasure_withDensity_ofReal hR.2
  refine ⟨hFin, ?_⟩
  let φ := deletionCanonicalNamedRouteReadout b t k a₀ held z fixed
  let n := Fintype.card Names[k a₀]
  let w : ℝ := (n : ℝ)⁻¹
  have hBase : π.withDensityᵥ (fun _ ↦ (1 : ℝ)) = π.toSignedMeasure := by
    rw [← deletion_withDensity_toSignedMeasure (integrable_const _)
      (Filter.Eventually.of_forall fun _ ↦ zero_le_one)]
    simp only [ENNReal.ofReal_one]
    congr 1
    exact withDensity_one
  have hTilt : tilt.toSignedMeasure = π.withDensityᵥ R :=
    deletion_withDensity_toSignedMeasure hR hR₀
  have hLift (i : Names[k a₀]) : Measurable (φ i) :=
    measurable_deletionCanonicalNamedRouteReadout b t k a₀ held z fixed i
  have hMap (P : Measure (A → Pos)) [IsFiniteMeasure P] (i : Names[k a₀]) :
      (P.map (φ i)).toSignedMeasure = P.toSignedMeasure.map (φ i) :=
    deletion_toSignedMeasure_map (hLift i)
  have hOne : ∑ _i : Names[k a₀], w ≤ 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (n : ℝ) * (n : ℝ)⁻¹ ≤ 1
    by_cases hn : n = 0
    · simp [hn]
    · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)]
  change SignedMeasure.totalVariation
    (w • (∑ i, (tilt.map (φ i)).toSignedMeasure) - w • (∑ i, (π.map (φ i)).toSignedMeasure))
      Set.univ ≤ _
  simp only [hMap, hTilt, ← hBase, Finset.smul_sum]
  exact deletionCenteredMixture_projectedTotalVariation_le Finset.univ (fun _ ↦ w) φ
    (fun i _ ↦ hLift i) (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) hOne hR hSq hBound

/-- Once the two accepted likelihood errors have been projected onto the
canonical remainder, the same accepted draw weights mix both sets of
tilts. The triangle inequality gives the bound for the original
projected deletion laws. -/
theorem canonicalAcceptedDeletion_totalVariation_le
    {E : Type*} (draws : Finset E) (w : E → ℝ) (P Q : SignedMeasure (SubperiodRemainder b))
    (T₁ T₂ : E → SignedMeasure (SubperiodRemainder b)) {ε₁ ε₂ δ : ℝ≥0∞}
    (hw : ∀ d ∈ draws, 0 ≤ w d) (hMass : ∑ d ∈ draws, w d ≤ 1)
    (hFirst : (P - ∑ d ∈ draws, w d • T₁ d).totalVariation Set.univ ≤ ε₁)
    (hLast : ((∑ d ∈ draws, w d • T₂ d) - Q).totalVariation Set.univ ≤ ε₂)
    (hTilt : ∀ d ∈ draws, (T₁ d - T₂ d).totalVariation Set.univ ≤ δ) :
    (P - Q).totalVariation Set.univ ≤ ε₁ + δ + ε₂ :=
  deletionAcceptedMixtures_totalVariation_le draws w P Q T₁ T₂ hw hMass hFirst hLast hTilt

end
end BoseEinstein
