import BoseEinstein.DeletionTransportCanonicalCenteredError

/-! # Projecting the accepted likelihood and its individual draws -/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal Classical

noncomputable section

private theorem deletionWithDensityVec_averaged {X E : Type*} [MeasurableSpace X]
    (π : Measure X) (s : Finset E) (w : E → ℝ) (R : E → X → ℝ)
    (hR : ∀ e ∈ s, Integrable (R e) π) :
    π.withDensityᵥ (averagedDeletionLikelihood s w R) = ∑ e ∈ s, w e • π.withDensityᵥ (R e) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [show averagedDeletionLikelihood ∅ w R = 0 from funext (by simp [averagedDeletionLikelihood])]
    exact withDensityᵥ_zero
  | @insert e s he ih =>
    have hInt : Integrable (R e) π := hR e (Finset.mem_insert_self ..)
    have hRest : ∀ d ∈ s, Integrable (R d) π := fun d hd ↦ hR d (Finset.mem_insert_of_mem hd)
    have hMix : Integrable (averagedDeletionLikelihood s w R) π :=
      integrable_finsetSum _ fun d hd ↦ (hRest d hd).const_mul _
    have hEq : averagedDeletionLikelihood (insert e s) w R =
        (w e • R e) + averagedDeletionLikelihood s w R := by
      funext u
      simp [averagedDeletionLikelihood, Finset.sum_insert he]
    have hScale : Integrable (w e • R e) π := hInt.const_mul _
    rw [hEq, withDensityᵥ_add hScale hMix, withDensityᵥ_smul (R e) (w e),
      Finset.sum_insert he, ih hRest]

variable {A E : Type*} (b : Box) (t : SubperiodRemainderTag b)

local notation "Pos" => Torus b.side
local notation "D" => subperiodSplitRecordedMarkSet b t.frozen t.selection
local notation "Free" => CanonicalFreeMarks D
local notation "Left" => CanonicalAvailableAnchors D t.leftAssignment
local notation "root" => canonicalSubperiodFreeRoot b t
local notation "Names[" i "]" => ({a : Free // a ≠ root} ≃ {a : Left // a ≠ i})

/-- For a fixed distinguished endpoint, the canonical deletion readout
of the accepted averaged likelihood is exactly the average of the
canonical deletion readouts of all individual tilted laws. -/
theorem deletionCanonicalUniformRouteLaw_averagedLikelihood_eq_sum
    (k : A ↪ Left) (a₀ : A) (held : {j : Left // j ∉ Set.range k} → Pos)
    (z : SubperiodFrozenMarkExterior b t.frozen)
    (fixed : CanonicalSubperiodRecordedLiveMark b t.frozen t.selection → Pos)
    (π : Measure (A → Pos)) (s : Finset E) (w : E → ℝ) (R : E → (A → Pos) → ℝ)
    (hw : ∀ e ∈ s, 0 ≤ w e) (hR : ∀ e, Integrable (R e) π) (hNonneg : ∀ e, 0 ≤ᵐ[π] R e) :
    let Q (e : E) := π.withDensity (fun u ↦ ENNReal.ofReal (R e u))
    let Rmix := averagedDeletionLikelihood s w R
    let P := π.withDensity (fun u ↦ ENNReal.ofReal (Rmix u))
    let hQ (e : E) : IsFiniteMeasure (Q e) := isFiniteMeasure_withDensity_ofReal (hR e).2
    let hP : IsFiniteMeasure P :=
      isFiniteMeasure_withDensity_ofReal (integrable_finsetSum _ fun e _ ↦ (hR e).const_mul _).2
    @deletionCanonicalUniformRouteLaw A b t k a₀ held z fixed P hP =
      ∑ e ∈ s, w e • @deletionCanonicalUniformRouteLaw A b t k a₀ held z fixed (Q e) (hQ e) := by
  intro Q Rmix P hQ hP
  let φ := deletionCanonicalNamedRouteReadout b t k a₀ held z fixed
  let c := (Fintype.card Names[k a₀] : ℝ)⁻¹
  have hMap (P : Measure (A → Pos)) [IsFiniteMeasure P] (n : Names[k a₀]) :
      (P.map (φ n)).toSignedMeasure = P.toSignedMeasure.map (φ n) :=
    deletion_toSignedMeasure_map (measurable_deletionCanonicalNamedRouteReadout b t k a₀ held z fixed n)
  have hMixInt : Integrable Rmix π := integrable_finsetSum _ fun e _ ↦ (hR e).const_mul _
  have hMixNonneg : 0 ≤ᵐ[π] Rmix := by
    filter_upwards [(Filter.eventually_all_finset s).mpr fun e _ ↦ hNonneg e] with u hu
    exact Finset.sum_nonneg fun e he ↦ mul_nonneg (hw e he) (hu e he)
  have hPvec : P.toSignedMeasure = ∑ e ∈ s, w e • π.withDensityᵥ (R e) :=
    (deletion_withDensity_toSignedMeasure hMixInt hMixNonneg).trans
      (deletionWithDensityVec_averaged π s w R (fun e _ ↦ hR e))
  have hQvec (e : E) : (Q e).toSignedMeasure = π.withDensityᵥ (R e) :=
    deletion_withDensity_toSignedMeasure (hR e) (hNonneg e)
  change c • (∑ n, (P.map (φ n)).toSignedMeasure) =
    ∑ e ∈ s, w e • (c • ∑ n, ((Q e).map (φ n)).toSignedMeasure)
  simp only [hMap, hPvec, hQvec]
  have hLin (n : Names[k a₀]) :
      (∑ e ∈ s, w e • π.withDensityᵥ (R e)).map (φ n) =
        ∑ e ∈ s, w e • (π.withDensityᵥ (R e)).map (φ n) := by
    change VectorMeasure.mapₗ (R := ℝ) (φ n) _ = _
    simp only [map_sum, map_smul, VectorMeasure.mapₗ_apply]
  simp only [hLin, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm c (w e) _

/-- The centered moment of the accepted likelihood bounds the difference
between the original canonical deletion and the mean of the actual
projected tilted draws. -/
theorem deletionCanonicalUniformRouteLaw_averagedLikelihood_centeredError_le
    (k : A ↪ Left) (a₀ : A) (held : {j : Left // j ∉ Set.range k} → Pos)
    (z : SubperiodFrozenMarkExterior b t.frozen)
    (fixed : CanonicalSubperiodRecordedLiveMark b t.frozen t.selection → Pos)
    (π : Measure (A → Pos)) [IsProbabilityMeasure π] (s : Finset E)
    (w : E → ℝ) (R : E → (A → Pos) → ℝ)
    (hw : ∀ e ∈ s, 0 ≤ w e) (hR : ∀ e, Integrable (R e) π) (hNonneg : ∀ e, 0 ≤ᵐ[π] R e)
    {C : ℝ} (hSq : Integrable (fun u ↦ (averagedDeletionLikelihood s w R u - 1) ^ 2) π)
    (hBound : (∫ u, (averagedDeletionLikelihood s w R u - 1) ^ 2 ∂π) ≤ C) :
    let Q (e : E) := π.withDensity (fun u ↦ ENNReal.ofReal (R e u))
    let hQ (e : E) : IsFiniteMeasure (Q e) := isFiniteMeasure_withDensity_ofReal (hR e).2
    let S := ∑ e ∈ s, w e • @deletionCanonicalUniformRouteLaw A b t k a₀ held z fixed (Q e) (hQ e)
    let B := deletionCanonicalUniformRouteLaw b t k a₀ held z fixed π
    (S - B).totalVariation Set.univ ≤ ENNReal.ofReal (Real.sqrt C) := by
  intro Q hQ S B
  let Rmix := averagedDeletionLikelihood s w R
  have hInt : Integrable Rmix π := integrable_finsetSum _ fun e _ ↦ (hR e).const_mul _
  have hNonnegMix : 0 ≤ᵐ[π] Rmix := by
    filter_upwards [(Filter.eventually_all_finset s).mpr fun e _ ↦ hNonneg e] with u hu
    exact Finset.sum_nonneg fun e he ↦ mul_nonneg (hw e he) (hu e he)
  obtain ⟨hP, hTV⟩ := deletionCanonicalUniformRouteLaw_centeredError_le b t k a₀ held z fixed π
    hInt hNonnegMix hSq hBound
  rw [show @deletionCanonicalUniformRouteLaw A b t k a₀ held z fixed
      (π.withDensity (fun u ↦ ENNReal.ofReal (Rmix u))) hP = S from
    deletionCanonicalUniformRouteLaw_averagedLikelihood_eq_sum b t k a₀ held z fixed π s w R hw hR hNonneg]
    at hTV
  exact hTV

end
end BoseEinstein
