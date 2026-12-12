import BoseEinstein.CanonicalDeletionEndpointMeasure
import BoseEinstein.DeletionTransportRetainedUnary

/-! # The allowed fraction of a terminal endpoint region -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Normalizing the terminal region divides the loss from each possible exclusion
by its volume. This applies to the smaller terminal cubes inside the fine cells. -/
theorem deletionTerminalEndpointMeasure_allowed_ge (L : SideLength) {K : Type*}
    (fixed : Finset K) (center : K → Torus L) (anchor : Torus L) {T : Set (Torus L)}
    (hT : (volume : Measure (Torus L)) T ≠ 0) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hSupport : ∀ x ∈ T, torusDistance L anchor x ≤ 6 * r) {d : ℕ}
    (hCount : (fixed.filter fun j ↦ torusDistance L anchor (center j) ≤ 7 * r).card ≤ d) :
    1 - (d : ℝ) * (4 * Real.pi * s ^ 3) / (volume : Measure (Torus L)).real T ≤
      (terminalEndpointMeasure volume T (deletionRetainedFixedAllowed L fixed center s)).toReal := by
  let μ : Measure (Torus L) := volume
  let near := fixed.filter fun j ↦ torusDistance L anchor (center j) ≤ 7 * r
  let allowed := deletionRetainedFixedAllowed L fixed center s
  let blocked := ⋃ j ∈ near, deletionTorusExclusionBall L (center j) s
  have hAllowed : MeasurableSet allowed := measurableSet_deletionRetainedFixedAllowed L fixed center s
  have hCover : T ⊆ (allowed ∩ T) ∪ blocked := by
    intro x hx
    by_cases h : x ∈ allowed
    · exact Or.inl ⟨h, hx⟩
    · right
      by_contra hBlocked
      exact h ((mem_deletionRetainedFixedAllowed_iff_local L fixed center hsr (hSupport x hx)).mpr hBlocked)
  have hB : μ.real blocked ≤ (d : ℝ) * (4 * Real.pi * s ^ 3) := by
    calc
      _ ≤ ∑ j ∈ near, μ.real (deletionTorusExclusionBall L (center j) s) :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ near, 4 * Real.pi * s ^ 3 :=
        Finset.sum_le_sum (fun j _ ↦ volume_deletionTorusExclusionBall_le L (center j) hs)
      _ = (near.card : ℝ) * (4 * Real.pi * s ^ 3) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCount) (by positivity)
  have hVolume : μ.real T ≤ μ.real (allowed ∩ T) + (d : ℝ) * (4 * Real.pi * s ^ 3) :=
    ((measureReal_mono (μ := μ) hCover).trans (measureReal_union_le _ _)).trans (add_le_add le_rfl hB)
  have hPos : 0 < μ.real T := ENNReal.toReal_pos hT (measure_ne_top _ _)
  have hNormalized : (terminalEndpointMeasure μ T allowed).toReal = μ.real (allowed ∩ T) / μ.real T := by
    rw [terminalEndpointMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hAllowed,
      ENNReal.toReal_mul, ENNReal.toReal_inv, measureReal_def, measureReal_def, div_eq_mul_inv, mul_comm]
  change _ ≤ (terminalEndpointMeasure μ T allowed).toReal
  rw [hNormalized, ← div_self hPos.ne', ← sub_div]
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr hVolume) hPos.le

end
end BoseEinstein
