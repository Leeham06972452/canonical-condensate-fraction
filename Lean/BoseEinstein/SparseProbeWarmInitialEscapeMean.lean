import BoseEinstein.SparseProbeInitialRetainedBathMeanAE
import BoseEinstein.SparseProbeWarmBathPrefixDrift

/-! Uniform initial escape summed over locally congested retained anchors. -/

namespace BoseEinstein

open Set MeasureTheory
open scoped ENNReal

noncomputable section

/-- A per-anchor escape bound costs at most the local congestion cap
times the number of cells, even when the anchors depend on the old sample. -/
theorem sparseProbe_initialEscapeMean_le {P Ω I J : Type*} [MeasurableSpace P] [MeasurableSpace Ω]
    [Fintype I] (μ : Measure P) (ν : Measure Ω) (active : P → I → Finset J) (M : ℕ)
    (hM : ∀ p i, (active p i).card ≤ M) (q E : ℝ≥0∞) (escape : P → J → Ω → ℝ≥0∞)
    (hMeas : ∀ p j, Measurable (escape p j))
    (hEscape : ∀ᵐ p ∂μ, ∀ i j, j ∈ active p i → (∫⁻ ω, escape p j ω ∂ν) ≤ E) :
    q * (∫⁻ p, ∫⁻ ω, ∑ i, ∑ j ∈ active p i, escape p j ω ∂ν ∂μ) ≤
      q * (((Fintype.card I : ℝ≥0∞) * ((M : ℝ≥0∞) * E)) * μ univ) := by
  apply mul_le_mul' le_rfl
  refine (lintegral_mono_ae ?_).trans_eq (lintegral_const _)
  filter_upwards [hEscape] with p hAt
  have hEach (i : I) : (∫⁻ ω, ∑ j ∈ active p i, escape p j ω ∂ν) ≤ (M : ℝ≥0∞) * E := by
    rw [lintegral_finsetSum _ (fun j _ ↦ hMeas p j)]
    calc
      _ ≤ ∑ _j ∈ active p i, E := Finset.sum_le_sum fun j hj ↦ hAt i j hj
      _ = ((active p i).card : ℝ≥0∞) * E := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul' (by exact_mod_cast hM p i) le_rfl
  rw [lintegral_finsetSum _ (fun i _ ↦ Finset.measurable_sum _ (fun j _ ↦ hMeas p j))]
  calc
    _ ≤ ∑ _i : I, (M : ℝ≥0∞) * E := Finset.sum_le_sum fun i _ ↦ hEach i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end
end BoseEinstein
