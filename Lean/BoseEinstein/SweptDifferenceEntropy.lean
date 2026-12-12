import BoseEinstein.FreeHalfIncrementDifference
import BoseEinstein.SweptVolumeEntropy
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Swept volume for an independent pair of increments

Entropy for the product of the two actual laws bounds entropy of their
difference. The free reference of that difference has twice the duration
in the diffusion scale, giving the estimate for contact with the bath.
-/

namespace BoseEinstein

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

theorem klDiv_prod_le_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) (ρ η : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsProbabilityMeasure η] :
    klDiv (μ.prod ρ) (ν.prod η) ≤ klDiv μ ν + klDiv ρ η := by
  have h := klDiv_compProd_eq_add μ ν (Kernel.const α ρ) (Kernel.const α η)
  simp only [Measure.compProd_const] at h
  have h₂ := klDiv_compProd_left (μ := ρ) (ν := η) (κ := Kernel.const β μ)
  simp only [Measure.compProd_const] at h₂
  have hS := klDiv_map_le (ρ.prod μ) (η.prod μ) measurable_swap
  rw [(Measure.measurePreserving_swap (μ := ρ) (ν := μ)).map_eq,
    (Measure.measurePreserving_swap (μ := η) (ν := μ)).map_eq, h₂] at hS
  rw [h]
  exact add_le_add_right hS _

theorem klDiv_map_prod_sub_le (μ ν : Measure HalfIncrementPath) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t) :
    klDiv ((μ.prod ν).map (fun p : HalfIncrementPath × HalfIncrementPath ↦ p.1 - p.2))
        (freeHalfIncrementLaw (2*t)) ≤
      klDiv μ (freeHalfIncrementLaw t) + klDiv ν (freeHalfIncrementLaw t) := by
  let ref := freeHalfIncrementLaw t
  have hM : Measurable (fun p : HalfIncrementPath × HalfIncrementPath ↦ p.1 - p.2) :=
    measurable_fst.sub measurable_snd
  have h := klDiv_map_le (μ.prod ν) (ref.prod ref) hM
  change klDiv _ (((freeHalfIncrementLaw t).prod (freeHalfIncrementLaw t)).map _) ≤ _ at h
  rw [freeHalfIncrementLaw_prod_map_sub ht] at h
  exact h.trans (klDiv_prod_le_add μ ref ν ref)

/-- Finite marginal entropies control the expected swept neighborhood of
the difference of the independently drawn increments. -/
theorem exists_lintegral_sweptTorusNeighborhood_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {t R : ℝ} (_ht : 0 < t) (_hR : 0 < R)
      (L : SideLength) (X : Torus L) (μ ν : Measure HalfIncrementPath)
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      klDiv μ (freeHalfIncrementLaw t) ≠ ∞ → klDiv ν (freeHalfIncrementLaw t) ≠ ∞ →
        (∫⁻ p : HalfIncrementPath × HalfIncrementPath,
          volume (sweptTorusNeighborhood L R X (p.1 - p.2)) ∂μ.prod ν) ≤
          ENNReal.ofReal (C * (R^3 * (1 + (klDiv μ (freeHalfIncrementLaw t)).toReal +
            (klDiv ν (freeHalfIncrementLaw t)).toReal) + 2*t*R)) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_sweptTorusNeighborhood_le_of_klDiv_ne_top
  refine ⟨C, hC, fun {t R} ht hR L X μ ν _ _ hμ hν ↦ ?_⟩
  let D (p : HalfIncrementPath × HalfIncrementPath) := p.1 - p.2
  let P := (μ.prod ν).map D
  have hD : Measurable D := measurable_fst.sub measurable_snd
  let _ : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).mpr inferInstance
  have hKL := klDiv_map_prod_sub_le μ ν ht.le
  have hTop := ENNReal.add_ne_top.mpr ⟨hμ, hν⟩
  have hFinite := ne_top_of_le_ne_top hTop hKL
  have hK := ENNReal.toReal_mono hTop hKL
  rw [ENNReal.toReal_add hμ hν] at hK
  calc
    _ = ∫⁻ w, volume (sweptTorusNeighborhood L R X w) ∂P :=
      (lintegral_map (measurable_volume_sweptTorusNeighborhood L R X) hD).symm
    _ ≤ ENNReal.ofReal (C * (R^3 * (1 + (klDiv P (freeHalfIncrementLaw (2*t))).toReal) + (2*t)*R)) :=
      h (by positivity) hR L X P hFinite
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hR.le 3)
      change (klDiv P (freeHalfIncrementLaw (2*t))).toReal ≤ _ at hK
      linarith only [hK]

end
end BoseEinstein
