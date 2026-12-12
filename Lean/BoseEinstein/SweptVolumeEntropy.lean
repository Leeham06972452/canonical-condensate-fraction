import BoseEinstein.SweptNeighborhood
import BoseEinstein.FreePathCoverEntropy

/-!
# Expected swept volume under a finite-entropy increment law

The geometry transfers the covering-count estimate to the expected
volume swept by the interaction neighborhood on a periodic cube.
-/

namespace BoseEinstein

open MeasureTheory InformationTheory
open scoped ENNReal

noncomputable section

theorem exists_lintegral_sweptTorusNeighborhood_le_of_klDiv_ne_top :
    ∃ C : ℝ, 0 < C ∧ ∀ {t R : ℝ} (_ht : 0 < t) (_hR : 0 < R)
      (L : SideLength) (X : Torus L) (μ : Measure HalfIncrementPath) [IsProbabilityMeasure μ],
      klDiv μ (freeHalfIncrementLaw t) ≠ ∞ →
        (∫⁻ w, volume (sweptTorusNeighborhood L R X w) ∂μ) ≤
          ENNReal.ofReal (C * (R^3 * (1 + (klDiv μ (freeHalfIncrementLaw t)).toReal) + t*R)) := by
  obtain ⟨D, hD, hCover⟩ := exists_lintegral_pathCoverCount_le_of_klDiv_ne_top
  let C := 64*(D+2)
  refine ⟨C, by dsimp only [C]; positivity, fun {t R} ht hR L X μ _ hKL ↦ ?_⟩
  let K := (klDiv μ (freeHalfIncrementLaw t)).toReal
  let J := pathCoverCount R hR
  have hJ : Measurable (fun ω ↦ ENNReal.ofReal (J ω : ℝ)) :=
    (measurable_of_countable (fun n : ℕ ↦ ENNReal.ofReal (n : ℝ))).comp (measurable_pathCoverCount hR)
  have hs (w : HalfIncrementPath) : volume (sweptTorusNeighborhood L R X w) ≤
      ENNReal.ofReal ((4*R)^3) * ENNReal.ofReal (J w : ℝ) := by
    rw [ENNReal.ofReal_natCast]
    exact volume_sweptTorusNeighborhood_le L hR X w
  have he : (4*R)^3 * (2*K + D*(1 + t/R^2)) = 64*(2*R^3*K + D*(R^3 + t*R)) := by
    field_simp [hR.ne']
    ring
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal ((4*R)^3) * ENNReal.ofReal (J w : ℝ) ∂μ := lintegral_mono hs
    _ = ENNReal.ofReal ((4*R)^3) * ∫⁻ w, ENNReal.ofReal (J w : ℝ) ∂μ := lintegral_const_mul _ hJ
    _ ≤ ENNReal.ofReal ((4*R)^3) * ENNReal.ofReal (2*K + D*(1 + t/R^2)) :=
      mul_le_mul_right (hCover ht hR μ hKL) _
    _ = ENNReal.ofReal (64*(2*R^3*K + D*(R^3 + t*R))) := by
      rw [← ENNReal.ofReal_mul (by positivity), he]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      change 64*(2*R^3*K + D*(R^3 + t*R)) ≤ 64*(D+2)*(R^3*(1+K) + t*R)
      have h := (show 0 ≤ 64*(2*R^3 + 2*t*R + D*(R^3*K)) by positivity)
      nlinarith only [h]

end
end BoseEinstein
