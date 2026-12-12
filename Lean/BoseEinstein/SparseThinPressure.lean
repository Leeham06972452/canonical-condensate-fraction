import BoseEinstein.SparseFieldTiltedStationarity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination

/-! Attractive sparse-field pressure and the weighted energy absorption. -/

namespace BoseEinstein

open MeasureTheory
open private neg_mul_log_le_exp_neg_one from BoseEinstein.SparseFieldWeightedSector

noncomputable section

/-- The largest weighted field work over the actual finite canonical sectors. -/
def staticFieldMaxWeightedWork (b : Box) (v : Interaction) (T : Temperature)
    (f : Torus b.side → ℝ) (s μ : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (b.particles + 1) ↦
    staticFieldSectorWeight b v T f s μ j *
      (s * canonicalStaticFieldTiltedOccupation (b.withParticles j) v T f s))

theorem staticFieldWeightedWork_le_max (b : Box) (v : Interaction) (T : Temperature)
    (f : Torus b.side → ℝ) (s μ : ℝ) (j : Fin (b.particles + 1)) :
    staticFieldSectorWeight b v T f s μ j *
      (s * canonicalStaticFieldTiltedOccupation (b.withParticles j) v T f s) ≤
        staticFieldMaxWeightedWork b v T f s μ :=
  Finset.le_sup' (fun k : Fin (b.particles + 1) ↦ staticFieldSectorWeight b v T f s μ k *
    (s * canonicalStaticFieldTiltedOccupation (b.withParticles k) v T f s)) (Finset.mem_univ j)

section Attractive

variable (b : Box) (v : Interaction) (T : Temperature) {f : Torus b.side → ℝ}
  (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (hf₀ : ∀ x, 0 ≤ f x)
  {s : ℝ} (hs : 0 ≤ s) (μ : ℝ) (hZ : 0 < interactionPartitionFunction b v T)

include hf hC hf₀ hs hZ in
/-- The attractive field has nonnegative maximal pressure by testing its
reference sector in the unperturbed law. -/
theorem staticFieldMaxSectorRatio_attractive_log_nonneg :
    0 ≤ T.val * Real.log (staticFieldMaxSectorRatio b v T f s μ) := by
  have h := neg_log_staticFieldMaxSectorRatio_le_reference b v T hf hC s μ hZ
  have hMean : 0 ≤ ∫ p, canonicalStaticFieldOccupation b T f p ∂canonicalLoopMeasure b v T :=
    integral_nonneg (canonicalStaticFieldOccupation_nonneg b T hf₀)
  have hWork := mul_nonneg hs hMean
  linarith only [h, hWork]

include hf hC hf₀ hs hZ in
theorem staticFieldMaxWeightedWork_nonneg : 0 ≤ staticFieldMaxWeightedWork b v T f s μ := by
  let j := Fin.last b.particles
  have hq := (staticFieldSectorWeight_nonneg_le_one b v T hf hC s μ j hZ).1
  have hM : 0 ≤ canonicalStaticFieldTiltedOccupation (b.withParticles j) v T f s :=
    integral_nonneg (canonicalStaticFieldOccupation_nonneg (b.withParticles j) T hf₀)
  exact (mul_nonneg hq (mul_nonneg hs hM)).trans (staticFieldWeightedWork_le_max b v T f s μ j)

include hf hC hf₀ hs hZ in
/-- The maximum weighted work and the entropy term `T/e` control the
attractive-field weighted excess in every sector. -/
theorem staticFieldSectorWeight_mul_excess_le_attractive (j : Fin (b.particles + 1)) :
    staticFieldSectorWeight b v T f s μ j * staticFieldSectorExcess b v T f s μ j ≤
      staticFieldMaxWeightedWork b v T f s μ + T.val * Real.exp (-1) := by
  let Q := staticFieldMaxSectorRatio b v T f s μ
  let q := staticFieldSectorWeight b v T f s μ j
  let M := staticFieldMaxWeightedWork b v T f s μ
  by_cases hZj : 0 < interactionPartitionFunction (b.withParticles j) v T
  swap
  · rw [staticFieldSectorWeight,
      staticFieldSectorRatio_eq_zero_of_partition_nonpos b v T f s μ j (le_of_not_gt hZj), zero_div, zero_mul]
    exact add_nonneg (staticFieldMaxWeightedWork_nonneg b v T hf hC hf₀ hs μ hZ)
      (mul_nonneg T.property.le (Real.exp_pos _).le)
  have hQ := staticFieldMaxSectorRatio_pos b v T hf hC s μ hZ
  have hq := (staticFieldSectorWeight_pos_le_one b v T hf hC s μ j hZ hZj).1
  have hLog := staticFieldMaxSectorRatio_attractive_log_nonneg b v T hf hC hf₀ hs μ hZ
  have hTerm : q * (-T.val * Real.log Q) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos hq.le
    linarith only [hLog]
  have hEntropy := mul_le_mul_of_nonneg_left (neg_mul_log_le_exp_neg_one hq.le) T.property.le
  have hWork := staticFieldWeightedWork_le_max b v T f s μ j
  rw [staticFieldSectorExcess_eq_log b v T hf hC s μ j hZ hZj, Real.log_mul hQ.ne' hq.ne']
  change q * (-T.val * (Real.log Q + Real.log q) +
    s * canonicalStaticFieldTiltedOccupation (b.withParticles j) v T f s) ≤ M + T.val * Real.exp (-1)
  linarith only [hTerm, hEntropy, hWork]

include hf hC hZ in
/-- At the actual maximizing sector, the support line bounds its pressure
by the maximum weighted work. -/
theorem staticFieldMaxSectorRatio_log_le_maxWeightedWork
    (hSupport : ∀ j : Fin (b.particles + 1), 0 < interactionPartitionFunction (b.withParticles j) v T →
      canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤ canonicalFreeEnergy (b.withParticles j) v T) :
    T.val * Real.log (staticFieldMaxSectorRatio b v T f s μ) ≤ staticFieldMaxWeightedWork b v T f s μ := by
  obtain ⟨j, hj⟩ := exists_staticFieldActiveSector b v T f s μ
  have hZj := interactionPartitionFunction_pos_of_staticFieldSectorRatio_pos b v T s μ j
    (hj ▸ staticFieldMaxSectorRatio_pos b v T hf hC s μ hZ)
  have hWork := staticFieldWeightedWork_le_max b v T f s μ j
  rw [staticFieldSectorWeight_eq_one_of_active b v T hf hC s μ j hZ hj, one_mul] at hWork
  exact staticFieldMaxPressure_le b v T hf hC s μ j hZ hZj hj (hSupport j hZj) hWork

include hf hC hf₀ hs hZ in
/-- A uniform weighted excess bound closes the actual canonical pressure
cap at the manuscript's `n r` scale. -/
theorem staticFieldMaxSectorRatio_attractive_log_le_of_smoothing
    {n r K ν A ε : ℝ} (hr : 0 < r) (hrK : r ≤ K) (hν : ν ≤ 1)
    (hA : 0 ≤ A) (hε : 0 ≤ ε) (hTemp : T.val * Real.exp (-1) ≤ n * r)
    (hSmall : A * ε * (r / K) ^ (1 - ν) ≤ 1 / 2)
    (hSupport : ∀ j : Fin (b.particles + 1), 0 < interactionPartitionFunction (b.withParticles j) v T →
      canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤ canonicalFreeEnergy (b.withParticles j) v T)
    (hSmooth : ∀ E : ℝ, (∀ j : Fin (b.particles + 1),
      staticFieldSectorWeight b v T f s μ j * staticFieldSectorExcess b v T f s μ j ≤ E) →
      ∀ j : Fin (b.particles + 1), staticFieldSectorWeight b v T f s μ j *
        (s * canonicalStaticFieldTiltedOccupation (b.withParticles j) v T f s) ≤
          A * ε * (n * r + (r / K) ^ (1 - ν) * E)) :
    T.val * Real.log (staticFieldMaxSectorRatio b v T f s μ) ≤ ε / r ^ 2 * (4 * A * n * r ^ 3) := by
  let M := staticFieldMaxWeightedWork b v T f s μ
  let d := (r / K) ^ (1 - ν)
  let t := T.val * Real.exp (-1)
  have hM₀ : 0 ≤ M := staticFieldMaxWeightedWork_nonneg b v T hf hC hf₀ hs μ hZ
  have hP := staticFieldMaxSectorRatio_log_le_maxWeightedWork (s := s) b v T hf hC μ hZ hSupport
  have hMass : M ≤ A * ε * (n * r + d * (M + t)) := by
    unfold M staticFieldMaxWeightedWork
    apply Finset.sup'_le
    intro j _
    exact hSmooth (M + t) (staticFieldSectorWeight_mul_excess_le_attractive b v T hf hC hf₀ hs μ hZ) j
  have hK := hr.trans_le hrK
  have hd : d ≤ 1 := by
    simpa only [d, Real.one_rpow] using Real.rpow_le_rpow (div_nonneg hr.le hK.le)
      ((div_le_one hK).mpr hrK) (sub_nonneg.mpr hν)
  have hT₀ : 0 ≤ t := mul_nonneg T.property.le (Real.exp_nonneg _)
  have ht₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (mul_nonneg hA hε)) hT₀
  have ht₂ := mul_le_mul_of_nonneg_left hTemp (mul_nonneg hA hε)
  have hM₁ := mul_le_mul_of_nonneg_right hSmall hM₀
  have hBound : M ≤ 4 * A * ε * (n * r) := by
    change A * ε * d * M ≤ (1 / 2) * M at hM₁
    change A * ε * t ≤ A * ε * (n * r) at ht₂
    linear_combination 2 * hMass + 2 * hM₁ + 2 * ht₁ + 2 * ht₂
  refine hP.trans (hBound.trans_eq ?_)
  field_simp [hr.ne']

end Attractive

end
end BoseEinstein
