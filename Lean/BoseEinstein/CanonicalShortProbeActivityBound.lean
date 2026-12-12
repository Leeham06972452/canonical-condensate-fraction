import BoseEinstein.CanonicalShortProbeProfileBound
import BoseEinstein.HardSpherePartitionRatioLower

/-! Short-cycle occupation moments in terms of free activities and the canonical deletion ratio. -/

namespace BoseEinstein

open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The canonical profile is zero when it would remove more particles
than the closed sample contains. -/
theorem canonicalShortCycleProfileWeight_eq_zero_of_particles_lt (b : Box) (T : Temperature)
    (D : Set (Torus b.side)) (Q : ℕ) (field : ℝ)
    (q : Fin Q → Fin (Fintype.card (Finset (Fin b.particles)) + 1))
    (hq : b.particles < canonicalShortCycleProfileSize q) (p : CanonicalLoopSample b) :
    canonicalShortCycleProfileWeight b T D Q field q p = 0 := by
  unfold canonicalShortCycleProfileWeight
  apply Finset.sum_eq_zero
  intro S hS
  obtain ⟨hS₀, rfl⟩ := Finset.mem_filter.mp hS
  have h := canonicalShortCycleUnion_card_eq_profileSize p.1 (Finset.mem_powerset.mp hS₀)
  have hCard := (Finset.card_le_univ (S.biUnion id)).trans_eq (Fintype.card_fin b.particles)
  omega

/-- A per-particle canonical deletion ratio can be absorbed into the
activity of each removed cycle, with the exact cycle length in the exponent. -/
theorem mgf_canonicalShortCycleProbeCount_le_of_freeProfileActivity (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (Q : ℕ) {field : ℝ} (hfield : 0 ≤ field)
    (gain : ℝ≥0∞) (hGain : gain ≠ ∞)
    (hRatio : ∀ k ≤ b.particles,
      ENNReal.ofReal (interactionPartitionFunction (b.withParticles (b.particles - k)) v T) /
        ENNReal.ofReal (interactionPartitionFunction b v T) ≤ gain ^ k)
    (activity : Fin Q → ℝ≥0∞) (hFinite : ∀ j, activity j ≠ ∞)
    (hFree : ∀ q : Fin Q → Fin (Fintype.card (Finset (Fin b.particles)) + 1),
      let k := canonicalShortCycleProfileSize q
      let B := b.withParticles k
      k ≤ b.particles →
      (∑ κ : Equiv.Perm (Fin k), ∫⁻ p, canonicalShortProbeFreeProfileTest B T D Q field
        (fun j ↦ (q j).val) κ p ∂freePermutationLoopMeasure B (T.val⁻¹ / 2) κ) / (k.factorial : ℝ≥0∞) ≤
      ∏ j, activity j ^ (q j).val / ((q j).val.factorial : ℝ≥0∞)) :
    mgf (canonicalShortCycleProbeCount b T D Q) (canonicalLoopMeasure b v T) field ≤
      Real.exp (∑ j, (gain ^ (j.val + 1) * activity j).toReal) := by
  let A (j : Fin Q) := gain ^ (j.val + 1) * activity j
  apply mgf_canonicalShortCycleProbeCount_le_of_profileActivity b v T hZ hD Q hfield A
    (fun j ↦ ENNReal.mul_ne_top (ENNReal.pow_ne_top hGain) (hFinite j))
  intro q
  let k := canonicalShortCycleProfileSize q
  by_cases hk : k ≤ b.particles
  swap
  · simp_rw [canonicalShortCycleProfileWeight_eq_zero_of_particles_lt b T D Q field q (lt_of_not_ge hk), lintegral_zero]
    exact zero_le
  have h := lintegral_canonicalShortCycleProfileWeight_le_freeProfile b v T hZ hD Q field q hk
  refine h.trans ((mul_le_mul' (hRatio k hk) (hFree q hk)).trans_eq ?_)
  unfold k canonicalShortCycleProfileSize
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  simp only [A, mul_pow, pow_mul, div_eq_mul_inv, mul_assoc]

/-- Uniform dilute hard-sphere version of the true canonical occupation
moment with its normalized partition cost already absorbed. -/
theorem exists_uniform_hardSphere_shortProbeActivityBound (a : {a : ℝ // 0 < a})
    (T : Temperature) {density : ℝ} (hDensity : 0 < density) (hDilute : 8 * density * (20 * a.val) ^ 3 ≤ 1) :
    ∃ gain : ℝ≥0∞, gain ≠ ∞ ∧ ∀ (b : Box), 20 * a.val ≤ b.side.val →
      (b.particles : ℝ) ≤ density * b.volume →
      ∀ {D : Set (Torus b.side)}, MeasurableSet D → ∀ (Q : ℕ) {field : ℝ}, 0 ≤ field →
      ∀ activity : Fin Q → ℝ≥0∞, (∀ j, activity j ≠ ∞) →
      (∀ q : Fin Q → Fin (Fintype.card (Finset (Fin b.particles)) + 1),
        let k := canonicalShortCycleProfileSize q
        let B := b.withParticles k
        k ≤ b.particles →
        (∑ κ : Equiv.Perm (Fin k), ∫⁻ p, canonicalShortProbeFreeProfileTest B T D Q field
          (fun j ↦ (q j).val) κ p ∂freePermutationLoopMeasure B (T.val⁻¹ / 2) κ) / (k.factorial : ℝ≥0∞) ≤
        ∏ j, activity j ^ (q j).val / ((q j).val.factorial : ℝ≥0∞)) →
      mgf (canonicalShortCycleProbeCount b T D Q) (canonicalLoopMeasure b (.hardSphere a) T) field ≤
        Real.exp (∑ j, (gain ^ (j.val + 1) * activity j).toReal) := by
  obtain ⟨C, hC, hRatio⟩ := exists_hardSphere_removed_partitionRatio_le a T hDensity hDilute
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, ?_⟩
  intro b hL hN D hD Q field hfield activity hFin hFree
  have hZ := hardSpherePartitionFunction_pos_of_dilute_density b a T hDilute hL hN
  apply mgf_canonicalShortCycleProbeCount_le_of_freeProfileActivity b (.hardSphere a) T hZ hD Q hfield
    (ENNReal.ofReal C) ENNReal.ofReal_ne_top _ activity hFin hFree
  intro k hk
  have hCard : b.particles - k + k = b.particles := Nat.sub_add_cancel hk
  have hN' : ((b.particles - k + k : ℕ) : ℝ) ≤ density * b.volume := by
    rw [hCard]
    exact hN
  have h := hRatio b (b.particles - k) k hL hN'
  rw [hCard] at h
  have hBox : b.withParticles b.particles = b := by cases b; rfl
  rw [hBox] at h
  rw [← ENNReal.ofReal_pow (zero_le_one.trans hC), ← ENNReal.ofReal_div_of_pos hZ]
  exact ENNReal.ofReal_le_ofReal h

end
end BoseEinstein
