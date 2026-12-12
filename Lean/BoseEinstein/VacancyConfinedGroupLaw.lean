import BoseEinstein.FreePinnedGroupLaw
import BoseEinstein.VacancyGroupExterior

/-!
# Product law for pinned groups with fixed exterior paths
-/

namespace BoseEinstein

open Set MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 950000 in
/-- Restricting to the groupwise confinement and clearance events
preserves the product of the pinned group measures. -/
theorem freePinnedPathLaw_map_confinedGroups_eq_prod (b : Box) {g m : ℕ} (n : Fin g → ℕ)
    (e : (Σ i, Fin (n i)) ≃ Fin b.particles) {t : ℝ} (ht : 0 < t) (x : LabelledEndpoints b)
    (a : ℝ) (R : Fin g → ℝ) (z : Fin g → Torus b.side) (Y : ConfigurationPath m b.side) :
    let F := groupPathSplit b n e
    let A (i : Fin g) := confinedVacancyGroupAcceptance (b.withParticles (n i)) a (R i) (z i) Y
    let μ (i : Fin g) := freePinnedPathLaw (b.withParticles (n i)) t (restrictEndpoints b (fun j ↦ e ⟨i, j⟩) x)
    ((freePinnedPathLaw b t x).restrict (F ⁻¹' univ.pi A)).map F =
      Measure.pi (fun i ↦ (μ i).restrict (A i)) := by
  intro F A μ
  let _ (i : Fin g) : IsProbabilityMeasure (μ i) :=
    isProbabilityMeasure_freePinnedPathLaw (b.withParticles (n i)) ht (restrictEndpoints b (fun j ↦ e ⟨i, j⟩) x)
  have hF : Measurable F := measurable_groupPathSplit b n e
  have hA : MeasurableSet (univ.pi A) := MeasurableSet.univ_pi (fun i ↦
    measurableSet_confinedVacancyGroupAcceptance (b.withParticles (n i)) a (R i) (z i) Y)
  have hSplit : (freePinnedPathLaw b t x).map F = Measure.pi μ := freePinnedPathLaw_split_groups b n e ht x
  rw [← Measure.restrict_map hF hA, hSplit, Measure.restrict_pi_pi]

theorem groupVacancyProbability_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SFinite μ₂] (A₁ U₁ : Set Ω₁) (A₂ U₂ : Set Ω₂) :
    groupVacancyProbability (μ₁.prod μ₂) (A₁ ×ˢ A₂) (U₁ ×ˢ U₂) =
      groupVacancyProbability μ₁ A₁ U₁ * groupVacancyProbability μ₂ A₂ U₂ := by
  simp only [groupVacancyProbability, prod_inter_prod, Measure.prod_prod, ENNReal.toReal_mul, mul_div_mul_comm]

set_option maxHeartbeats 950000 in
/-- A group that passes both half-period tests has a common positive
probability of leaving the site vacant over the entire period. -/
theorem exists_uniform_confinedGroup_periodVacancyProbability_ge {a r R gap t : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hR : 0 ≤ R) (hGap : 0 < gap) (ht : 0 < t)
    (m : ℕ) (δ : ℝ → ℝ) (hδ : ∀ ε > 0, 0 < δ ε) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ ∀ (b : Box), 1 ≤ b.side.val → 2 * (R + 3 * a) ≤ b.side.val / 2 →
      ∀ (n : ℕ) (z : Torus b.side) (X : Fin 2 → ConfigurationPath b.particles b.side)
        (Y : Fin 2 → ConfigurationPath n b.side),
      (∀ i, RegularVacancyGroup a r R gap m δ z (X i)) →
      (∀ i s j, ((m : ℝ) + 14) * a ≤ torusDistance b.side z (Y i s j)) →
      (∀ i s k j, a + gap ≤ torusDistance b.side (X i s k) (Y i s j)) →
      let μ (i : Fin 2) := freePinnedPathLaw b t (pathEndpoints b (X i))
      let A (i : Fin 2) := confinedVacancyGroupAcceptance b a (R + 4 * a) z (Y i)
      let U := pathsPositionsIn b {x | 2 * a < torusDistance b.side x z}
      q ≤ groupVacancyProbability ((μ 0).prod (μ 1)) (A 0 ×ˢ A 1) (U ×ˢ U) := by
  obtain ⟨q, hq, hq₁, hGroup⟩ := exists_uniform_confinedGroup_vacancyProbability_ge ha hr hR hGap ht m δ hδ
  refine ⟨q ^ 2, pow_pos hq _, pow_le_one₀ hq.le hq₁, ?_⟩
  intro b hb hSide n z X Y hX hFar hClear μ A U
  let _ : IsProbabilityMeasure (μ 1) := isProbabilityMeasure_freePinnedPathLaw b ht (pathEndpoints b (X 1))
  have h₀ := hGroup b hb hSide n z (X 0) (Y 0) (hX 0) (hFar 0) (hClear 0)
  have h₁ := hGroup b hb hSide n z (X 1) (Y 1) (hX 1) (hFar 1) (hClear 1)
  rw [groupVacancyProbability_prod, pow_two]
  exact mul_le_mul h₀ h₁ hq.le (hq.le.trans h₀)

end
end BoseEinstein
