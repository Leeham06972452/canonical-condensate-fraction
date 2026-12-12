import BoseEinstein.SingletonDeletion
import BoseEinstein.SingletonInsertionMass
import BoseEinstein.SingletonAdjacentRatio

/-!
# Adjacent partition ratios as singleton expectations
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

theorem measurable_singletonCount (b : Box) :
    Measurable (fun p : CanonicalLoopSample b ↦ singletonCount p.1) :=
  (measurable_of_countable singletonCount).comp measurable_fst

/-- The reciprocal insertion mass of the bath of a singleton deletion. -/
def singletonDeletionReciprocal (b : Box) (w : BoundedRepulsion) (t : ℝ)
    (q : CanonicalLoopSample b × LoopPathSample (b.withParticles 1)) : ℝ≥0∞ :=
  ENNReal.ofReal (singletonInsertionMass b w t q.1)⁻¹

theorem measurable_singletonDeletionReciprocal (b : Box) (w : BoundedRepulsion) (t : ℝ) :
    Measurable (singletonDeletionReciprocal b w t) :=
  (((measurable_singletonInsertionMass b w t).comp measurable_fst).inv).ennreal_ofReal

set_option maxHeartbeats 650000 in
theorem boundedAdjacentPartitionRatio_eq_deletionExpectation (b : Box) (w : BoundedRepulsion)
    (T : Temperature) (m : ℕ) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    let t := T.val⁻¹ / 2
    boundedAdjacentPartitionRatio b w T m =
      (∫⁻ p, singletonDeletionSum b m (singletonDeletionReciprocal A w t) p
        ∂canonicalLoopMeasure B (.bounded w) T).toReal := by
  let A := b.withParticles m
  let B := b.withParticles (m + 1)
  let t := T.val⁻¹ / 2
  let Φ := singletonDeletionReciprocal A w t
  let D := singletonDeletionSum b m Φ
  let μ := canonicalLoopMeasure B (.bounded w) T
  let ν := freeSingletonLoopMeasure b t
  let Z₁ := interactionPartitionFunction A (.bounded w) T
  let Z₂ := interactionPartitionFunction B (.bounded w) T
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hZ₁ : 0 < Z₁ := boundedPartitionFunction_pos A w T
  have hZ₂ : 0 < Z₂ := boundedPartitionFunction_pos B w T
  let _ := isProbabilityMeasure_canonicalLoopMeasure A (.bounded w) T hZ₁
  have h := singletonDeletion_expectation b w T m (measurable_singletonDeletionReciprocal A w t)
  have hI (p : CanonicalLoopSample A) : (∫⁻ η, singletonCrossWeight A w t p η * Φ (p, η) ∂ν) = 1 := by
    let a := singletonInsertionMass A w t p
    have ha : 0 < a := singletonInsertionMass_pos A w ht p
    have hW := measurable_singletonCrossWeight_at A w t p
    change (∫⁻ η, singletonCrossWeight A w t p η * ENNReal.ofReal a⁻¹ ∂ν) = _
    have hMass : (∫⁻ η, singletonCrossWeight A w t p η ∂ν) = ENNReal.ofReal a :=
      (ofReal_singletonInsertionMass A w ht p).symm
    rw [lintegral_mul_const _ hW, hMass,
      ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one]
  change ENNReal.ofReal Z₂ * (∫⁻ p, D p ∂μ) =
    ENNReal.ofReal Z₁ * (∫⁻ p, ∫⁻ η, singletonCrossWeight A w t p η * Φ (p, η) ∂ν
      ∂canonicalLoopMeasure A (.bounded w) T) at h
  simp_rw [hI, lintegral_const, measure_univ, mul_one] at h
  have hR := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hZ₁.le, ENNReal.toReal_ofReal hZ₂.le] at hR
  change Z₁ / Z₂ = (∫⁻ p, D p ∂μ).toReal
  symm
  apply (eq_div_iff hZ₂.ne').mpr
  exact (mul_comm _ _).trans hR

/-- The single-copy insertion test with total deletion multiplicity at most one. -/
def singletonCountReciprocal (b : Box)
    (q : CanonicalLoopSample b × LoopPathSample (b.withParticles 1)) : ℝ≥0∞ :=
  ENNReal.ofReal ((singletonCount q.1.1 : ℝ) + 1)⁻¹

private theorem measurable_singletonCountReciprocal (b : Box) : Measurable (singletonCountReciprocal b) :=
  (((((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_singletonCount b)).comp
      measurable_fst).add_const 1).inv).ennreal_ofReal

private theorem singletonDeletionSum_singletonCountReciprocal_le_one (b : Box) (m : ℕ)
    (p : CanonicalLoopSample (b.withParticles (m + 1))) :
    singletonDeletionSum b m (singletonCountReciprocal (b.withParticles m)) p ≤ 1 := by
  let n := singletonCount p.1
  have h (i τ) (hp : p.1 = adjoinSingletonPermutation i τ) :
      singletonCountReciprocal (b.withParticles m) (singletonDeletionMark b m i τ p.2) =
        ENNReal.ofReal (n : ℝ)⁻¹ := by
    change ENNReal.ofReal ((singletonCount τ : ℝ) + 1)⁻¹ = ENNReal.ofReal (n : ℝ)⁻¹
    simp only [n, hp, singletonCount_adjoin, Nat.cast_add, Nat.cast_one]
  rw [singletonDeletionSum_eq_count_mul b m p _ h]
  change (n : ℝ≥0∞) * ENNReal.ofReal (n : ℝ)⁻¹ ≤ 1
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hn'.le, mul_inv_cancel₀ hn'.ne', ENNReal.ofReal_one]

theorem measurable_singletonMassDivCount (b : Box) (w : BoundedRepulsion) (t : ℝ) :
    Measurable (fun p : CanonicalLoopSample b ↦
      singletonInsertionMass b w t p / ((singletonCount p.1 : ℝ) + 1)) :=
  (measurable_singletonInsertionMass b w t).div
    (((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_singletonCount b)).add_const 1)

set_option maxHeartbeats 650000 in
theorem integral_singletonMassDivCount_le_inverse_partitionRatio (b : Box) (w : BoundedRepulsion)
    (T : Temperature) (m : ℕ) :
    let A := b.withParticles m
    let t := T.val⁻¹ / 2
    (∫ p, singletonInsertionMass A w t p / ((singletonCount p.1 : ℝ) + 1)
      ∂canonicalLoopMeasure A (.bounded w) T) ≤ (boundedAdjacentPartitionRatio b w T m)⁻¹ := by
  let A := b.withParticles m
  let B := b.withParticles (m + 1)
  let t := T.val⁻¹ / 2
  let Φ := singletonCountReciprocal A
  let D := singletonDeletionSum b m Φ
  let F (p : CanonicalLoopSample A) := singletonInsertionMass A w t p / ((singletonCount p.1 : ℝ) + 1)
  let μ := canonicalLoopMeasure A (.bounded w) T
  let ν := freeSingletonLoopMeasure b t
  let Z₁ := interactionPartitionFunction A (.bounded w) T
  let Z₂ := interactionPartitionFunction B (.bounded w) T
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hZ₁ : 0 < Z₁ := boundedPartitionFunction_pos A w T
  have hZ₂ : 0 < Z₂ := boundedPartitionFunction_pos B w T
  let _ := isProbabilityMeasure_canonicalLoopMeasure A (.bounded w) T hZ₁
  let _ := isProbabilityMeasure_canonicalLoopMeasure B (.bounded w) T hZ₂
  have h := singletonDeletion_expectation b w T m (measurable_singletonCountReciprocal A)
  have hF₀ (p) : 0 ≤ F p := div_nonneg (singletonInsertionMass_pos A w ht p).le (by positivity)
  have hFB (p) : F p ≤ (ν univ).toReal := by
    calc
      _ ≤ singletonInsertionMass A w t p := div_le_self (singletonInsertionMass_pos A w ht p).le
        (le_add_of_nonneg_left (Nat.cast_nonneg _))
      _ ≤ _ := singletonInsertionMass_le_freeMass A w ht p
  have hFI : Integrable F μ :=
    (integrable_const (ν univ).toReal).mono' (measurable_singletonMassDivCount A w t).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p ↦ by rw [Real.norm_of_nonneg (hF₀ p)]; exact hFB p))
  have hI (p : CanonicalLoopSample A) : (∫⁻ η, singletonCrossWeight A w t p η * Φ (p, η) ∂ν) =
      ENNReal.ofReal (F p) := by
    let a := singletonInsertionMass A w t p
    let n := (singletonCount p.1 : ℝ) + 1
    have ha : 0 < a := singletonInsertionMass_pos A w ht p
    have hW := measurable_singletonCrossWeight_at A w t p
    change (∫⁻ η, singletonCrossWeight A w t p η * ENNReal.ofReal n⁻¹ ∂ν) = ENNReal.ofReal (a / n)
    have hMass : (∫⁻ η, singletonCrossWeight A w t p η ∂ν) = ENNReal.ofReal a :=
      (ofReal_singletonInsertionMass A w ht p).symm
    rw [lintegral_mul_const _ hW, hMass,
      ← ENNReal.ofReal_mul ha.le, div_eq_mul_inv]
  change ENNReal.ofReal Z₂ * (∫⁻ p, D p ∂canonicalLoopMeasure B (.bounded w) T) =
    ENNReal.ofReal Z₁ * (∫⁻ p, ∫⁻ η, singletonCrossWeight A w t p η * Φ (p, η) ∂ν ∂μ) at h
  simp_rw [hI] at h
  rw [← ofReal_integral_eq_lintegral_ofReal hFI (Filter.Eventually.of_forall hF₀)] at h
  have hD : (∫⁻ p, D p ∂canonicalLoopMeasure B (.bounded w) T) ≤ 1 := by
    refine (lintegral_mono (singletonDeletionSum_singletonCountReciprocal_le_one b m)).trans ?_
    simp
  have hE : ENNReal.ofReal Z₁ * ENNReal.ofReal (∫ p, F p ∂μ) ≤ ENNReal.ofReal Z₂ := by
    rw [← h]
    calc
      _ ≤ ENNReal.ofReal Z₂ * 1 := by gcongr
      _ = _ := mul_one _
  rw [← ENNReal.ofReal_mul hZ₁.le] at hE
  have hR := (ENNReal.ofReal_le_ofReal_iff hZ₂.le).mp hE
  change (∫ p, F p ∂μ) ≤ (Z₁ / Z₂)⁻¹
  rw [inv_div]
  exact (le_div_iff₀ hZ₁).mpr (by simpa only [mul_comm Z₁] using hR)

end
end BoseEinstein
