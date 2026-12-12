import BoseEinstein.WeightedFreePathAverage
import BoseEinstein.VacancyDyadicEvent
import BoseEinstein.VacancyHoleMask

/-!
# Path weights for vacancy observations

Each dyadic subdivision is the union of the subdivisions in its two
halves. The hard-sphere and vacancy restrictions therefore factor over
the two half paths.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
noncomputable section

/-- A single branch remains outside the hole at each dyadic mesh time. -/
def vacancyPathMeshEvent (b : Box) (r : ℝ) (z : Torus b.side) (n : ℕ) :
    Set (ConfigurationPath b.particles b.side) :=
  ⋂ k : Fin (2 ^ n + 1), (fun ω : ConfigurationPath b.particles b.side ↦ ω (vacancyDyadicTime n k)) ⁻¹'
    vacancyHoleExterior b r z

theorem measurableSet_vacancyPathMeshEvent (b : Box) (r : ℝ) (z : Torus b.side) (n : ℕ) :
    MeasurableSet (vacancyPathMeshEvent b r z n) := by
  apply MeasurableSet.iInter
  intro k
  have h : Continuous (fun ω : ConfigurationPath b.particles b.side ↦ ω (vacancyDyadicTime n k)) :=
    continuous_eval_const _
  exact h.measurable (measurableSet_vacancyHoleExterior b r z)

private def vacancyPrefixIndex (n : ℕ) (k : Fin (2 ^ n + 1)) : Fin (2 ^ (n + 1) + 1) :=
  ⟨k.val, by have h := k.isLt; rw [pow_succ]; omega⟩

private def vacancySuffixIndex (n : ℕ) (k : Fin (2 ^ n + 1)) : Fin (2 ^ (n + 1) + 1) :=
  ⟨2 ^ n + k.val, by have h := k.isLt; rw [pow_succ]; omega⟩

private theorem vacancyPrefixIndex_time (n : ℕ) (k : Fin (2 ^ n + 1)) {t : ℝ} (ht : 0 < t) :
    prefixTime (splitTime t t ht ht) (vacancyDyadicTime n k) = vacancyDyadicTime (n + 1) (vacancyPrefixIndex n k) := by
  apply Subtype.ext
  change (t / (t + t)) * ((k.val : ℝ) / ((2 ^ n : ℕ) : ℝ)) = (k.val : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)
  have hN : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [pow_succ (2 : ℕ) n, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [ht.ne', hN]
  ring

private theorem vacancySuffixIndex_time (n : ℕ) (k : Fin (2 ^ n + 1)) {t : ℝ} (ht : 0 < t) :
    suffixTime (splitTime t t ht ht) (vacancyDyadicTime n k) = vacancyDyadicTime (n + 1) (vacancySuffixIndex n k) := by
  apply Subtype.ext
  change t / (t + t) + (1 - t / (t + t)) * ((k.val : ℝ) / ((2 ^ n : ℕ) : ℝ)) =
    ((2 ^ n + k.val : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)
  have hN : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [pow_succ (2 : ℕ) n, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [ht.ne', hN]
  ring

private theorem vacancyIndex_prefix_or_suffix (n : ℕ) (k : Fin (2 ^ (n + 1) + 1)) :
    (∃ j, vacancyPrefixIndex n j = k) ∨ ∃ j, vacancySuffixIndex n j = k := by
  by_cases hk : k.val ≤ 2 ^ n
  · exact Or.inl ⟨⟨k.val, Nat.lt_succ_of_le hk⟩, Fin.ext rfl⟩
  · let j : Fin (2 ^ n + 1) := ⟨k.val - 2 ^ n, by
      have h := k.isLt
      have hn := pow_succ (2 : ℕ) n
      omega⟩
    exact Or.inr ⟨j, Fin.ext (by dsimp only [vacancySuffixIndex, j]; omega)⟩

/-- Dyadic vacancy observations split exactly when the path is bisected. -/
theorem vacancyPathMeshEvent_split (b : Box) (r : ℝ) (z : Torus b.side) (n : ℕ) {t : ℝ} (ht : 0 < t)
    (ω : ConfigurationPath b.particles b.side) :
    ω ∈ vacancyPathMeshEvent b r z (n + 1) ↔
      configurationPrefix b.particles b.side (splitTime t t ht ht) ω ∈ vacancyPathMeshEvent b r z n ∧
      configurationSuffix b.particles b.side (splitTime t t ht ht) ω ∈ vacancyPathMeshEvent b r z n := by
  simp only [vacancyPathMeshEvent, mem_iInter, mem_preimage, configurationPrefix, configurationSuffix,
    ContinuousMap.comp_apply, vacancyPrefixIndex_time n _ ht, vacancySuffixIndex_time n _ ht]
  constructor
  · intro h
    exact ⟨fun k ↦ h (vacancyPrefixIndex n k), fun k ↦ h (vacancySuffixIndex n k)⟩
  · rintro ⟨hp, hs⟩ k
    rcases vacancyIndex_prefix_or_suffix n k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact hp j
    · exact hs j

/-- The hard-sphere path weight with vacancy observations at the mesh times. -/
def vacancyPathMeshWeight (b : Box) (a r : ℝ) (z : Torus b.side) (n : ℕ) :
    ConfigurationPath b.particles b.side → ℝ :=
  (staysAllowed b.particles b.side a ∩ vacancyPathMeshEvent b r z n).indicator (fun _ ↦ 1)

theorem measurable_vacancyPathMeshWeight (b : Box) (a r : ℝ) (z : Torus b.side) (n : ℕ) :
    Measurable (vacancyPathMeshWeight b a r z n) :=
  measurable_const.indicator ((staysAllowed_open b.particles b.side a).measurableSet.inter
    (measurableSet_vacancyPathMeshEvent b r z n))

theorem vacancyPathMeshWeight_nonneg (b : Box) (a r : ℝ) (z : Torus b.side) (n : ℕ)
    (ω : ConfigurationPath b.particles b.side) : 0 ≤ vacancyPathMeshWeight b a r z n ω := by
  classical
  unfold vacancyPathMeshWeight
  by_cases h : ω ∈ staysAllowed b.particles b.side a ∩ vacancyPathMeshEvent b r z n <;> simp [h]

theorem abs_vacancyPathMeshWeight_le (b : Box) (a r : ℝ) (z : Torus b.side) (n : ℕ)
    (ω : ConfigurationPath b.particles b.side) : |vacancyPathMeshWeight b a r z n ω| ≤ 1 := by
  unfold vacancyPathMeshWeight
  by_cases h : ω ∈ staysAllowed b.particles b.side a ∩ vacancyPathMeshEvent b r z n
  · rw [indicator_of_mem h, abs_one]
  · rw [indicator_of_notMem h, abs_zero]
    exact zero_le_one

theorem vacancyPathMeshWeight_split (b : Box) (a r : ℝ) (z : Torus b.side) (n : ℕ) {t : ℝ} (ht : 0 < t)
    (ω : ConfigurationPath b.particles b.side) :
    vacancyPathMeshWeight b a r z (n + 1) ω =
      vacancyPathMeshWeight b a r z n (configurationPrefix b.particles b.side (splitTime t t ht ht) ω) *
      vacancyPathMeshWeight b a r z n (configurationSuffix b.particles b.side (splitTime t t ht ht) ω) := by
  let u := splitTime t t ht ht
  let A := staysAllowed b.particles b.side a
  let B := vacancyPathMeshEvent b r z n
  let C := vacancyPathMeshEvent b r z (n + 1)
  let p := configurationPrefix b.particles b.side u ω
  let q := configurationSuffix b.particles b.side u ω
  have h : ω ∈ A ∩ C ↔ p ∈ A ∩ B ∧ q ∈ A ∩ B := by
    simp only [A, B, C, p, q, u, mem_inter_iff, vacancyPathMeshEvent_split b r z n ht,
      staysAllowed_split b.particles b.side a _ (splitTime_pos t t ht ht) (splitTime_lt_one t t ht ht) ω]
    tauto
  change (A ∩ C).indicator (fun _ ↦ (1 : ℝ)) ω =
    (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) p * (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) q
  by_cases hp : p ∈ A ∩ B
  · by_cases hq : q ∈ A ∩ B
    · rw [indicator_of_mem (h.mpr ⟨hp, hq⟩), indicator_of_mem hp, indicator_of_mem hq, one_mul]
    · rw [indicator_of_notMem (fun h' ↦ hq ((h.mp h').2)), indicator_of_notMem hq, mul_zero]
  · rw [indicator_of_notMem (fun h' ↦ hp ((h.mp h').1)), indicator_of_notMem hp, zero_mul]

/-- Refining the mesh corresponds to composing two half-period averages. -/
theorem vacancyPathMeshAverage_split (b : Box) (a r : ℝ) (z : Torus b.side) (n : ℕ) {t : ℝ} (ht : 0 < t)
    {g : Configuration b → ℂ} (hg : Measurable g) {C : ℝ} (hgC : ∀ X, ‖g X‖ ≤ C) (X : Configuration b) :
    weightedFreePathAverage b (t + t) (vacancyPathMeshWeight b a r z (n + 1)) g X =
      weightedFreePathAverage b t (vacancyPathMeshWeight b a r z n)
        (weightedFreePathAverage b t (vacancyPathMeshWeight b a r z n) g) X :=
  weightedFreePathAverage_split b ht ht _ (measurable_vacancyPathMeshWeight b a r z n)
    (measurable_vacancyPathMeshWeight b a r z n) (abs_vacancyPathMeshWeight_le b a r z n)
    (abs_vacancyPathMeshWeight_le b a r z n) (vacancyPathMeshWeight_split b a r z n ht) hg hgC X

end
end BoseEinstein
