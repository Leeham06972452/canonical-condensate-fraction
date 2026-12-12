import BoseEinstein.OpenArmCanonicalEndpointModel

/-! # Admissible physical clock comparisons for canonical arms -/

namespace BoseEinstein

open MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

/-- A trajectory piece runs over a real time interval, parameterized on
the unit interval for its canonical pinned path law. -/
structure OpenArmPhysicalClock where
  start : ℝ
  duration : ℝ
  duration_pos : 0 < duration

namespace OpenArmPhysicalClock

/-- Absolute time at a unit-interval path parameter. -/
def absoluteTime (c : OpenArmPhysicalClock) (s : Time) : ℝ :=
  c.start + c.duration * (s : ℝ)

theorem absoluteTime_injective (c : OpenArmPhysicalClock) : Function.Injective c.absoluteTime := by
  intro s t h
  apply Subtype.ext
  exact mul_left_cancel₀ c.duration_pos.ne' (add_left_cancel h)

theorem range_absoluteTime (c : OpenArmPhysicalClock) :
    Set.range c.absoluteTime = Set.Icc c.start (c.start + c.duration) := by
  ext a
  constructor
  · rintro ⟨s, rfl⟩
    have h₀ := mul_nonneg c.duration_pos.le s.property.1
    have h₁ := mul_le_mul_of_nonneg_left s.property.2 c.duration_pos.le
    change c.start ≤ c.start + c.duration * (s : ℝ) ∧
      c.start + c.duration * (s : ℝ) ≤ c.start + c.duration
    constructor <;> linarith
  · intro ha
    let s : Time := ⟨(a - c.start) / c.duration,
      div_nonneg (sub_nonneg.mpr ha.1) c.duration_pos.le,
      (div_le_one₀ c.duration_pos).mpr (by linarith [ha.2])⟩
    refine ⟨s, ?_⟩
    change c.start + c.duration * ((a - c.start) / c.duration) = a
    rw [mul_comm c.duration, div_mul_cancel₀ _ c.duration_pos.ne']
    ring

/-- A clock shift is admissible on distinct trajectories even at zero
shift. For pieces of one trajectory, zero shift compares the particle
with itself at the same physical time and is excluded. -/
def overlap (c d : OpenArmPhysicalClock) (period : ℝ) (sameTrajectory : Bool) (n : ℤ) :
    Set (Time × Time) :=
  if sameTrajectory = true ∧ n = 0 then ∅
  else openArmEqualPhaseSlice c.start c.duration d.start d.duration period n

theorem isClosed_overlap (c d : OpenArmPhysicalClock) (period : ℝ)
    (sameTrajectory : Bool) (n : ℤ) : IsClosed (c.overlap d period sameTrajectory n) := by
  unfold overlap
  split_ifs
  · exact isClosed_empty
  · exact isClosed_openArmEqualPhaseSlice _ _ _ _ _ _

theorem mem_overlap_iff (c d : OpenArmPhysicalClock) {period : ℝ} (hPeriod : 0 < period)
    (sameTrajectory : Bool) (n : ℤ) (τ : Time × Time) :
    τ ∈ c.overlap d period sameTrajectory n ↔
      c.absoluteTime τ.1 - d.absoluteTime τ.2 = (n : ℝ) * period ∧
        (sameTrajectory = true → c.absoluteTime τ.1 ≠ d.absoluteTime τ.2) := by
  by_cases h : sameTrajectory = true ∧ n = 0
  · rw [overlap, ite_eq_left h]
    constructor
    · simp
    · rintro ⟨hDiff, hNe⟩
      have hEq : c.absoluteTime τ.1 = d.absoluteTime τ.2 :=
        sub_eq_zero.mp (by simpa [h.2] using hDiff)
      exact False.elim (hNe h.1 hEq)
  · rw [overlap, ite_eq_right h]
    change c.absoluteTime τ.1 - d.absoluteTime τ.2 = (n : ℝ) * period ↔ _
    refine ⟨fun hDiff ↦ ⟨hDiff, ?_⟩, And.left⟩
    intro hSame hEq
    have hn : n ≠ 0 := fun hn ↦ h ⟨hSame, hn⟩
    have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    exact (mul_ne_zero hnReal hPeriod.ne') (by simpa [hEq] using hDiff.symm)

/-- Distinct trajectories retain all simultaneous positions. -/
theorem mem_overlap_zero_distinct (c d : OpenArmPhysicalClock) (period : ℝ) (τ : Time × Time) :
    τ ∈ c.overlap d period false 0 ↔ c.absoluteTime τ.1 = d.absoluteTime τ.2 := by
  simp [overlap, openArmEqualPhaseSlice, absoluteTime, sub_eq_zero]

/-- At a self-comparison, distinct parameters are precisely the
distinct physical times. -/
theorem mem_overlap_self (c : OpenArmPhysicalClock) {period : ℝ} (hPeriod : 0 < period)
    (n : ℤ) (τ : Time × Time) :
    τ ∈ c.overlap c period true n ↔
      c.duration * ((τ.1 : ℝ) - (τ.2 : ℝ)) = (n : ℝ) * period ∧ τ.1 ≠ τ.2 := by
  have hDiff : c.absoluteTime τ.1 - c.absoluteTime τ.2 =
      c.duration * ((τ.1 : ℝ) - (τ.2 : ℝ)) := by
    unfold absoluteTime
    ring
  rw [c.mem_overlap_iff c hPeriod, hDiff]
  simp only [true_implies, c.absoluteTime_injective.ne_iff]

end OpenArmPhysicalClock

namespace OpenArmComparisonTimes

/-- Build the admissible hard-contact slices. The supplied phase measure
is the soft-interaction clock measure for the same physical comparison. -/
def ofPhysicalClocks (c d : OpenArmPhysicalClock) (period : {β : ℝ // 0 < β})
    (sameTrajectory : Bool) (phase : Measure (Time × Time)) [SFinite phase] :
    OpenArmComparisonTimes where
  overlap := c.overlap d period.val sameTrajectory
  closed_overlap := c.isClosed_overlap d period.val sameTrajectory
  phase := phase
  sfinite_phase := inferInstance

/-- The two ends of a comparison along one arm use the same clock. -/
def ofSelfClock (c : OpenArmPhysicalClock) (period : {β : ℝ // 0 < β})
    (phase : Measure (Time × Time)) [SFinite phase] : OpenArmComparisonTimes :=
  ofPhysicalClocks c c period true phase

theorem mem_ofPhysicalClocks_overlap (c d : OpenArmPhysicalClock) (period : {β : ℝ // 0 < β})
    (sameTrajectory : Bool) (phase : Measure (Time × Time)) [SFinite phase] (n : ℤ) (τ : Time × Time) :
    τ ∈ (ofPhysicalClocks c d period sameTrajectory phase).overlap n ↔
      c.absoluteTime τ.1 - d.absoluteTime τ.2 = (n : ℝ) * period.val ∧
        (sameTrajectory = true → c.absoluteTime τ.1 ≠ d.absoluteTime τ.2) :=
  c.mem_overlap_iff d period.property sameTrajectory n τ

theorem mem_ofSelfClock_overlap (c : OpenArmPhysicalClock) (period : {β : ℝ // 0 < β})
    (phase : Measure (Time × Time)) [SFinite phase] (n : ℤ) (τ : Time × Time) :
    τ ∈ (ofSelfClock c period phase).overlap n ↔
      c.duration * ((τ.1 : ℝ) - (τ.2 : ℝ)) = (n : ℝ) * period.val ∧ τ.1 ≠ τ.2 :=
  c.mem_overlap_self period.property n τ

/-- The canonical hard-contact predicate has exactly the admissible
real-time comparisons. A supplied soft clock measure plays no role in
this hard-contact identity. -/
theorem mem_canonicalContact_ofPhysicalClocks (L : SideLength)
    (c d : OpenArmPhysicalClock) (period : {β : ℝ // 0 < β})
    (sameTrajectory : Bool) (phase : Measure (Time × Time)) [SFinite phase]
    (r : ℝ) (γ : ConfigurationPath 1 L × ConfigurationPath 1 L) :
    γ ∈ openArmCanonicalContact L (ofPhysicalClocks c d period sameTrajectory phase).overlap r ↔
      ∃ (n : ℤ) (s t : Time),
        (c.absoluteTime s - d.absoluteTime t = (n : ℝ) * period.val ∧
          (sameTrajectory = true → c.absoluteTime s ≠ d.absoluteTime t)) ∧
        torusDistance L (γ.1 s 0) (γ.2 t 0) ≤ r := by
  constructor
  · rintro ⟨n, ⟨s, t⟩, hτ, hContact⟩
    exact ⟨n, s, t, (mem_ofPhysicalClocks_overlap c d period sameTrajectory phase n (s, t)).mp hτ,
      hContact⟩
  · rintro ⟨n, s, t, hτ, hContact⟩
    exact ⟨n, (s, t), (mem_ofPhysicalClocks_overlap c d period sameTrajectory phase n (s, t)).mpr hτ,
      hContact⟩

end OpenArmComparisonTimes
end
end BoseEinstein
