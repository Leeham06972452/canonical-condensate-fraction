import BoseEinstein.VacancyGroupPacking
import BoseEinstein.FreePinnedPathLaw

/-!
# Conditioning a vacancy group on the surrounding paths
-/

namespace BoseEinstein

open Set MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The group paths stay strictly separated from fixed outside paths. -/
def pathsSeparatedFrom (b : Box) {n : ℕ} (a : ℝ) (Y : ConfigurationPath n b.side) :
    Set (ConfigurationPath b.particles b.side) :=
  {ω | ∀ s i j, a < torusDistance b.side (ω s i) (Y s j)}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
theorem measurableSet_pathsSeparatedFrom (b : Box) {n : ℕ} (a : ℝ) (Y : ConfigurationPath n b.side) :
    MeasurableSet (pathsSeparatedFrom b a Y) := by
  let P := Configuration b × OAI.HardSphere.Configuration n b.side
  let F (ω : ConfigurationPath b.particles b.side) : C(Time, P) := ω.prodMk Y
  let D : Set P := {p | ∀ i j, a < torusDistance b.side (p.1 i) (p.2 j)}
  have hD : IsOpen D := by
    rw [show D = ⋂ i : Fin b.particles, ⋂ j : Fin n, {p : P | a < torusDistance b.side (p.1 i) (p.2 j)} from
      Set.ext fun p ↦ by simp only [D, mem_ofPred_eq, mem_iInter]]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    have h₁ : Continuous (fun p : P ↦ p.1 i) := (continuous_apply i).comp continuous_fst
    have h₂ : Continuous (fun p : P ↦ p.2 j) := (continuous_apply j).comp continuous_snd
    have h₃ : Continuous (fun p : P ↦ torusDistance b.side (p.1 i) (p.2 j)) := by
      simpa only [Function.comp_def] using (BoseEinstein.continuous_torusDistance b.side).comp (h₁.prodMk h₂)
    exact isOpen_lt (continuous_const : Continuous (fun _ : P ↦ a)) h₃
  have hF : Continuous F := by
    refine ContinuousMap.continuous_of_continuous_uncurry F ?_
    change Continuous (fun p : ConfigurationPath b.particles b.side × Time ↦ (p.1 p.2, Y p.2))
    exact (continuous_fst.eval continuous_snd).prodMk (Y.continuous.comp continuous_snd)
  have hOpen : IsOpen {f : C(Time, P) | range f ⊆ D} := ContinuousMap.isOpen_setOfPred_range_subset hD
  have hEval (ω : ConfigurationPath b.particles b.side) (s : Time) : F ω s = (ω s, Y s) := rfl
  have hEq : pathsSeparatedFrom b a Y = F ⁻¹' {f : C(Time, P) | range f ⊆ D} := by
    ext ω
    change (∀ s i j, a < torusDistance b.side (ω s i) (Y s j)) ↔ range (F ω) ⊆ D
    constructor
    · intro h p hp
      obtain ⟨s, rfl⟩ := hp
      rw [hEval]
      exact h s
    · intro h s i j
      have h' : F ω s ∈ D := h (mem_range_self s)
      rw [hEval] at h'
      exact h' i j
  rw [hEq]
  exact hF.measurable hOpen.measurableSet

/-- The constraints on a group when its outside trajectories are fixed. -/
def confinedVacancyGroupAcceptance (b : Box) {n : ℕ} (a R : ℝ) (z : Torus b.side)
    (Y : ConfigurationPath n b.side) : Set (ConfigurationPath b.particles b.side) :=
  staysAllowed b.particles b.side a ∩
    (pathsPositionsIn b {x | torusDistance b.side x z < R} ∩ pathsSeparatedFrom b a Y)

theorem measurableSet_confinedVacancyGroupAcceptance (b : Box) {n : ℕ} (a R : ℝ) (z : Torus b.side)
    (Y : ConfigurationPath n b.side) : MeasurableSet (confinedVacancyGroupAcceptance b a R z Y) :=
  (staysAllowed_open b.particles b.side a).measurableSet.inter
    ((measurableSet_pathsPositionsIn b (isOpen_lt (continuous_torusDistance_right b.side z) continuous_const)).inter
      (measurableSet_pathsSeparatedFrom b a Y))

set_option maxHeartbeats 900000 in
/-- A deformation supported near the center preserves separation from
the fixed outside paths. -/
theorem vacancyTube_mem_pathsSeparatedFrom (b : Box) {n : ℕ} {a r R gap : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hGap : 0 < gap) (hSide : 2 * (R + 3 * a) ≤ b.side.val / 2)
    {m : ℕ} {δ : ℝ → ℝ} (z : Torus b.side) (X : ConfigurationPath b.particles b.side)
    (hX : RegularVacancyGroup a r R gap m δ z X) (Y : ConfigurationPath n b.side)
    (hFar : ∀ s j, ((m : ℝ) + 14) * a ≤ torusDistance b.side z (Y s j))
    (hClear : ∀ s i j, a + gap ≤ torusDistance b.side (X s i) (Y s j))
    (ω : ConfigurationPath b.particles b.side)
    (hω : ∀ s i, torusDistance b.side (ω s i) (torusVacancyRadialPush b.side a z (X s) i) < min a gap / 10) :
    ω ∈ pathsSeparatedFrom b a Y := by
  have hεa : min a gap / 10 < a :=
    (div_le_div_of_nonneg_right (min_le_left a gap) (by norm_num)).trans_lt (by linarith)
  have hεg : min a gap / 10 < gap :=
    (div_le_div_of_nonneg_right (min_le_right a gap) (by norm_num)).trans_lt (by linarith)
  intro s i j
  let v := torusVacancyRadialPush b.side a z (X s) i
  let d := hardSphereRadialIncrease b.side a z (X s) i
  have hMove : torusDistance b.side (ω s i) v < min a gap / 10 := hω s i
  change a < torusDistance b.side (ω s i) (Y s j)
  by_cases hd : 0 < d
  · have hLocal := hardSphereRadialIncrease_lt_radius_of_no_closeChain b.side ha z (X s) m (hX.noChain s) i hd
    let u := torusVacancyRadialLift b.side a z (X s) i
    have hNorm : ‖u‖ ≤ torusDistance b.side z (X s i) + 3 * a :=
      norm_torusVacancyRadialLift_le b.side ha.le z (X s) i (hr.trans_le (hX.radius s i).1) le_rfl
    have hHalf : ‖u‖ ≤ b.side.val / 2 := by linarith [b.side.property, (hX.radius s i).2]
    have hR : torusDistance b.side v z = ‖u‖ := torusDistance_projectLocalPosition_center_eq b.side z u hHalf
    have hToZ := torusDistance_triangle b.side (ω s i) v z
    have hToY := torusDistance_triangle b.side z (ω s i) (Y s j)
    rw [torusDistance_comm b.side z (ω s i)] at hToY
    linarith [hFar s j, hMove.trans hεa]
  · have hZero : d = 0 :=
      le_antisymm (le_of_not_gt hd) (hardSphereRadialIncrease_nonneg_and_clear b.side ha.le z (X s) i).1
    have hv : v = X s i := torusVacancyRadialPush_eq_self_of_increase_zero b.side a z (X s) i hZero
    rw [hv] at hMove
    have hTri := torusDistance_triangle b.side (X s i) (ω s i) (Y s j)
    rw [torusDistance_comm b.side (X s i) (ω s i)] at hTri
    linarith [hClear s i j, hMove.trans hεg]

set_option maxHeartbeats 1050000 in
/-- The conditional vacancy probability has a uniform positive lower
bound at any regular witness with the indicated fixed outside paths. -/
theorem exists_uniform_confinedGroup_vacancyProbability_ge {a r R gap t : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hR : 0 ≤ R) (hGap : 0 < gap) (ht : 0 < t)
    (m : ℕ) (δ : ℝ → ℝ) (hδ : ∀ ε > 0, 0 < δ ε) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ ∀ (b : Box), 1 ≤ b.side.val → 2 * (R + 3 * a) ≤ b.side.val / 2 →
      ∀ (n : ℕ) (z : Torus b.side) (X : ConfigurationPath b.particles b.side) (Y : ConfigurationPath n b.side),
      RegularVacancyGroup a r R gap m δ z X →
      (∀ s j, ((m : ℝ) + 14) * a ≤ torusDistance b.side z (Y s j)) →
      (∀ s i j, a + gap ≤ torusDistance b.side (X s i) (Y s j)) →
      q ≤ groupVacancyProbability (freePinnedPathLaw b t (pathEndpoints b X))
        (confinedVacancyGroupAcceptance b a (R + 4 * a) z Y)
        (pathsPositionsIn b {x | 2 * a < torusDistance b.side x z}) := by
  obtain ⟨p, hp, hp₁, hTube⟩ := exists_uniform_radialVacancy_bridgeEndpointKernel_lower ha hr hR hGap ht m δ hδ
  have hpTop : p ≠ ∞ := (hp₁.trans_lt ENNReal.one_lt_top).ne
  refine ⟨p.toReal, ENNReal.toReal_pos hp.ne' hpTop, ?_, ?_⟩
  · simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hp₁
  · intro b hb hSide n z X Y hX hFar hClear
    let A := confinedVacancyGroupAcceptance b a (R + 4 * a) z Y
    let U := pathsPositionsIn b {x | 2 * a < torusDistance b.side x z}
    have hA : MeasurableSet A := measurableSet_confinedVacancyGroupAcceptance b a _ z Y
    have hU : MeasurableSet U :=
      measurableSet_pathsPositionsIn b (isOpen_lt continuous_const (continuous_torusDistance_right b.side z))
    refine groupVacancyProbability_ge_of_bridgeEndpointKernel_le b ht (pathEndpoints b X) A U hA hU hp ?_
    apply hTube b hb hSide z X hX
    intro ω hInt hClose hBounds
    have hExt := vacancyTube_mem_pathsSeparatedFrom b ha hr hGap hSide z X hX Y hFar hClear ω hClose
    have hR' : ω ∈ pathsPositionsIn b {x | torusDistance b.side x z < R + 4 * a} := by
      rintro _ ⟨s, rfl⟩ i
      exact (hBounds s i).2
    have hU' : ω ∈ U := by
      rintro _ ⟨s, rfl⟩ i
      exact (hBounds s i).1
    have hAU : ω ∈ A ∩ U := ⟨⟨hInt, hR', hExt⟩, hU'⟩
    rw [Set.indicator_of_mem hAU]

end
end BoseEinstein
