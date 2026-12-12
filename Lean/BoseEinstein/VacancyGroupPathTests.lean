import BoseEinstein.VacancyGroupPathCoordinates
import BoseEinstein.VacancyPinnedTail

/-!
# Relating group vacancy tests to the actual paths
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Vacancy of a site throughout both branches of the loop. -/
def vacantPathPair (b : Box) (R : ℝ) (z : Torus b.side) : Set (VacancyGroups.PathPair b) :=
  let U := pathsPositionsIn b {x | R < torusDistance b.side x z}
  U ×ˢ U

theorem measurableSet_vacantPathPair (b : Box) (R : ℝ) (z : Torus b.side) :
    MeasurableSet (vacantPathPair b R z) :=
  let h := measurableSet_pathsPositionsIn b (isOpen_lt continuous_const (continuous_torusDistance_right b.side z))
  h.prod h

namespace VacancyGroups

variable {b : Box}

set_option maxHeartbeats 1700000 in
/-- When the confined group succeeds, other confined groups are far
enough away to leave its site vacant on the full paths. -/
theorem mem_vacantPathPair_of_groupVacancy (G : VacancyGroups b) {a : ℝ} (hSep : G.Separated a)
    (S : Finset (Fin G.groups)) (hS : S ⊆ G.sites) (ω : PathPair b) (i : {i // i ∈ S})
    (hRadius : a ≤ G.radius i)
    (hConf : ∀ j ∈ S, G.split ω j ∈ G.confinement j)
    (hVac : (G.flagSplit S ω).2 i ∈ G.vacancy a S (G.flagSplit S ω).1 i) :
    ω ∈ vacantPathPair b (2 * a) (G.center i) := by
  classical
  let B := b.withParticles (G.labelCount i)
  let C := b.withParticles (outsideGroupLabelCount G.labelCount S)
  let Y := G.exteriorPaths S (G.flagSplit S ω).1
  let X := (G.flagSplit S ω).2 i
  let U := {x | 2 * a < torusDistance b.side x (G.center i)}
  let UA := pathsPositionsIn B U
  let UB := pathsPositionsIn C U
  change X ∈ (if Y ∈ UB ×ˢ UB then UA ×ˢ UA else ∅) at hVac
  have hY : Y ∈ UB ×ˢ UB := by
    by_contra h
    rw [ite_eq_right h] at hVac
    exact hVac
  rw [ite_eq_left hY] at hVac
  have hExt := G.exteriorPaths_flagSplit S ω
  have hGroup := (G.flagSplit_snd_apply S ω i).trans (G.split_apply ω i)
  change Y = _ at hExt
  change X = _ at hGroup
  rw [hExt] at hY
  rw [hGroup] at hVac
  have hBranch (f : ConfigurationPath b.particles b.side)
      (hOutside : restrictConfigurationPath b (G.exteriorLabels S) f ∈ UB)
      (hGroupVac : restrictConfigurationPath b (G.groupLabels i) f ∈ UA)
      (hWithin : ∀ k ∈ S, ∀ s j, torusDistance b.side
        (f s (G.groupLabels k j)) (G.center k) < G.radius k) :
      f ∈ pathsPositionsIn b U := by
    rintro _ ⟨s, rfl⟩ j
    let p := G.labels.symm j
    by_cases hp : p.1 ∈ S
    · by_cases hi : p.1 = i.val
      · have hj : ∃ l, G.groupLabels i l = j := by
          have hpEq : G.labels p = j := G.labels.apply_symm_apply j
          rcases p with ⟨k, l⟩
          change k = i.val at hi
          subst k
          exact ⟨l, hpEq⟩
        obtain ⟨l, rfl⟩ := hj
        exact hGroupVac (mem_range_self s) l
      · have hj : G.groupLabels p.1 p.2 = j := G.labels.apply_symm_apply j
        have hR := hWithin p.1 hp s p.2
        rw [hj] at hR
        have hD := hSep p.1 i (hS hp) (hS i.property) hi
        have hTri := torusDistance_triangle b.side (G.center p.1) (f s j) (G.center i)
        rw [torusDistance_comm b.side (G.center p.1) (f s j)] at hTri
        change 2 * a < torusDistance b.side (f s j) (G.center i)
        linarith
    · obtain ⟨k, rfl⟩ := G.exists_exteriorLabel_of_groupIndex_not_mem S j hp
      exact hOutside (mem_range_self s) k
  refine ⟨hBranch ω.1 hY.1 hVac.1 ?_, hBranch ω.2 hY.2 hVac.2 ?_⟩
  · intro k hk s j
    have h := (hConf k hk).1
    exact h (mem_range_self s) j
  · intro k hk s j
    have h := (hConf k hk).2
    exact h (mem_range_self s) j

set_option maxHeartbeats 1400000 in
/-- A good path restriction yields the witness and clearance estimates
against any exterior containing no labels from its site group. -/
theorem regularGroup_of_passed_tests (G : VacancyGroups b)
    {a r gap : ℝ} (ha : 0 < a) (hGap : gap ≤ a) (m : ℕ) (δ : ℝ → ℝ)
    (S : Finset (Fin G.groups)) (i : Fin G.groups) (hi : i ∈ S)
    {f : ConfigurationPath b.particles b.side}
    (hf : f ∈ staysAllowed b.particles b.side a)
    (hGood : f ∉ ⋃ d, vacancyPathDefects b (G.center i) a r gap m δ d)
    (hCut : ∀ j, 3 * a ≤ torusDistance b.side (G.center i) (f 0 j) ∧
      3 * a ≤ torusDistance b.side (G.center i) (f 1 j))
    (hNear : ∀ j, torusDistance b.side (G.center i) (f 0 j) ≤ 2 * ((m + 12 : ℝ) * a) ↔
      (G.labels.symm j).1 = i) :
    let X := restrictConfigurationPath b (G.groupLabels i) f
    let Y := restrictConfigurationPath b (G.exteriorLabels S) f
    RegularVacancyGroup a r (3 * ((m + 12 : ℝ) * a)) gap m δ (G.center i) X ∧
      (∀ s j, ((m : ℝ) + 14) * a ≤ torusDistance b.side (G.center i) (Y s j)) ∧
      (∀ s k j, a + gap ≤ torusDistance b.side (X s k) (Y s j)) := by
  apply regularVacancyGroup_of_canonicalVacancyPathDefects_compl b (G.center i) ha hGap m δ hf hGood hCut
    (G.groupLabels i) (G.exteriorLabels S)
  · intro j
    exact (hNear _).mpr (G.groupIndex_groupLabels i j)
  · intro j
    apply lt_of_not_ge
    intro h
    have hIndex := (hNear _).mp h
    exact G.groupIndex_exteriorLabels_not_mem S j (hIndex.symm ▸ hi)

set_option maxHeartbeats 1100000 in
theorem mem_flags_of_regular (G : VacancyGroups b) {a r gap : ℝ}
    (ha : 0 < a) (m : ℕ) (δ : ℝ → ℝ) (ω : PathPair b) (i : Fin G.groups) (hi : i ∈ G.sites)
    (hRadius : G.radius i = 3 * ((m + 12 : ℝ) * a) + 4 * a)
    (hLeft : RegularVacancyGroup a r (3 * ((m + 12 : ℝ) * a)) gap m δ (G.center i) (G.split ω i).1)
    (hRight : RegularVacancyGroup a r (3 * ((m + 12 : ℝ) * a)) gap m δ (G.center i) (G.split ω i).2) :
    i ∈ G.flags (G.split ω) := by
  apply (G.mem_flags _ i).mpr
  refine ⟨hi, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩ j
    change torusDistance b.side ((G.split ω i).1 s j) (G.center i) < G.radius i
    rw [torusDistance_comm, hRadius]
    linarith [(hLeft.radius s j).2]
  · rintro _ ⟨s, rfl⟩ j
    change torusDistance b.side ((G.split ω i).2 s j) (G.center i) < G.radius i
    rw [torusDistance_comm, hRadius]
    linarith [(hRight.radius s j).2]

end VacancyGroups
end
end BoseEinstein
