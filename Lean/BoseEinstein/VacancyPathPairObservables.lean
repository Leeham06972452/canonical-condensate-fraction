import BoseEinstein.CanonicalGoodVacancySites
import BoseEinstein.CanonicalPinnedEventBound
import BoseEinstein.VacancyGroupPathTests
import BoseEinstein.VacancyGridCounts

/-!
# Endpoint and path observables for the vacancy count
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- A center passes the two cut tests and the local path tests on both branches. -/
def passedVacancyTests (b : Box) (z : Torus b.side) (a r gap : ℝ) (m : ℕ) (δ : ℝ → ℝ) :
    Set (LabelledEndpoints b × VacancyGroups.PathPair b) :=
  {p | (∀ j, 4 * a ≤ torusDistance b.side z (p.1.1 j) ∧
      4 * a ≤ torusDistance b.side z (p.1.2 j)) ∧
    p.2.1 ∉ (⋃ i, vacancyPathDefects b z a r gap m δ i) ∧
    p.2.2 ∉ (⋃ i, vacancyPathDefects b z a r gap m δ i)}

set_option maxHeartbeats 1150000 in
theorem measurableSet_passedVacancyTests (b : Box) (z : Torus b.side)
    (a r gap : ℝ) (m : ℕ) (δ : ℝ → ℝ) :
    MeasurableSet (passedVacancyTests b z a r gap m δ) := by
  let P := LabelledEndpoints b × VacancyGroups.PathPair b
  let F := ⋃ i, vacancyPathDefects b z a r gap m δ i
  have hF : MeasurableSet F := MeasurableSet.iUnion (measurableSet_vacancyPathDefects b z a r gap m δ)
  let A (j : Fin b.particles) :=
    {p : P | 4 * a ≤ torusDistance b.side z (p.1.1 j) ∧ 4 * a ≤ torusDistance b.side z (p.1.2 j)}
  have hA (j : Fin b.particles) : MeasurableSet (A j) := by
    have hZ := measurable_torusDistance_at b.side z
    have h₀ : Measurable (fun p : P ↦ p.1.1 j) := (measurable_pi_apply j).comp measurable_fst.fst
    have h₁ : Measurable (fun p : P ↦ p.1.2 j) := (measurable_pi_apply j).comp measurable_fst.snd
    exact (measurableSet_le measurable_const (hZ.comp h₀)).inter (measurableSet_le measurable_const (hZ.comp h₁))
  have hEq : passedVacancyTests b z a r gap m δ =
      (⋂ j, A j) ∩ ((fun p : P ↦ p.2.1) ⁻¹' F)ᶜ ∩ ((fun p : P ↦ p.2.2) ⁻¹' F)ᶜ := by
    ext p
    simp only [passedVacancyTests, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, mem_preimage, A, F, and_assoc]
    rfl
  rw [hEq]
  exact ((MeasurableSet.iInter hA).inter ((hF.preimage measurable_snd.fst).compl)).inter
    ((hF.preimage measurable_snd.snd).compl)

def testedVacancySites (b : Box) {I : Type*} [Fintype I] (z : I → Torus b.side)
    (a r gap : ℝ) (m : ℕ) (δ : ℝ → ℝ) (p : LabelledEndpoints b × VacancyGroups.PathPair b) : Finset I :=
  failedSites (fun i ↦ passedVacancyTests b (z i) a r gap m δ) p

def vacantPathPairSites (b : Box) {I : Type*} [Fintype I] (z : I → Torus b.side)
    (R : ℝ) (ω : VacancyGroups.PathPair b) : Finset I :=
  failedSites (fun i ↦ vacantPathPair b R (z i)) ω

set_option maxHeartbeats 1200000 in
theorem testedVacancySites_canonicalLoopCutPaths (b : Box) (T : Temperature)
    {I : Type*} [Fintype I] (z : I → Torus b.side) (a r gap : ℝ)
    (m : ℕ) (δ : ℝ → ℝ) (p : CanonicalLoopSample b) :
    testedVacancySites b z a r gap m δ (canonicalLoopCutPaths b T p) =
      canonicalGoodVacancySites b T z a r gap m δ p := by
  classical
  ext i
  rw [testedVacancySites, mem_failedSites_iff]
  simp only [canonicalGoodVacancySites, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_union, not_or, mem_failedSites_iff, sitesNearCutPositions, Finset.mem_filter,
    loopVacancyPathDefect, Set.mem_union, Set.mem_preimage, not_exists, not_lt,
    passedVacancyTests, mem_ofPred_eq, canonicalLoopCutPaths]
  constructor
  · rintro ⟨hCut, hLeft, hRight⟩
    refine ⟨⟨hLeft, hRight⟩, fun u j ↦ ?_⟩
    fin_cases u
    · exact (hCut j).1
    · exact (hCut j).2
  · rintro ⟨⟨hLeft, hRight⟩, hCut⟩
    exact ⟨fun j ↦ ⟨hCut 0 j, hCut 1 j⟩, hLeft, hRight⟩

theorem vacantPathPairSites_canonicalLoopCutPaths (b : Box) (T : Temperature)
    {I : Type*} [Fintype I] (z : I → Torus b.side) (R : ℝ) (p : CanonicalLoopSample b) :
    vacantPathPairSites b z R (canonicalLoopCutPaths b T p).2 =
      failedSites (fun i ↦ vacantSiteEvent b (T.val⁻¹ / 2) R (z i)) p := by
  ext i
  rw [vacantPathPairSites, mem_failedSites_iff, mem_failedSites_iff]
  rfl

end
end BoseEinstein
