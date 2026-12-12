import BoseEinstein.VacancyConfinedGroupLaw

/-!
# Jointly measurable group acceptance with the exterior as a parameter
-/

namespace BoseEinstein

open Set MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1100000 in
/-- Separation from exterior paths is jointly measurable in both
the exterior and the candidate group. -/
theorem measurableSet_pathsSeparatedFrom_joint (b : Box) (n : ℕ) (a : ℝ) :
    MeasurableSet {p : ConfigurationPath n b.side × ConfigurationPath b.particles b.side |
      p.2 ∈ pathsSeparatedFrom b a p.1} := by
  let X := Configuration b
  let Y := OAI.HardSphere.Configuration n b.side
  let Ω := ConfigurationPath n b.side × ConfigurationPath b.particles b.side
  let T (p : Ω) : C(Time, X × Y) := p.2.prodMk p.1
  let D := {p : X × Y | ∀ i j, a < torusDistance b.side (p.1 i) (p.2 j)}
  have hD : IsOpen D := by
    have hEq : D = ⋂ i : Fin b.particles, ⋂ j : Fin n, {p : X × Y | a < torusDistance b.side (p.1 i) (p.2 j)} := by
      ext p
      simp only [D, mem_ofPred_eq, mem_iInter]
    rw [hEq]
    refine isOpen_iInter_of_finite (fun i ↦ isOpen_iInter_of_finite (fun j ↦ ?_))
    let d (p : Torus b.side × Torus b.side) := torusDistance b.side p.1 p.2
    have hd : Continuous d := BoseEinstein.continuous_torusDistance b.side
    have hF : Continuous (fun p : X × Y ↦ (p.1 i, p.2 j)) :=
      ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply j).comp continuous_snd)
    change IsOpen {p : X × Y | a < d (p.1 i, p.2 j)}
    exact isOpen_lt continuous_const (hd.comp hF)
  have hT : Continuous T := by
    refine ContinuousMap.continuous_of_continuous_uncurry T ?_
    change Continuous (fun p : Ω × Time ↦ (p.1.2 p.2, p.1.1 p.2))
    exact (continuous_fst.snd.eval continuous_snd).prodMk (continuous_fst.fst.eval continuous_snd)
  have hEq : {p : Ω | p.2 ∈ pathsSeparatedFrom b a p.1} =
      T ⁻¹' {f : C(Time, X × Y) | Set.range f ⊆ D} := by
    ext p
    change (∀ s i j, a < torusDistance b.side (p.2 s i) (p.1 s j)) ↔ Set.range (T p) ⊆ D
    constructor
    · rintro h _ ⟨s, rfl⟩
      exact h s
    · intro h s i j
      exact h (mem_range_self s) i j
  rw [hEq]
  exact (ContinuousMap.isOpen_setOfPred_range_subset hD).measurableSet.preimage hT.measurable

theorem measurableSet_confinedVacancyGroupAcceptance_joint (b : Box) (n : ℕ) (a R : ℝ) (z : Torus b.side) :
    MeasurableSet {p : ConfigurationPath n b.side × ConfigurationPath b.particles b.side |
      p.2 ∈ confinedVacancyGroupAcceptance b a R z p.1} := by
  let X := ConfigurationPath n b.side
  let Y := ConfigurationPath b.particles b.side
  let U := {x : Torus b.side | torusDistance b.side x z < R}
  have hS : Measurable (Prod.snd : X × Y → Y) := measurable_snd
  have hU : IsOpen U := isOpen_lt (continuous_torusDistance_right b.side z) continuous_const
  exact (hS (staysAllowed_open b.particles b.side a).measurableSet).inter
    ((hS (measurableSet_pathsPositionsIn b hU)).inter (measurableSet_pathsSeparatedFrom_joint b n a))

/-- Acceptance of a confined group on both halves against the same
fixed pair of exterior branches. -/
def pairedConfinedGroupAcceptance (b : Box) {n : ℕ} (a R : ℝ) (z : Torus b.side)
    (Y : ConfigurationPath n b.side × ConfigurationPath n b.side) :
    Set (ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side) :=
  confinedVacancyGroupAcceptance b a R z Y.1 ×ˢ confinedVacancyGroupAcceptance b a R z Y.2

theorem measurableSet_pairedConfinedGroupAcceptance_joint (b : Box) (n : ℕ) (a R : ℝ) (z : Torus b.side) :
    MeasurableSet {p : (ConfigurationPath n b.side × ConfigurationPath n b.side) ×
      (ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side) |
      p.2 ∈ pairedConfinedGroupAcceptance b a R z p.1} := by
  let E := {p : ConfigurationPath n b.side × ConfigurationPath b.particles b.side |
    p.2 ∈ confinedVacancyGroupAcceptance b a R z p.1}
  have hE : MeasurableSet E := measurableSet_confinedVacancyGroupAcceptance_joint b n a R z
  exact ((measurable_fst.fst.prodMk measurable_snd.fst) hE).inter
    ((measurable_fst.snd.prodMk measurable_snd.snd) hE)

/-- A confined group's site is vacant only when both group branches
and both exterior branches avoid the insertion ball. -/
def pairedConfinedGroupVacancy (b : Box) {n : ℕ} (a : ℝ) (z : Torus b.side)
    (Y : ConfigurationPath n b.side × ConfigurationPath n b.side) :
    Set (ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side) := by
  classical
  let U := {x | 2 * a < torusDistance b.side x z}
  exact if Y ∈ pathsPositionsIn (b.withParticles n) U ×ˢ pathsPositionsIn (b.withParticles n) U
    then pathsPositionsIn b U ×ˢ pathsPositionsIn b U else ∅

theorem measurableSet_pairedConfinedGroupVacancy_joint (b : Box) (n : ℕ) (a : ℝ) (z : Torus b.side) :
    MeasurableSet {p : (ConfigurationPath n b.side × ConfigurationPath n b.side) ×
      (ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side) |
      p.2 ∈ pairedConfinedGroupVacancy b a z p.1} := by
  classical
  let U := {x | 2 * a < torusDistance b.side x z}
  let A := pathsPositionsIn (b.withParticles n) U
  let B := pathsPositionsIn b U
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_torusDistance_right b.side z)
  have hA : MeasurableSet A := measurableSet_pathsPositionsIn (b.withParticles n) hU
  have hB : MeasurableSet B := measurableSet_pathsPositionsIn b hU
  have hEq : {p : (ConfigurationPath n b.side × ConfigurationPath n b.side) ×
      (ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side) |
      p.2 ∈ pairedConfinedGroupVacancy b a z p.1} = (A ×ˢ A) ×ˢ (B ×ˢ B) := by
    ext p
    change p.2 ∈ (if p.1 ∈ A ×ˢ A then B ×ˢ B else ∅) ↔ p ∈ (A ×ˢ A) ×ˢ (B ×ˢ B)
    by_cases hp : p.1 ∈ A ×ˢ A <;> simp [hp]
  rw [hEq]
  exact (hA.prod hA).prod (hB.prod hB)

end
end BoseEinstein
