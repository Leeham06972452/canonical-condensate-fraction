import BoseEinstein.VacancyPathPairObservables

/-!
# A positive conditional vacancy probability at every tested site
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

private theorem pathEndpoints_restrictConfigurationPath (b : Box) {k : ℕ}
    (e : Fin k → Fin b.particles) (f : ConfigurationPath b.particles b.side) :
    pathEndpoints (b.withParticles k) (restrictConfigurationPath b e f) =
      restrictEndpoints b e (pathEndpoints b f) := rfl

set_option maxHeartbeats 2200000 in
theorem exists_uniform_groupVacancyProbability_of_passedVacancyTests
    {a r gap t : ℝ} (ha : 0 < a) (hr : 0 < r) (hGap : 0 < gap) (hGa : gap ≤ a) (ht : 0 < t)
    (m : ℕ) (δ : ℝ → ℝ) (hδ : ∀ ε > 0, 0 < δ ε) :
    let R := (m + 12 : ℝ) * a
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ ∀ (b : Box), 1 ≤ b.side.val →
      2 * (3 * R + 3 * a) ≤ b.side.val / 2 →
      ∀ (G : VacancyGroups b) (σ : Equiv.Perm (Fin b.particles)) (x : LabelledEndpoints b)
        (ω : VacancyGroups.PathPair b) (i : Fin G.groups), i ∈ G.sites →
      G.radius i = 3 * R + 4 * a → ω ∈ VacancyGroups.admissible b a →
      pathEndpoints b ω.1 = x →
      pathEndpoints b ω.2 = (x.1, relabelConfiguration b σ x.2) →
      (∀ j, torusDistance b.side (G.center i) (x.1 j) ≤ 2 * R ↔ (G.labels.symm j).1 = i) →
      (x, ω) ∈ passedVacancyTests b (G.center i) a r gap m δ →
      let y := (x.1, relabelConfiguration b σ x.2)
      let S := G.flags (G.split ω)
      let Y := (G.flagSplit S ω).1
      ∃ hi : i ∈ S, q ≤ groupVacancyProbability (G.pinnedMeasure t x y i)
        (G.acceptance a S Y ⟨i, hi⟩) (G.vacancy a S Y ⟨i, hi⟩) := by
  classical
  intro R
  have hR : 0 ≤ R := mul_nonneg (by positivity) ha.le
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  obtain ⟨q, hq, hq₁, hUniform⟩ := exists_uniform_confinedGroup_periodVacancyProbability_ge
    ha hr (mul_nonneg (by norm_num : 0 ≤ (3 : ℝ)) hR) hGap ht m δ hδ
  refine ⟨q, hq, hq₁, ?_⟩
  intro b hSide hChart G σ x ω i hi hRadius hω hx hy hNear hTests y S Y
  let z := G.center i
  have hx₀ : ω.1 0 = x.1 := congrArg Prod.fst hx
  have hx₁ : ω.1 1 = x.2 := congrArg Prod.snd hx
  have hy₀ : ω.2 0 = x.1 := congrArg Prod.fst hy
  have hy₁ : ω.2 1 = relabelConfiguration b σ x.2 := congrArg Prod.snd hy
  have hLcut (j : Fin b.particles) : 3 * a ≤ torusDistance b.side z (ω.1 0 j) ∧
      3 * a ≤ torusDistance b.side z (ω.1 1 j) := by
    rw [hx₀, hx₁]
    exact ⟨(by linarith : 3 * a ≤ 4 * a).trans (hTests.1 j).1,
      (by linarith : 3 * a ≤ 4 * a).trans (hTests.1 j).2⟩
  have hRcut (j : Fin b.particles) : 3 * a ≤ torusDistance b.side z (ω.2 0 j) ∧
      3 * a ≤ torusDistance b.side z (ω.2 1 j) := by
    rw [hy₀, hy₁, relabelConfiguration_apply]
    exact ⟨(by linarith : 3 * a ≤ 4 * a).trans (hTests.1 j).1,
      (by linarith : 3 * a ≤ 4 * a).trans (hTests.1 (σ j)).2⟩
  have hLnear (j : Fin b.particles) :
      torusDistance b.side z (ω.1 0 j) ≤ 2 * R ↔ (G.labels.symm j).1 = i := by
    rw [hx₀]
    exact hNear j
  have hRnear (j : Fin b.particles) :
      torusDistance b.side z (ω.2 0 j) ≤ 2 * R ↔ (G.labels.symm j).1 = i := by
    rw [hy₀]
    exact hNear j
  have hLX := (G.regularGroup_of_passed_tests ha hGa m δ {i} i (Finset.mem_singleton_self i)
    hω.1 hTests.2.1 hLcut hLnear).1
  have hRX := (G.regularGroup_of_passed_tests ha hGa m δ {i} i (Finset.mem_singleton_self i)
    hω.2 hTests.2.2 hRcut hRnear).1
  have hiS : i ∈ S := G.mem_flags_of_regular ha m δ ω i hi hRadius hLX hRX
  refine ⟨hiS, ?_⟩
  have hL := G.regularGroup_of_passed_tests ha hGa m δ S i hiS hω.1 hTests.2.1 hLcut hLnear
  have hR' := G.regularGroup_of_passed_tests ha hGa m δ S i hiS hω.2 hTests.2.2 hRcut hRnear
  let B := b.withParticles (G.labelCount i)
  let n := outsideGroupLabelCount G.labelCount S
  let C := b.withParticles n
  let X₀ := restrictConfigurationPath b (G.groupLabels i) ω.1
  let X₁ := restrictConfigurationPath b (G.groupLabels i) ω.2
  let Y₀ := restrictConfigurationPath b (G.exteriorLabels S) ω.1
  let Y₁ := restrictConfigurationPath b (G.exteriorLabels S) ω.2
  let U := {w | 2 * a < torusDistance b.side w z}
  let AX := pathsPositionsIn B U
  let AY := pathsPositionsIn C U
  have hY : G.exteriorPaths S Y = (Y₀, Y₁) := G.exteriorPaths_flagSplit S ω
  have hExt (f : ConfigurationPath n b.side)
      (hf : ∀ s j, ((m : ℝ) + 14) * a ≤ torusDistance b.side z (f s j)) : f ∈ AY := by
    rintro _ ⟨s, rfl⟩ j
    change 2 * a < torusDistance b.side (f s j) z
    rw [torusDistance_comm]
    have h := mul_nonneg hm ha.le
    nlinarith [hf s j]
  have hV : G.vacancy a S Y ⟨i, hiS⟩ = AX ×ˢ AX := by
    have hYY : G.exteriorPaths S Y ∈ AY ×ˢ AY := by
      rw [hY]
      exact ⟨hExt Y₀ hL.2.1, hExt Y₁ hR'.2.1⟩
    change (if G.exteriorPaths S Y ∈ AY ×ˢ AY then AX ×ˢ AX else ∅) = AX ×ˢ AX
    exact ite_eq_left hYY
  have hP₀ : pathEndpoints B X₀ = restrictEndpoints b (G.groupLabels i) x :=
    (pathEndpoints_restrictConfigurationPath b (G.groupLabels i) ω.1).trans (congrArg _ hx)
  have hP₁ : pathEndpoints B X₁ = restrictEndpoints b (G.groupLabels i) y :=
    (pathEndpoints_restrictConfigurationPath b (G.groupLabels i) ω.2).trans (congrArg _ hy)
  have hP : G.pinnedMeasure t x y i =
      (freePinnedPathLaw B t (pathEndpoints B X₀)).prod
        (freePinnedPathLaw B t (pathEndpoints B X₁)) := by
    rw [hP₀, hP₁]
    rfl
  have hA : G.acceptance a S Y ⟨i, hiS⟩ =
      pairedConfinedGroupAcceptance B a (3 * R + 4 * a) z (Y₀, Y₁) := by
    change pairedConfinedGroupAcceptance B a (G.radius i) z (G.exteriorPaths S Y) = _
    rw [hRadius, hY]
  rw [hP, hA, hV]
  have hChartB : 2 * (3 * R + 3 * a) ≤ B.side.val / 2 := hChart
  have hSideB : 1 ≤ B.side.val := hSide
  have hTube := hUniform B hSideB hChartB n z ![X₀, X₁] ![Y₀, Y₁] (by
      intro j
      fin_cases j
      · exact hL.1
      · exact hR'.1) (by
      intro j
      fin_cases j
      · exact hL.2.1
      · exact hR'.2.1) (by
      intro j
      fin_cases j
      · exact hL.2.2
      · exact hR'.2.2)
  exact hTube

end
end BoseEinstein
