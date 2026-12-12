import BoseEinstein.CanonicalVacancyHalves
import BoseEinstein.VacancyDefectMeasurability
import BoseEinstein.VacancySiteCounting

/-!
# Many sites pass the path and cut tests in the canonical loop
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology

noncomputable section

/-- A site fails one of the local tests on either half of the loop. -/
def loopVacancyPathDefect (b : Box) (T : Temperature) (z : Torus b.side)
    (a r gap : ℝ) (m : ℕ) (δ : ℝ → ℝ) : Set (CanonicalLoopSample b) :=
  let F := ⋃ i, vacancyPathDefects b z a r gap m δ i
  (canonicalLoopHalfPath b T false) ⁻¹' F ∪ (canonicalLoopHalfPath b T true) ⁻¹' F

theorem measurableSet_loopVacancyPathDefect (b : Box) (T : Temperature) (z : Torus b.side)
    (a r gap : ℝ) (m : ℕ) (δ : ℝ → ℝ) : MeasurableSet (loopVacancyPathDefect b T z a r gap m δ) := by
  have hF : MeasurableSet (⋃ i, vacancyPathDefects b z a r gap m δ i) :=
    MeasurableSet.iUnion (measurableSet_vacancyPathDefects b z a r gap m δ)
  exact (hF.preimage (measurable_canonicalLoopHalfPath b T false)).union
    (hF.preimage (measurable_canonicalLoopHalfPath b T true))

private theorem measureReal_loopVacancyPathDefect_le (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (z : Torus b.side) (a r gap : ℝ) (m : ℕ) (δ : ℝ → ℝ) :
    (canonicalLoopMeasure b v T).real (loopVacancyPathDefect b T z a r gap m δ) ≤
      2 * (canonicalHalfPathMeasure b v T).real (⋃ i, vacancyPathDefects b z a r gap m δ i) := by
  let μ := canonicalLoopMeasure b v T
  let ν := canonicalHalfPathMeasure b v T
  let F := ⋃ i, vacancyPathDefects b z a r gap m δ i
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  have hF : MeasurableSet F := MeasurableSet.iUnion (measurableSet_vacancyPathDefects b z a r gap m δ)
  have h (j : Bool) : μ.real (canonicalLoopHalfPath b T j ⁻¹' F) = ν.real F :=
    congrArg ENNReal.toReal ((measurePreserving_canonicalLoopHalfPath b v T j).measure_preimage
      hF.nullMeasurableSet)
  change μ.real ((canonicalLoopHalfPath b T false) ⁻¹' F ∪ (canonicalLoopHalfPath b T true) ⁻¹' F) ≤ _
  calc
    _ ≤ μ.real ((canonicalLoopHalfPath b T false) ⁻¹' F) + μ.real ((canonicalLoopHalfPath b T true) ⁻¹' F) :=
      measureReal_union_le _ _
    _ = _ := by rw [h false, h true, two_mul]

/-- Sites passing the path tests on both halves and the two cut tests. -/
def canonicalGoodVacancySites (b : Box) (T : Temperature) {I : Type*} [Fintype I] (z : I → Torus b.side)
    (a r gap : ℝ) (m : ℕ) (δ : ℝ → ℝ) (p : CanonicalLoopSample b) : Finset I := by
  classical
  exact Finset.univ \
    (failedSites (fun i ↦ loopVacancyPathDefect b T (z i) a r gap m δ) p ∪
      sitesNearCutPositions b z a ![p.2.1.1, p.2.1.2])

set_option maxHeartbeats 1200000 in
private theorem measureReal_fewGoodVacancySites_le (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {I : Type*} [Fintype I] [Nonempty I] (z : I → Torus b.side)
    (a r gap : ℝ) (m : ℕ) (δ : ℝ → ℝ)
    (hSep : ∀ i j, i ≠ j → 8 * a ≤ torusDistance b.side (z i) (z j))
    (hN : 8 * b.particles ≤ Fintype.card I) {ε : ℝ} (hε : 0 ≤ ε)
    (hDefect : ∀ i, (canonicalLoopMeasure b v T).real (loopVacancyPathDefect b T (z i) a r gap m δ) ≤ ε) :
    (canonicalLoopMeasure b v T).real
      {p | ((canonicalGoodVacancySites b T z a r gap m δ p).card : ℝ) < (Fintype.card I : ℝ) / 2} ≤ 4 * ε := by
  classical
  let μ := canonicalLoopMeasure b v T
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let A (i : I) := loopVacancyPathDefect b T (z i) a r gap m δ
  let P := {p : CanonicalLoopSample b | ((canonicalGoodVacancySites b T z a r gap m δ p).card : ℝ) <
    (Fintype.card I : ℝ) / 2}
  let Q := {p : CanonicalLoopSample b | (Fintype.card I : ℝ) / 4 ≤ ((failedSites A p).card : ℝ)}
  have hSub : P ⊆ Q := by
    intro p hp
    let D := failedSites A p
    let E := sitesNearCutPositions b z a ![p.2.1.1, p.2.1.2]
    have hE : E.card ≤ 2 * b.particles := card_sitesNearCutPositions_le b z a _ hSep
    have hUn : (D ∪ E).card ≤ D.card + E.card := Finset.card_union_le D E
    have hCard : (Finset.univ \ (D ∪ E)).card + (D ∪ E).card = Fintype.card I :=
      (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (D ∪ E))).trans Finset.card_univ
    have hER : (E.card : ℝ) ≤ 2 * (b.particles : ℝ) := by exact_mod_cast hE
    have hUnR : ((D ∪ E).card : ℝ) ≤ (D.card : ℝ) + (E.card : ℝ) := by exact_mod_cast hUn
    have hCardR : ((Finset.univ \ (D ∪ E)).card : ℝ) + ((D ∪ E).card : ℝ) = (Fintype.card I : ℝ) := by
      exact_mod_cast hCard
    have hNR : 8 * (b.particles : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast hN
    change ((Finset.univ \ (D ∪ E)).card : ℝ) < (Fintype.card I : ℝ) / 2 at hp
    change (Fintype.card I : ℝ) / 4 ≤ (D.card : ℝ)
    linarith
  have hI : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hQ := measureReal_failedSites_ge_le μ A (q := (Fintype.card I : ℝ) / 4)
    (fun i ↦ measurableSet_loopVacancyPathDefect b T (z i) a r gap m δ) hε (div_pos hI (by norm_num)) hDefect
  calc
    _ ≤ μ.real Q := measureReal_mono hSub
    _ ≤ (Fintype.card I : ℝ) * ε / ((Fintype.card I : ℝ) / 4) := hQ
    _ = 4 * ε := by field_simp [hI.ne']

set_option maxHeartbeats 1400000 in
/-- On a dilute separated grid, at least half the sites pass all tests
on the two half paths and cuts with probability arbitrarily close to one. -/
theorem exists_uniform_many_canonicalGoodVacancySites
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D θ : ℝ}
    (hD : 0 < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) (hθ : 0 < θ) :
    ∃ (m : ℕ) (r gap : ℝ) (δ : ℝ → ℝ), 0 < r ∧ r ≤ a.val ∧ 0 < gap ∧ gap ≤ a.val ∧
      (∀ η > 0, 0 < δ η) ∧ ∀ (b : Box), 20 * a.val ≤ b.side.val →
        1 ≤ b.side.val → 2 * (6 * ((m + 12 : ℝ) * a.val)) ≤ b.side.val / 2 →
        (b.particles : ℝ) ≤ D * b.volume → ∀ (I : Type) [Fintype I] [Nonempty I] (z : I → Torus b.side),
        (∀ i j, i ≠ j → 8 * a.val ≤ torusDistance b.side (z i) (z j)) →
        8 * b.particles ≤ Fintype.card I →
        (canonicalLoopMeasure b (.hardSphere a) T).real
          {p | ((canonicalGoodVacancySites b T z a.val r gap m δ p).card : ℝ) <
            (Fintype.card I : ℝ) / 2} < θ := by
  have hθ' : 0 < θ / 16 := div_pos hθ (by norm_num)
  obtain ⟨m, r, gap, δ, hr, hra, hGap, hGa, hδ, hPath⟩ :=
    exists_uniform_canonicalVacancyPathDefects_small a T hD hDilute hθ'
  refine ⟨m, r, gap, δ, hr, hra, hGap, hGa, hδ, ?_⟩
  intro b hSide hL hChart hN I _ _ z hSep hGrid
  have hZ : 0 < interactionPartitionFunction b (.hardSphere a) T :=
    hardSpherePartitionFunction_pos_of_dilute_density b a T hDilute hSide hN
  have hDefect (i : I) :
      (canonicalLoopMeasure b (.hardSphere a) T).real (loopVacancyPathDefect b T (z i) a.val r gap m δ) ≤ θ / 8 := by
    have h := measureReal_loopVacancyPathDefect_le b (.hardSphere a) T hZ (z i) a.val r gap m δ
    linarith [hPath b (z i) hSide hL hChart hN]
  exact (measureReal_fewGoodVacancySites_le b (.hardSphere a) T hZ z a.val r gap m δ hSep hGrid
    (div_nonneg hθ.le (by norm_num)) hDefect).trans_lt (by linarith)

end
end BoseEinstein
