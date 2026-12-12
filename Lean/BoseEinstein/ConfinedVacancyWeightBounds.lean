import BoseEinstein.HardSphereVacancyClassRatio
import BoseEinstein.ConfinedSingletonPositive
import BoseEinstein.SingletonFreeLaw
import BoseEinstein.TorusShellVolume

/-!
# Volume-uniform bounds on the confined singleton weight
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 900000 in
private theorem freeSingletonLoopMeasure_cut (b : Box) (t : ℝ)
    {E : Set (Torus b.side)} (hE : MeasurableSet E) :
    let P := singletonBranchPosition b t false (0 : Time)
    let μ := freeSingletonLoopMeasure b t
    μ (P ⁻¹' E) = (μ univ / ENNReal.ofReal b.volume) * ((volume : Measure (Torus b.side)) E) := by
  classical
  intro P μ
  let F : Torus b.side → ℝ≥0∞ := E.indicator 1
  have hF : Measurable F := measurable_const.indicator hE
  have hP : Measurable P := measurable_singletonBranchPosition b t false 0
  let G : LoopPathSample (b.withParticles 1) → ℝ≥0∞ := (P ⁻¹' E).indicator 1
  have hI : (fun η ↦ F (P η)) = G := by
    funext η
    by_cases hη : P η ∈ E <;> simp [F, G, hη]
  have h₁ : (∫⁻ η, G η ∂μ) = μ (P ⁻¹' E) := lintegral_indicator_one (hE.preimage hP)
  have h₂ : (∫⁻ x, F x) = (volume : Measure (Torus b.side)) E := lintegral_indicator_one hE
  have h := lintegral_freeSingletonLoopMeasure_position b t false 0 hF
  change (∫⁻ η, F (P η) ∂μ) = (μ univ / ENNReal.ofReal b.volume) * ∫⁻ x, F x at h
  rwa [hI, h₁, h₂] at h

private def cutVacancyBall (L : SideLength) (r : ℝ) : Set (Torus L) :=
  {x | torusDistance L x 0 ≤ r}

private theorem measurableSet_cutVacancyBall (L : SideLength) (r : ℝ) : MeasurableSet (cutVacancyBall L r) :=
  measurableSet_le (continuous_torusDistance_right L 0).measurable measurable_const

private theorem volume_cutVacancyBall_le (L : SideLength) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Torus L)) (cutVacancyBall L r) ≤ ENNReal.ofReal (4 * Real.pi * r ^ 3) := by
  have hEq : cutVacancyBall L r = {x | 0 ≤ torusDistance L 0 x ∧ torusDistance L 0 x ≤ r} := by
    ext x
    change torusDistance L x 0 ≤ r ↔ 0 ≤ torusDistance L 0 x ∧ torusDistance L 0 x ≤ r
    rw [torusDistance_comm L x 0]
    exact ⟨fun hx ↦ ⟨Real.sqrt_nonneg _, hx⟩, And.right⟩
  rw [hEq]
  have h := volume_torusShell_le L 0 (a := 0) (R := r) le_rfl hr
  rwa [show 4 * Real.pi * r ^ 2 * (r - 0) = 4 * Real.pi * r ^ 3 by ring] at h

set_option maxHeartbeats 1150000 in
private theorem confinedVacancyWeight_le_cutVolume (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) :
    let t := T.val⁻¹ / 2
    confinedVacancyWeight b a T ≤
      ((freeSingletonLoopMeasure b t univ).toReal / b.volume) * (4 * Real.pi * (a.val / 4) ^ 3) := by
  intro t
  let r := a.val / 4
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hr : 0 < r := div_pos a.property (by norm_num)
  let μ := freeSingletonLoopMeasure b t
  let _ : IsFiniteMeasure μ := freeSingletonLoopMeasure_isFinite b ht
  let P := singletonBranchPosition b t false (0 : Time)
  let E := cutVacancyBall b.side r
  let S := confinedSingletonEvent b t r 0
  have hSub : S ⊆ P ⁻¹' E := by
    intro η hη
    have hClose : torusDistance b.side (P η) 0 < r := hη.1 (mem_range_self (0 : Time)) 0
    exact hClose.le
  have hEq : μ (P ⁻¹' E) = (μ univ / ENNReal.ofReal b.volume) * ((volume : Measure (Torus b.side)) E) :=
    freeSingletonLoopMeasure_cut b t (measurableSet_cutVacancyBall b.side r)
  have hME : μ S ≤ μ (P ⁻¹' E) := measure_mono hSub
  have hR := ENNReal.toReal_mono (measure_ne_top μ (P ⁻¹' E)) hME
  rw [hEq, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal b.volume_pos.le] at hR
  have hV : ((volume : Measure (Torus b.side)) E).toReal ≤ 4 * Real.pi * r ^ 3 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (volume_cutVacancyBall_le b.side hr.le)
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * Real.pi * r ^ 3)] at h
    exact h
  exact hR.trans (mul_le_mul_of_nonneg_left hV (div_nonneg ENNReal.toReal_nonneg b.volume_pos.le))

set_option maxHeartbeats 850000 in
/-- A confined singleton has positive weight bounded above
independently of the volume. -/
theorem exists_uniform_confinedVacancyWeight_bounds (a : {a : ℝ // 0 < a}) (T : Temperature) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ b : Box, 1 ≤ b.side.val → 20 * a.val ≤ b.side.val →
      c ≤ confinedVacancyWeight b a T ∧ confinedVacancyWeight b a T ≤ C := by
  let t := T.val⁻¹ / 2
  let r := a.val / 4
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hr : 0 < r := div_pos a.property (by norm_num)
  obtain ⟨h, hh, hLower⟩ := exists_freeSingletonLoopMeasure_confined_lower ht hr
  obtain ⟨K, hK, hUpper⟩ := exists_freeSingletonLoopMeasure_univ_upper ht
  let c := (min h 1).toReal
  have hc : 0 < c := ENNReal.toReal_pos (lt_min hh zero_lt_one).ne'
    ((min_le_right h 1).trans_lt ENNReal.one_lt_top).ne
  let B := 4 * Real.pi * r ^ 3
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨c, K * B, hc, mul_pos hK hB, ?_⟩
  intro b hL hLarge
  let μ := freeSingletonLoopMeasure b t
  let _ : IsFiniteMeasure μ := freeSingletonLoopMeasure_isFinite b ht
  let S := confinedSingletonEvent b t r 0
  have hrL : r / 12 < b.side.val := by dsimp only [r]; linarith [a.property]
  have hS : c ≤ confinedVacancyWeight b a T :=
    ENNReal.toReal_mono (measure_ne_top μ S) ((min_le_left h 1).trans (hLower b hrL 0))
  have hK' : (μ univ).toReal / b.volume ≤ K := (div_le_iff₀ b.volume_pos).mpr (hUpper b hL)
  exact ⟨hS, (confinedVacancyWeight_le_cutVolume b a T).trans (mul_le_mul_of_nonneg_right hK' hB.le)⟩

end
end BoseEinstein
