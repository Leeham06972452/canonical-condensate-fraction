import BoseEinstein.Model
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# An inward orthant of a cube
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Function

noncomputable section

/-- The usual Euclidean length in product coordinates. -/
def positionDisplacementNorm (x : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin 3, x j ^ 2)

theorem continuous_positionDisplacementNorm : Continuous positionDisplacementNorm :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ (fun i _ ↦ (continuous_apply i).pow 2))

theorem coordinate_abs_le_positionDisplacementNorm (x : Fin 3 → ℝ) (j : Fin 3) :
    |x j| ≤ positionDisplacementNorm x := by
  have h : (x j) ^ 2 ≤ ∑ i : Fin 3, (x i) ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ j)
  simpa only [positionDisplacementNorm, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h

/-- An open coordinate orthant, with `true` choosing the positive side. -/
def positionOrthant (s : Fin 3 → Bool) : Set (Fin 3 → ℝ) :=
  {x | ∀ i, if s i then 0 < x i else x i < 0}

theorem measurableSet_positionOrthant (s : Fin 3 → Bool) : MeasurableSet (positionOrthant s) := by
  change MeasurableSet {x : Fin 3 → ℝ | ∀ i, if s i then 0 < x i else x i < 0}
  rw [show {x : Fin 3 → ℝ | ∀ i, if s i then 0 < x i else x i < 0} =
      ⋂ i : Fin 3, {x : Fin 3 → ℝ | if s i then 0 < x i else x i < 0} by ext x; simp]
  refine MeasurableSet.iInter (fun j ↦ ?_)
  cases h : s j
  · simpa only [h, Bool.false_eq_true, ite_false] using measurableSet_lt (measurable_pi_apply j) measurable_const
  · simpa only [h, ite_true] using measurableSet_lt measurable_const (measurable_pi_apply j)

private theorem positionOrthant_disjoint : Pairwise (Disjoint on positionOrthant) := by
  intro s t hst
  obtain ⟨j, hj⟩ : ∃ j, s j ≠ t j := by
    by_contra! h
    exact hst (funext h)
  refine Set.disjoint_left.2 (fun x hs ht ↦ ?_)
  have hs' := hs j
  have ht' := ht j
  cases hS : s j <;> cases hT : t j <;> simp_all <;> linarith

private theorem volume_coordinatePlane_eq_zero (j : Fin 3) :
    (volume : Measure (Fin 3 → ℝ)) {x | x j = 0} = 0 := by
  classical
  let s (i : Fin 3) : Set ℝ := if i = j then {0} else univ
  have hSet : {x : Fin 3 → ℝ | x j = 0} = Set.pi univ s := by
    ext x
    constructor
    · intro hx i _
      change x j = 0 at hx
      by_cases hi : i = j
      · subst i
        simpa only [s, ite_eq_left rfl, mem_singleton_iff] using hx
      · simp only [s, ite_eq_right hi, mem_univ]
    · intro hx
      have h := hx j (mem_univ j)
      change x j = 0
      simpa only [s, ite_eq_left rfl, mem_singleton_iff] using h
  rw [hSet, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [s])

private theorem positionOrthants_ae_cover :
    (⋃ s : Fin 3 → Bool, positionOrthant s) ∈ ae (volume : Measure (Fin 3 → ℝ)) := by
  classical
  have hPlane (j : Fin 3) : ∀ᵐ x : Fin 3 → ℝ ∂volume, x j ≠ 0 := by
    apply ae_iff.2
    simpa only [not_not] using volume_coordinatePlane_eq_zero j
  filter_upwards [ae_all_iff.2 hPlane] with x hx
  let s (j : Fin 3) := decide (0 < x j)
  refine Set.mem_iUnion.2 ⟨s, fun j ↦ ?_⟩
  by_cases h : 0 < x j
  · simp [s, h]
  · have h' : x j < 0 := lt_of_le_of_ne (not_lt.1 h) (hx j)
    simpa only [s, decide_eq_true_eq, h, ite_false] using h'

private def changeOrthantSign (s : Fin 3 → Bool) (x : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  if s j then x j else -x j

private theorem changeOrthantSign_preserving (s : Fin 3 → Bool) :
    MeasurePreserving (changeOrthantSign s) (volume : Measure (Fin 3 → ℝ)) volume := by
  unfold changeOrthantSign
  apply volume_preserving_pi (f := fun j (r : ℝ) ↦ if s j then r else -r)
  intro j
  cases h : s j
  · simpa only [h, Bool.false_eq_true, ite_false] using Measure.measurePreserving_neg (volume : Measure ℝ)
  · exact MeasurePreserving.id (volume : Measure ℝ)

private theorem positionDisplacementNorm_changeOrthantSign (s : Fin 3 → Bool) (x : Fin 3 → ℝ) :
    positionDisplacementNorm (changeOrthantSign s x) = positionDisplacementNorm x := by
  unfold positionDisplacementNorm
  apply congrArg Real.sqrt
  exact Finset.sum_congr rfl (fun i _ ↦ by
    unfold changeOrthantSign
    split <;> simp only [neg_sq])

private theorem changeOrthantSign_mem_positive_iff (s : Fin 3 → Bool) (x : Fin 3 → ℝ) :
    changeOrthantSign s x ∈ positionOrthant (fun _ ↦ true) ↔ x ∈ positionOrthant s := by
  change (∀ i, 0 < changeOrthantSign s x i) ↔ ∀ i, if s i then 0 < x i else x i < 0
  refine forall_congr' (fun i ↦ ?_)
  unfold changeOrthantSign
  split <;> simp only [neg_pos]

set_option maxHeartbeats 1250000 in
/-- Each orthant carries one eighth of the mass of a radial density. -/
theorem lintegral_positionOrthant_radial (s : Fin 3 → Bool) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    8 * (∫⁻ x in positionOrthant s, f (positionDisplacementNorm x)) =
      ∫⁻ x, f (positionDisplacementNorm x) := by
  let F (x : Fin 3 → ℝ) := f (positionDisplacementNorm x)
  have hF : Measurable F := hf.comp continuous_positionDisplacementNorm.measurable
  have hOrth (t : Fin 3 → Bool) :
      (∫⁻ x in positionOrthant t, F x) = ∫⁻ x in positionOrthant (fun _ ↦ true), F x := by
    let A := positionOrthant (fun _ ↦ true)
    have hA : MeasurableSet A := measurableSet_positionOrthant _
    have h := (changeOrthantSign_preserving t).lintegral_comp (hF.indicator hA)
    have heq (x : Fin 3 → ℝ) : A.indicator F (changeOrthantSign t x) = (positionOrthant t).indicator F x := by
      have hM := changeOrthantSign_mem_positive_iff t x
      by_cases hx : x ∈ positionOrthant t
      · rw [indicator_of_mem (hM.2 hx), indicator_of_mem hx]
        exact congrArg f (positionDisplacementNorm_changeOrthantSign t x)
      · rw [indicator_of_notMem (fun h ↦ hx (hM.1 h)), indicator_of_notMem hx]
    simp_rw [heq] at h
    rwa [lintegral_indicator (measurableSet_positionOrthant t), lintegral_indicator hA] at h
  have hUnion := lintegral_iUnion (μ := volume) measurableSet_positionOrthant positionOrthant_disjoint F
  have hCover : (volume : Measure (Fin 3 → ℝ)).restrict (⋃ i, positionOrthant i) = volume :=
    Measure.restrict_eq_self_of_ae_mem positionOrthants_ae_cover
  rw [hCover] at hUnion
  change 8 * (∫⁻ x in positionOrthant s, F x) = ∫⁻ x, F x
  rw [hUnion, tsum_fintype]
  simp only [hOrth, Finset.sum_const, Finset.card_univ, Fintype.card_pi_const, Fintype.card_bool,
    nsmul_eq_mul]
  norm_num

/-- A cube contains the inward orthant within half its side, as seen
from every point of the cube. -/
theorem inwardOrthant_add_mem_closedCube (o y z : Fin 3 → ℝ) {l R : ℝ}
    (hy : ∀ i, o i ≤ y i ∧ y i ≤ o i + l) (hR : R ≤ l / 2)
    (hz : positionDisplacementNorm z ≤ R)
    (hSign : z ∈ positionOrthant (fun j ↦ decide (y j ≤ o j + l / 2))) :
    ∀ i, o i ≤ y i + z i ∧ y i + z i ≤ o i + l := by
  intro i
  have hz₀ := (coordinate_abs_le_positionDisplacementNorm z i).trans hz
  have hB := abs_le.1 hz₀
  have hs := hSign i
  by_cases hi : y i ≤ o i + l / 2
  · have hz' : 0 < z i := by simpa only [decide_eq_true_eq, hi, ite_true] using hs
    exact ⟨by linarith only [(hy i).1, hz'], by linarith only [hi, hR, hB.2]⟩
  · have hz' : z i < 0 := by simpa only [decide_eq_true_eq, hi, ite_false] using hs
    exact ⟨by linarith only [lt_of_not_ge hi, hR, hB.1], by linarith only [(hy i).2, hz']⟩

end
end BoseEinstein
