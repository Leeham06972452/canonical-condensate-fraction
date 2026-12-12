import BoseEinstein.OverlapMoment
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Coincidence moments from joint inclusion bounds

A joint bound for prescribed coincidences controls the exponential
moment of their number. This is applied to the conditional overlap of
two assignments along the drawn paths.
-/

namespace BoseEinstein

open MeasureTheory Set Filter

noncomputable section

/-- The number of events in the prescribed finite family that occur. -/
def coincidenceCount {Ω I : Type*} (R : Finset I) (A : I → Set Ω) (ω : Ω) : ℕ := by
  classical
  exact (R.filter fun i ↦ ω ∈ A i).card

set_option maxHeartbeats 450000 in
/-- The overlap factor from the common labels has exponential moment
bounded by the number of candidate coincidences and their inclusion bound. -/
theorem integral_pow_coincidenceCount_le {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (R : Finset I) (A : I → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    {q G : ℝ} (hq : 0 ≤ q) (hG : 1 ≤ G)
    (hJoint : ∀ S ⊆ R, μ.real (⋂ i ∈ S, A i) ≤ q ^ S.card) :
    (∫ ω, G ^ coincidenceCount R A ω ∂μ) ≤ Real.exp (q * (G - 1) * (R.card : ℝ)) := by
  classical
  let J (S : Finset I) : Set Ω := ⋂ i ∈ S, A i
  let d := G - 1
  let V (S : Finset I) := (J S).indicator (fun _ ↦ d ^ S.card)
  have hd : 0 ≤ d := sub_nonneg.mpr hG
  have hJ (S : Finset I) : MeasurableSet (J S) := MeasurableSet.biInter S.finite_toSet.countable (fun i _ ↦ hA i)
  have hV (S : Finset I) : Integrable (V S) μ := (integrable_const _).indicator (hJ S)
  have hEach (ω : Ω) (S : Finset I) :
      (∏ i ∈ S, if ω ∈ A i then d else 0) = V S ω := by
    by_cases h : ∀ i ∈ S, ω ∈ A i
    · have hw : ω ∈ J S := by simpa only [J, mem_iInter] using h
      rw [show V S ω = d ^ S.card from indicator_of_mem hw _]
      calc
        _ = ∏ _i ∈ S, d := Finset.prod_congr rfl (fun i hi ↦ ite_eq_left (h i hi))
        _ = _ := Finset.prod_const _
    · have hw : ω ∉ J S := by simpa only [J, mem_iInter] using h
      rw [show V S ω = 0 from indicator_of_notMem hw _]
      push Not at h
      obtain ⟨i, hi, hw⟩ := h
      exact Finset.prod_eq_zero hi (ite_eq_right hw)
  have hExpand (ω : Ω) : G ^ coincidenceCount R A ω = ∑ S ∈ R.powerset, V S ω := by
    unfold coincidenceCount
    rw [← Finset.prod_const, Finset.prod_filter]
    calc
      _ = ∏ i ∈ R, (1 + if ω ∈ A i then d else 0) := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases h : ω ∈ A i
        · simp only [h, ite_true, d]
          ring
        · simp only [h, ite_false, add_zero]
      _ = ∑ S ∈ R.powerset, ∏ i ∈ S, if ω ∈ A i then d else 0 := Finset.prod_one_add _
      _ = _ := Finset.sum_congr rfl (fun S _ ↦ hEach ω S)
  calc
    _ = ∑ S ∈ R.powerset, d ^ S.card * μ.real (J S) := by
      simp_rw [hExpand]
      rw [integral_finsetSum _ (fun S _ ↦ hV S)]
      apply Finset.sum_congr rfl
      intro S _
      rw [show V S = (J S).indicator (fun _ ↦ d ^ S.card) from rfl,
        integral_indicator_const _ (hJ S), smul_eq_mul, mul_comm]
    _ ≤ ∑ S ∈ R.powerset, (q * d) ^ S.card := by
      apply Finset.sum_le_sum
      intro S hS
      rw [mul_pow, mul_comm (q ^ S.card)]
      exact mul_le_mul_of_nonneg_left (hJoint S (Finset.mem_powerset.mp hS)) (pow_nonneg hd _)
    _ = (1 + q * d) ^ R.card := by
      rw [← Finset.prod_const, Finset.prod_one_add]
      exact Finset.sum_congr rfl (fun S _ ↦ (Finset.prod_const _).symm)
    _ ≤ Real.exp (q * d * (R.card : ℝ)) := by
      rw [mul_comm (q * d) (R.card : ℝ), Real.exp_nat_mul]
      have hExp : 1 + q * d ≤ Real.exp (q * d) := by linarith [Real.add_one_le_exp (q * d)]
      exact pow_le_pow_left₀ (by positivity) hExp _

end
end BoseEinstein
