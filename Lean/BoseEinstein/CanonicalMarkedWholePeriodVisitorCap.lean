import BoseEinstein.CanonicalMarkedJointVisitorCap
import BoseEinstein.CanonicalVacancyHalves

/-! # Visitor counts for both elementary pieces of the canonical period -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private meshVisitorWeight measurable_meshVisitorWeight sum_pathVisitedSites_card_eq
  from BoseEinstein.CanonicalMarkedJointVisitorCap

noncomputable section

/-- Swap the two physical branches while retaining the mark variables. -/
def canonicalMarkedSwapBranches (b : Box) :=
  Prod.map (swapCanonicalLoopBranches b) (id : (Fin b.particles → Bool) → (Fin b.particles → Bool))

theorem measurePreserving_canonicalMarkedSwapBranches (b : Box) (v : Interaction) (T : Temperature)
    (α : Icc (0 : ℝ) 1) : MeasurePreserving (canonicalMarkedSwapBranches b)
      (canonicalMarkedLoopMeasure b v T α) (canonicalMarkedLoopMeasure b v T α) := by
  have : IsFiniteMeasure (canonicalLoopMeasure b v T) := by
    constructor
    have ht : 0 < T.val⁻¹ / 2 := div_pos (inv_pos.mpr T.property) (by positivity)
    rw [canonicalLoopMeasure, Measure.smul_apply, smul_eq_mul, permutationLoopMeasure_univ b v ht,
      ← interactionPartitionFunction_eq_symmetrizedCycleTrace b v T]
    by_cases hz : ENNReal.ofReal (interactionPartitionFunction b v T) = 0
    · simp [hz]
    · rw [ENNReal.inv_mul_cancel hz ENNReal.ofReal_ne_top]
      exact ENNReal.one_lt_top
  have : IsProbabilityMeasure (MarkedSegment.markLaw α : Measure (Fin b.particles → Bool)) := by
    unfold MarkedSegment.markLaw
    infer_instance
  exact (measurePreserving_swapCanonicalLoopBranches b v T).prod (MeasurePreserving.id (MarkedSegment.markLaw α))

theorem canonicalMarkedFirstHalf_swap (b : Box) (T : Temperature)
    (p : CanonicalLoopSample b × (Fin b.particles → Bool)) :
    canonicalMarkedFirstHalf b T (canonicalMarkedSwapBranches b p) = canonicalLoopHalfPath b T true p.1 := rfl

/-- Count both physical elementary pieces that visit each tested ball.
No independence of the two halves is required by the upper tail. -/
theorem exists_uniform_canonicalMarkedHardSphere_wholePeriodVisitorCap_le
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D : ℝ}
    (hD : 0 < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (b : Box), 20 * a.val ≤ b.side.val → 1 ≤ b.side.val →
      (b.particles : ℝ) ≤ D * b.volume → ∀ (α : Icc (0 : ℝ) 1) {m : ℕ}, 0 < m →
      ∀ (S : Finset (GoodSiteRouting.Child m)) (center : GoodSiteRouting.Child m → Torus b.side),
      (∀ i ∈ S, center i ∈ torusMeshCell b.side i) → ∀ (q : ℕ) {R : ℝ},
      0 ≤ R → 2 * (R + 3) < (q : ℝ) * torusMeshWidth b.side m → ∀ (k : ℕ),
      canonicalMarkedLoopMeasure b (.hardSphere a) T α
        {p | ∀ i ∈ S, k ≤ (canonicalHalfTestedLabels b {ω | pathVisitsBall b.side R (center i) 0 ω}
          (canonicalLoopHalfPath b T false p.1)).card +
          (canonicalHalfTestedLabels b {ω | pathVisitsBall b.side R (center i) 0 ω}
            (canonicalLoopHalfPath b T true p.1)).card} ≤
        2 * ENNReal.ofReal (Real.exp ((S.card : ℝ) * (A * (1 + R) ^ 3 -
          (k : ℝ) / (4 * (↑((2 * q + 1) ^ 3 : ℕ) : ℝ))))) := by
  obtain ⟨C, _, hDom⟩ := exists_uniform_hardSphereHalfFactorialDomination a T hD hDilute
  have ht : 0 < T.val⁻¹ / 2 := div_pos (inv_pos.mpr T.property) (by norm_num)
  obtain ⟨K, hK, hFree⟩ := exists_uniform_freeMeshVisitorWeight_le ht
  let A := (ENNReal.ofReal C * K).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hAK : ENNReal.ofReal A = ENNReal.ofReal C * K :=
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK)
  refine ⟨A, hA, fun b hSide hL hN α m hm S center hHome q R hR hRadius k ↦ ?_⟩
  let d := (2 * q + 1) ^ 3
  let F := meshVisitorWeight S center R q
  let M := (S.card : ℝ) * (A * (1 + R) ^ 3)
  let X := (S.card : ℝ) * ((k : ℝ) / (4 * (d : ℝ)))
  let μ := canonicalMarkedLoopMeasure b (.hardSphere a) T α
  let U := canonicalMarkedSwapBranches b
  let score := fun p ↦ ∑ i, F (MarkedSegment.singleSegment (canonicalMarkedFirstHalf b T p) i)
  let E := {p | X ≤ score p}
  have hScore : Measurable score := Finset.measurable_fun_sum _ fun i _ ↦
    (measurable_meshVisitorWeight S center R q).comp
      ((continuous_restrictConfigurationPath b (fun _ : Fin 1 ↦ i)).measurable.comp
        (measurable_canonicalMarkedFirstHalf b T))
  have hE : MeasurableSet E := measurableSet_le measurable_const hScore
  have hFree' : ENNReal.ofReal C *
      (∫⁻ ω, ENNReal.ofReal (Real.exp (F ω) - 1) ∂freePathLaw 1 b.side (T.val⁻¹ / 2)) ≤ ENNReal.ofReal M := by
    refine (mul_le_mul' le_rfl (hFree b.side hm S center hHome q hR hRadius)).trans_eq ?_
    rw [show M = (S.card : ℝ) * (A * (1 + R) ^ 3) from rfl,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hA, ENNReal.ofReal_natCast, hAK]
    ac_rfl
  have hMarkov : μ E ≤ ENNReal.ofReal (Real.exp (M - X)) :=
    canonicalMarkedHalfPath_sumTail_le b (.hardSphere a) T α (ENNReal.ofReal C)
      (measurable_meshVisitorWeight S center R q) (fun ω ↦ by dsimp [meshVisitorWeight]; positivity)
      (hDom b hSide hL hN) (by dsimp [M]; positivity : 0 ≤ M) hFree' X
  have hSub : {p : CanonicalLoopSample b × (Fin b.particles → Bool) |
      ∀ i ∈ S, k ≤ (canonicalHalfTestedLabels b {ω | pathVisitsBall b.side R (center i) 0 ω}
        (canonicalLoopHalfPath b T false p.1)).card +
        (canonicalHalfTestedLabels b {ω | pathVisitsBall b.side R (center i) 0 ω}
          (canonicalLoopHalfPath b T true p.1)).card} ⊆ E ∪ U ⁻¹' E := by
    intro p hp
    let count (i : GoodSiteRouting.Child m) (j : Bool) : ℝ :=
      ((canonicalHalfTestedLabels b {ω | pathVisitsBall b.side R (center i) 0 ω}
        (canonicalLoopHalfPath b T j p.1)).card : ℝ)
    have hSum : (S.card : ℝ) * k ≤ (∑ i ∈ S, count i false) + ∑ i ∈ S, count i true := by
      rw [← Finset.sum_add_distrib, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i hi ↦ by
        dsimp only [count]
        exact_mod_cast hp i hi
    have hd : 0 < (d : ℝ) := by positivity
    have hTotal : X + X ≤ score p + score (U p) := by
      have hLeft : X + X = ((S.card : ℝ) * k) / (2 * (d : ℝ)) := by
        dsimp only [X]
        field_simp
        ring
      have hRight : score p + score (U p) =
          ((∑ i ∈ S, count i false) + ∑ i ∈ S, count i true) / (2 * (d : ℝ)) := by
        dsimp only [score, F, meshVisitorWeight]
        rw [← Finset.sum_div, ← Finset.sum_div, sum_pathVisitedSites_card_eq, sum_pathVisitedSites_card_eq,
          canonicalMarkedFirstHalf_swap, add_div]
        rfl
      rw [hLeft, hRight]
      exact div_le_div_of_nonneg_right hSum (by positivity)
    by_contra! hNo
    have h₁ : score p < X := lt_of_not_ge (fun h ↦ hNo (Or.inl h))
    have h₂ : score (U p) < X := lt_of_not_ge (fun h ↦ hNo (Or.inr h))
    exact (add_lt_add h₁ h₂).not_ge hTotal
  have hPres := measurePreserving_canonicalMarkedSwapBranches b (.hardSphere a) T α
  calc
    _ ≤ μ (E ∪ U ⁻¹' E) := measure_mono hSub
    _ ≤ μ E + μ (U ⁻¹' E) := measure_union_le _ _
    _ = μ E + μ E := by
      rw [show μ (U ⁻¹' E) = μ E from hPres.measure_preimage hE.nullMeasurableSet]
    _ ≤ _ := by
      rw [two_mul, show M - X = (S.card : ℝ) * (A * (1 + R) ^ 3 - (k : ℝ) / (4 * (d : ℝ))) from by
        dsimp only [M, X]; ring] at *
      exact add_le_add hMarkov hMarkov

end
end BoseEinstein
