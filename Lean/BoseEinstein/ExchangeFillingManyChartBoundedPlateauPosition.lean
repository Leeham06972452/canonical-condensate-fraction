import BoseEinstein.ExchangeFillingManyChartIdealBoundedPairBudget
import BoseEinstein.CanonicalExchangeWeightedOccupancy

/-! Saved physical plateau pair energy in the original canonical position law. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal

open private boundedTorusPairWeight measurable_boundedTorusPairWeight
  from BoseEinstein.ExchangeFillingNativeManyChartInteractions
open private measurable_plateauPairWeight from BoseEinstein.ExchangeFillingManyChartIdealBoundedPairBudget
open private physicalStayPairWeight_add_plateau_le from BoseEinstein.ExchangeFillingNativeManyChartUpperSavings
open private exchange_hasSum_prod_weight from BoseEinstein.LocalExchangeEntropy

noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C]
variable {b : Box} {M : SideLength}

/-- The original periodic pair energy with both particles in one
physical plateau. -/
def manyChartBoundedPlateauPairEnergy (v : BoundedRepulsion) (P : C → Set (Torus b.side))
    (x : Configuration b) : ℝ :=
  (1 / 2 : ℝ) * exchangeFillingOrderedPairs
    (fun y z ↦ (plateauPairWeight P (boundedTorusPairWeight v b.side) y z).toReal) x

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1550000 in
/-- Averaging the pure saved pair term with the same product Gibbs weights
used in the exchange reads exactly the original measured physical position law. -/
theorem hasSum_manyChartIdealInput_savedPlateauPair_positionMeasure
    (F : ExchangeFillingNativeChartFamily C b.side M) {K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K)
    (v : BoundedRepulsion) (s : SectorSpectralTrial b (.bounded v))
    (P : C → Set (Torus b.side)) (hP : ∀ c, MeasurableSet (P c))
    (hPlateau : ∀ c x, x ∈ P c →
      localExchangeLift b.side (F.physicalOrigin c) x ∈ localExchangeInset (5 * K) (3 * K / 2))
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    HasSum (fun j : ManyChartIdealInputLabel s C ↦ manyChartIdealInputWeight s M β u j *
      (rescaledKineticCoefficient * manyChartBoundedPlateauPair v b P
        (formEmbedding b (.bounded v) (s.state j.1)).val))
      (rescaledKineticCoefficient * ∫ x, manyChartBoundedPlateauPairEnergy v P x ∂s.exchangePositionMeasure) := by
  let w := boundedTorusPairWeight v b.side
  let wP := plateauPairWeight P w
  let R := manyChartBoundedPlateauPairEnergy v P
  let ψ (i : s.Index) := (formEmbedding b (.bounded v) (s.state i)).val
  let E (i : s.Index) := ∫ x, R x * ‖ψ i x‖ ^ 2
  obtain ⟨D, hD, hBound⟩ := v.periodize_bounded b.side
  have hwP := measurable_plateauPairWeight P hP w (measurable_boundedTorusPairWeight v b.side)
  have hW (x y : Torus b.side) : (wP x y).toReal ≤ D :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (le_trans le_add_self (physicalStayPairWeight_add_plateau_le F hK hF w P hPlateau x y))).trans
      ((ENNReal.toReal_ofReal (v.periodize_nonneg b.side (x - y))).le.trans (hBound _))
  let B := (1 / 2 : ℝ) * ∑ _ : Fin b.particles, ∑ _ : Fin b.particles, D
  have hR : Measurable R := by
    apply Measurable.const_mul _ _
    apply Finset.measurable_sum _
    intro i _
    apply Finset.measurable_sum _
    intro j _
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ite_false]
      have hEval : Measurable (fun x : Configuration b ↦ (x i, x j)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact ENNReal.measurable_toReal.comp (hwP.comp hEval)
  have hR₀ (x : Configuration b) : 0 ≤ R x := by
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ by split <;> positivity))
  have hRB (x : Configuration b) : R x ≤ B := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ by
      split <;> first | exact hD | exact hW _ _))
  have hB : 0 ≤ B := (hR₀ 0).trans (hRB 0)
  have hE (i : s.Index) : E i = manyChartBoundedPlateauPair v b P (ψ i) := by
    simp only [E, R, manyChartBoundedPlateauPairEnergy, manyChartBoundedPlateauPair, mul_assoc, integral_const_mul]
  have hE₀ (i : s.Index) : 0 ≤ E i := integral_nonneg (fun x ↦ mul_nonneg (hR₀ x) (sq_nonneg _))
  have hEB (i : s.Index) : E i ≤ B := by
    have hInt := integrable_weighted_norm_sq R hR hR₀ hRB (ψ i)
    have hConst := integrable_weighted_norm_sq (fun _ : Configuration b ↦ B) measurable_const
      (fun _ ↦ hB) (fun _ ↦ le_rfl) (ψ i)
    refine (integral_mono hInt hConst (fun x ↦ mul_le_mul_of_nonneg_right (hRB x) (sq_nonneg _))).trans_eq ?_
    rw [integral_const_mul, integral_lp_norm_sq, show ‖ψ i‖ = 1 from s.orthonormal_state.norm_eq_one i,
      one_pow, mul_one]
  have hES : Summable (fun i ↦ s.weight i * E i) := (s.weight_sum.summable.mul_right B).of_nonneg_of_le
    (fun i ↦ mul_nonneg (s.weight_nonneg i) (hE₀ i))
    (fun i ↦ mul_le_mul_of_nonneg_left (hEB i) (s.weight_nonneg i))
  let Q (z : C → ℕ × ExcitedOccupation) := ∏ c, displacedThermalWeight M β u (z c)
  have hQ : HasSum Q 1 := hasSum_exchangeFillingFiniteProductWeight (fun _ : C ↦ displacedThermalWeight M β u)
    (fun _ a ↦ (displacedThermalWeight_pos M β u a).le) (fun _ ↦ displacedThermalWeight_hasSum M hβ hu)
  have hQ₀ (z : C → ℕ × ExcitedOccupation) : 0 ≤ Q z :=
    Finset.prod_nonneg (fun c _ ↦ (displacedThermalWeight_pos M β u (z c)).le)
  have h := exchange_hasSum_prod_weight (fun i ↦ mul_nonneg (s.weight_nonneg i) (hE₀ i)) hQ₀ hES.hasSum hQ
  rw [mul_one, ← s.integral_exchangePositionMeasure hR (fun x ↦ (Real.norm_of_nonneg (hR₀ x)).trans_le (hRB x))] at h
  refine (h.mul_left rescaledKineticCoefficient).congr_fun (fun j ↦ ?_)
  rw [← hE]
  change s.weight j.1 * Q j.2 * (rescaledKineticCoefficient * E j.1) =
    rescaledKineticCoefficient * (s.weight j.1 * E j.1 * Q j.2)
  ring

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
