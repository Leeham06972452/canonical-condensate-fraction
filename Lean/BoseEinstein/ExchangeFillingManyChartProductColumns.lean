import BoseEinstein.ExchangeFillingManyChartProductBasis
import BoseEinstein.ExchangeFillingEntropyWave
import BoseEinstein.LocalExchangeOutputMarginal

/-! Spectator columns of the same measured finite-product state. -/
namespace BoseEinstein

open MeasureTheory
open scoped Classical InnerProductSpace
noncomputable section

open private exchangeReindexWave exchangeReindexWave_apply from BoseEinstein.LocalExchangeEntropyMarginals

variable {S : Type*} [Fintype S] {X : S → Type*} [∀ s, MeasurableSpace (X s)]
variable (η : ∀ s, Measure (X s)) [∀ s, IsFiniteMeasure (η s)] {I : S → Type*} [∀ s, Countable (I s)]

/-- Moving the selected arm to the first index reproduces the ordinary
binary-product basis coefficients of the actual split wave. -/
theorem exchangeFillingProductBasis_split_repr (B : ∀ s, HilbertBasis (I s) ℂ (Lp ℂ 2 (η s)))
    (s : S) (f : Lp ℂ 2 (Measure.pi η)) (i : I s) (j : ∀ t : {t : S // t ≠ s}, I t.val) :
    (exchangeFillingProductBasis η B).repr f ((Equiv.piSplitAt s I).symm (i, j)) =
      (localExchangeProductBasis (B s)
        (exchangeFillingProductBasis (fun t : {t : S // t ≠ s} ↦ η t.val) (fun t ↦ B t.val))).repr
          (exchangeFillingProductSplitL2 η s f) (i, j) := by
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, localExchangeProductBasis_apply,
    exchangeFillingProductBasis_apply, exchangeFillingProductBasis_apply,
    ← (exchangeFillingProductSplitL2 η s).inner_map_map, exchangeFillingProductSplitL2_tensor]
  congr 2
  · simp
  · apply congrArg (exchangeFillingFiniteTensor (fun t : {t : S // t ≠ s} ↦ η t.val))
    funext t
    simp [Equiv.piSplitAt_symm_apply, t.property]

set_option maxHeartbeats 1000000 in
/-- The reduced coordinate expectation of a mixed simultaneous wave is
exactly the positional spectator-column expectation. -/
theorem exchangeFillingReducedExpectation_product_apply {J : Type*}
    (B : ∀ s, HilbertBasis (I s) ℂ (Lp ℂ 2 (η s))) (s : S)
    (ψ : J → Lp ℂ 2 (Measure.pi η)) (p : J → ℝ) (hp : ∀ a, 0 ≤ p a) (hP : Summable p)
    (hψ : ∀ a, ‖ψ a‖ ≤ 1) (A : Lp ℂ 2 (η s) →L[ℂ] Lp ℂ 2 (η s)) :
    exchangeFillingReducedExpectation (exchangeFillingProductBasis η B) ψ p (Equiv.piSplitAt s I).symm
      ((B s).repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (A.comp (B s).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap)) =
      ∑' a, (p a : ℂ) * localExchangeOutputMarginal
        (exchangeFillingProductBasis (fun t : {t : S // t ≠ s} ↦ η t.val) (fun t ↦ B t.val))
        (exchangeFillingProductSplitL2 η s (ψ a)) A := by
  let C := exchangeFillingProductBasis (fun t : {t : S // t ≠ s} ↦ η t.val) (fun t ↦ B t.val)
  let W := fun a ↦ exchangeReindexWave (Equiv.piSplitAt s I).symm ((exchangeFillingProductBasis η B).repr (ψ a))
  have hW (a : J) : W a = (localExchangeProductBasis (B s) C).repr (exchangeFillingProductSplitL2 η s (ψ a)) := by
    apply Subtype.ext
    funext ij
    exact exchangeFillingProductBasis_split_repr η B s (ψ a) ij.1 ij.2
  change restrictOccupationExpectation (mixedLocalExpectation p W) _ = _
  refine (restrictOccupationExpectation_mixed_apply p W hp hP (fun a ↦ ?_) _).trans ?_
  · rw [hW, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
    exact hψ a
  apply tsum_congr
  intro a
  rw [hW, occupationReducedExpectation_eq_joint, localExchangeOutputMarginal_eq_joint (B s)]

end
end BoseEinstein
