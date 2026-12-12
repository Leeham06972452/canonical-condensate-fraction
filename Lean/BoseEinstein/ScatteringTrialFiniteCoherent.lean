import BoseEinstein.ScatteringTrialDisplacedCoherent
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The coherent mixture on a finite set of thermal modes

Independence gives the exact tensor product of the displaced thermal
density coefficients in number coordinates.
-/

namespace BoseEinstein

open MeasureTheory
open scoped BigOperators InnerProductSpace ComplexConjugate

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The coefficient of a normalized coherent vector on finitely many
oscillator modes. -/
def scatteringFiniteModeCoherent (n : ι → ℕ) (z : ι → ℂ) : ℂ :=
  ∏ k, scatteringModeCoherent (z k) (n k)

/-- The complex product Gaussian with the ideal thermal variances. -/
def scatteringFiniteModeCoherentLaw (q : ι → ℝ) : Measure (ι → ℂ) :=
  Measure.pi (fun k ↦ scatteringModeCoherentLaw (q k))

instance (q : ι → ℝ) : IsProbabilityMeasure (scatteringFiniteModeCoherentLaw q) := by
  unfold scatteringFiniteModeCoherentLaw
  infer_instance

theorem integral_scatteringModeCoherent_shift_matrix (q : ℝ) (d : ℂ) (i j : ℕ) :
    (∫ z, scatteringModeCoherent (d + z) i * conj (scatteringModeCoherent (d + z) j)
      ∂scatteringModeCoherentLaw q) =
      scatteringModeCoherentMixture q d (lp.single 2 j 1) i := by
  have h := inner_scatteringModeCoherentMixture q d (lp.single 2 i 1) (lp.single 2 j 1)
  rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one] at h
  refine (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)).trans h.symm
  rw [← inner_conj_symm (scatteringModeCoherent (d + z)), lp.inner_single_left,
    RCLike.inner_apply, map_one, mul_one, lp.inner_single_left,
    RCLike.inner_apply, map_one, mul_one, mul_comm]

/-- The finite product of independently shifted thermal states is
exactly the Gaussian mixture of the corresponding coherent coefficients. -/
theorem integral_scatteringFiniteModeCoherent_matrix
    (q : ι → ℝ) (hq : ∀ k, 0 < q k) (hq₁ : ∀ k, q k < 1)
    (d : ι → ℂ) (i j : ι → ℕ) :
    (∫ z, scatteringFiniteModeCoherent i (d + z) *
        conj (scatteringFiniteModeCoherent j (d + z)) ∂scatteringFiniteModeCoherentLaw q) =
      ∏ k, oneModeWeyl (d k) (scatteringModeThermalOperator (hq k) (hq₁ k)
        ((oneModeWeyl (d k)).symm (lp.single 2 (j k) 1))) (i k) := by
  simp only [scatteringFiniteModeCoherent, Pi.add_apply, map_prod, ← Finset.prod_mul_distrib]
  rw [scatteringFiniteModeCoherentLaw,
    integral_fintype_prod_eq_prod (fun k z ↦ scatteringModeCoherent (d k + z) (i k) *
      conj (scatteringModeCoherent (d k + z) (j k)))]
  exact Finset.prod_congr rfl (fun k _ ↦ by
    rw [integral_scatteringModeCoherent_shift_matrix, scatteringModeCoherentMixture_eq_weyl (hq k) (hq₁ k)]
    rfl)

end
end BoseEinstein
