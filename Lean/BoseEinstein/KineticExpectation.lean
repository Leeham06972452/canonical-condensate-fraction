import BoseEinstein.KineticDomain

/-!
# Free kinetic energy expectations

Parseval's identity writes the free kinetic expectation as the sum of the
occupation energies weighted by their Born probabilities.
-/

namespace BoseEinstein

open scoped InnerProductSpace

noncomputable section

theorem freeHamiltonian_inner_re_hasSum (b : Box) (ψ : (freeHamiltonian b).domain) :
    HasSum (fun n ↦ occupationKineticEnergy b.side n * ‖(occupationBasis b).repr ψ.val n‖ ^ 2)
      (⟪ψ.val, freeHamiltonian b ψ⟫_ℂ).re := by
  let U := (occupationBasis b).repr
  have hs : HasSum (fun n ↦ ⟪U ψ.val n, U (freeHamiltonian b ψ) n⟫_ℂ)
      ⟪U ψ.val, U (freeHamiltonian b ψ)⟫_ℂ := by
    rw [lp.inner_eq_tsum]
    exact (lp.summable_inner (𝕜 := ℂ) (U ψ.val) (U (freeHamiltonian b ψ))).hasSum
  rw [U.inner_map_map] at hs
  convert Complex.hasSum_re hs using 1
  funext n
  change _ = (⟪(occupationBasis b).repr ψ.val n, (occupationBasis b).repr (freeHamiltonian b ψ) n⟫_ℂ).re
  rw [repr_freeHamiltonian_apply]
  let z : ℂ := U ψ.val n
  let e := occupationKineticEnergy b.side n
  change e * ‖z‖ ^ 2 = (⟪z, (e : ℂ) • z⟫_ℂ).re
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
  have hcast (x y : ℝ) : ((x : ℂ) * (y : ℂ) ^ 2).re = x * y ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact (hcast e ‖z‖).symm

theorem freeHamiltonian_inner_nonneg (b : Box) (ψ : (freeHamiltonian b).domain) :
    0 ≤ (⟪ψ.val, freeHamiltonian b ψ⟫_ℂ).re := by
  rw [← (freeHamiltonian_inner_re_hasSum b ψ).tsum_eq]
  exact tsum_nonneg (fun n ↦ mul_nonneg (occupationKineticEnergy_nonneg b.side n) (sq_nonneg _))

end
end BoseEinstein
