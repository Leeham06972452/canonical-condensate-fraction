import BoseEinstein.BoundedSpectrum
import BoseEinstein.KineticExpectation
import BoseEinstein.TraceComparison

/-!
# Canonical occupation law for bounded repulsion

The nonnegative interaction bounds the free kinetic expectation in each
interacting eigenstate by its energy. Trace comparison yields a finite,
positive partition function at every positive temperature.
-/

namespace BoseEinstein

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

theorem boundedEigenbasis_kineticExpectation_le (b : Box) (v : BoundedRepulsion)
    (i : BoundedEigenIndex b v) :
    ∃ m, HasSum (fun n ↦ occupationKineticEnergy b.side n *
      ‖(occupationBasis b).repr (boundedEigenbasis b v i) n‖ ^ 2) m ∧ m ≤ boundedEigenenergy b v i := by
  let ψ : (boundedHamiltonian b v).domain :=
    ⟨boundedEigenbasis b v i, boundedEigenbasis_mem_boundedHamiltonianDomain b v i⟩
  have hn : ‖ψ.val‖ = 1 := (boundedEigenbasis b v).orthonormal.norm_eq_one i
  have hψ : boundedHamiltonian b v ψ = (boundedEigenenergy b v i : ℂ) • ψ.val :=
    boundedHamiltonian_boundedEigenbasis b v i
  have hE : (⟪ψ.val, boundedHamiltonian b v ψ⟫_ℂ).re = boundedEigenenergy b v i := by
    rw [hψ]
    let u : BosonicL2 b := ψ.val
    let e := boundedEigenenergy b v i
    change (⟪u, (e : ℂ) • u⟫_ℂ).re = e
    rw [inner_smul_right u u (e : ℂ), inner_self_eq_norm_sq_to_K, show ‖u‖ = 1 from hn]
    change ((e : ℂ) * (1 : ℂ) ^ 2).re = e
    rw [one_pow, mul_one, Complex.ofReal_re]
  refine ⟨_, freeHamiltonian_inner_re_hasSum b ψ, ?_⟩
  rw [← hE, boundedHamiltonian_apply, inner_add_right, Complex.add_re]
  exact le_add_of_nonneg_right (bosonicPairOperator_inner_nonneg b (.bounded v) ψ.val)

theorem boundedBoltzmannTrace (b : Box) (v : BoundedRepulsion) (T : Temperature) :
    Summable (boltzmannWeight (boundedEigenenergy b v) T) ∧
      partitionFunction (boundedEigenenergy b v) T ≤
        partitionFunction (occupationKineticEnergy (N := b.particles) b.side) T :=
  boltzmannTraceComparison (occupationBasis b) (boundedEigenbasis b v) (boundedEigenbasis b v).orthonormal T
    (occupationKineticEnergy b.side) (boundedEigenenergy b v) (summable_idealBoltzmannWeights b T)
    (boundedEigenbasis_kineticExpectation_le b v)

theorem boundedPartitionFunction_pos (b : Box) (v : BoundedRepulsion) (T : Temperature) :
    0 < partitionFunction (boundedEigenenergy b v) T := by
  let _ := boundedEigenIndex_nonempty b v
  exact partitionFunction_pos (boundedEigenenergy b v) T (boundedBoltzmannTrace b v T).1

/-- The joint occupation measurement of the canonical Gibbs state for a bounded repulsion. -/
def boundedOccupationDistribution (b : Box) (v : BoundedRepulsion) (T : Temperature) :
    ProbabilityMeasure (Occupation b.particles) :=
  letI := boundedEigenIndex_nonempty b v
  spectralOccupationDistribution (occupationBasis b) (boundedEigenenergy b v)
    (boundedEigenbasis b v) (boundedEigenbasis b v).orthonormal T (boundedBoltzmannTrace b v T).1

end
end BoseEinstein
