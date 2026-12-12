import BoseEinstein.FourierOccupationDerivatives
import BoseEinstein.FourierGradient

/-!
# Occupation expectations and finite Fourier approximation in one sector
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped Topology

noncomputable section

/-- The physical expectation of an additive momentum observable in a wave
with its actual Fourier coefficients. -/
def configurationOccupationExpectation (b : Box) (ψ : ConfigurationL2 b) (g : Mode → ℝ) : ℝ :=
  ∑' k, ‖(configurationFourierBasis b).repr ψ k‖ ^ 2 * occupationGapEnergy g (assignmentOccupation k).counts

theorem configurationOccupationExpectation_summable (b : Box) (u : Jet b) (hu : HasFourierGradient b u)
    (g : Mode → ℝ) (hg : ∀ k, 0 ≤ g k) (C : ℝ) (hC : ∀ k, g k ≤ C * momentumNorm b.side k ^ 2) :
    Summable (fun k ↦ ‖(configurationFourierBasis b).repr u.1 k‖ ^ 2 *
      occupationGapEnergy g (assignmentOccupation k).counts) := by
  have hSum : Summable (fun k ↦ ‖(configurationFourierBasis b).repr u.1 k‖ ^ 2 *
      (C * occupationKineticEnergy b.side (assignmentOccupation k))) :=
    (hu.kineticEnergy_hasSum.summable.mul_left C).congr (fun k ↦ by ring)
  have hTerm (k : ModeAssignment b.particles) :
      occupationGapEnergy g (assignmentOccupation k).counts ≤
        C * occupationKineticEnergy b.side (assignmentOccupation k) := by
    rw [occupationGapEnergy_assignment, occupationKineticEnergy_assignment, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ ↦ hC (k i))
  exact hSum.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _) (occupationGapEnergy_nonneg hg _))
    (fun k ↦ mul_le_mul_of_nonneg_left (hTerm k) (sq_nonneg _))

theorem finiteFourierOccupationExpectation_le_full (b : Box) (ψ : ConfigurationL2 b)
    (g : Mode → ℝ) (hg : ∀ k, 0 ≤ g k)
    (hS : Summable (fun k ↦ ‖(configurationFourierBasis b).repr ψ k‖ ^ 2 *
      occupationGapEnergy g (assignmentOccupation k).counts))
    (S : Finset (ModeAssignment b.particles)) :
    finiteFourierOccupationExpectation b S (fun k ↦ (configurationFourierBasis b).repr ψ k) g ≤
      configurationOccupationExpectation b ψ g :=
  hS.sum_le_tsum S (fun _ _ ↦ mul_nonneg (sq_nonneg _) (occupationGapEnergy_nonneg hg _))

theorem configurationOccupationExpectation_high_summable (b : Box) (u : Jet b)
    (hu : HasFourierGradient b u) (P : ℝ) :
    Summable (fun k ↦ ‖(configurationFourierBasis b).repr u.1 k‖ ^ 2 *
      occupationGapEnergy (highMomentumKinetic b.side P) (assignmentOccupation k).counts) := by
  refine configurationOccupationExpectation_summable b u hu (highMomentumKinetic b.side P) ?_ rescaledKineticCoefficient ?_
  · intro k
    unfold highMomentumKinetic
    split
    · exact mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)
    · exact le_rfl
  · intro k
    unfold highMomentumKinetic
    split
    · exact le_rfl
    · exact mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)

theorem configurationOccupationExpectation_low_summable (b : Box) (u : Jet b)
    (hu : HasFourierGradient b u) {P : ℝ} (hP : 0 ≤ P) (j : ℕ) :
    Summable (fun k ↦ ‖(configurationFourierBasis b).repr u.1 k‖ ^ 2 *
      occupationGapEnergy (lowMomentumMoment b.side P j) (assignmentOccupation k).counts) := by
  apply configurationOccupationExpectation_summable b u hu _ (lowMomentumMoment_nonneg b.side P j) (P ^ (2 * j))
  intro k
  unfold lowMomentumMoment
  split
  · next hk =>
    rw [pow_add, mul_comm (P ^ (2 * j))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 ≤ momentumNorm b.side k from Real.sqrt_nonneg _) hk _) (sq_nonneg _)
  · exact mul_nonneg (pow_nonneg hP _) (sq_nonneg _)

/-- Continuous quadratic inequalities pass from finite Fourier sums to
the physical wave. -/
theorem configurationFourier_limit_le (b : Box) (ψ : ConfigurationL2 b)
    (F G : ConfigurationL2 b → ℝ) (hF : Continuous F) (hG : Continuous G)
    (h : ∀ S : Finset (ModeAssignment b.particles),
      F (∑ k ∈ S, (configurationFourierBasis b).repr ψ k • configurationFourierBasis b k) ≤
        G (∑ k ∈ S, (configurationFourierBasis b).repr ψ k • configurationFourierBasis b k)) :
    F ψ ≤ G ψ := by
  have hT := (configurationFourierBasis b).hasSum_repr ψ
  exact le_of_tendsto_of_tendsto (hF.continuousAt.tendsto.comp hT)
    (hG.continuousAt.tendsto.comp hT) (Eventually.of_forall h)

end
end BoseEinstein
