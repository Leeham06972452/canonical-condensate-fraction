import BoseEinstein.CuttingOutcomeMeasurement
import BoseEinstein.CuttingMeasurementEnergy

/-!
# Total energy of the cut output

The energy measured after cutting is bounded by the input form energy
plus the kinetic cost of the seam. This sums the two spectral energies
over every label assignment.
-/

namespace BoseEinstein

open MeasureTheory Filter

noncomputable section

/-- The retained form energy and the discarded kinetic energy for one
joint outcome of a cut. -/
def cuttingOutcomeEnergy (b : Box) (v : Interaction) (w : ℝ) (a : CuttingOutcome b v w) : ℝ :=
  cuttingDirichletEnergy ⟨cuttingRetainedCount a.1, b.side⟩ v w a.2.1 +
    occupationKineticEnergy b.side (assignmentOccupation a.2.2)

theorem cuttingOutcomeEnergy_nonneg (b : Box) (v : Interaction) (w : ℝ) (a : CuttingOutcome b v w) :
    0 ≤ cuttingOutcomeEnergy b v w a :=
  add_nonneg (cuttingDirichletEnergy_nonneg _ _ _ _) (occupationKineticEnergy_nonneg _ _)

set_option maxHeartbeats 900000 in
/-- The mean measured energy of the cut output has the original
energy plus the quantitative seam cost as an upper bound. -/
theorem exists_cuttingOutcomeEnergy_hasSum_le :
    ∃ C > (0 : ℝ), ∀ (b : Box) (v : Interaction) (w : ℝ) (hw : 0 < w) (f : SmoothTest b v),
      (∀ (σ : Equiv.Perm (Fin b.particles)) X, f.toFun (relabelConfiguration b σ X) = f.toFun X) →
      ∃ E : ℝ, HasSum (fun a ↦ cuttingOutcomeEnergy b v w a * cuttingOutcomeWeight b v hw f a) E ∧
        E ≤ quadraticEnergy b v f.jet + C * b.particles / w ^ 2 * ‖f.jet.1‖ ^ 2 := by
  obtain ⟨C, hC, hKin⟩ := exists_cuttingSmoothTest_kinetic_bound
  refine ⟨C, hC, fun b v w hw f hf ↦ ?_⟩
  let U (a : CuttingOutcome b v w) := cuttingOutcomeEnergy b v w a * cuttingOutcomeWeight b v hw f a
  let D (s : Fin b.particles → Bool) := ∑ p : Direction b, ‖(cuttingSmoothTest b v hw f s).jet.2 p‖ ^ 2
  let P (s : Fin b.particles → Bool) :=
    ∫ X, cuttingBranchPairEnergy b v s X * ‖(cuttingSmoothTest b v hw f s).toFun X‖ ^ 2
  have hBranch (s : Fin b.particles → Bool) :
      ∃ E : ℝ, HasSum (fun a ↦ U ⟨s, a⟩) E ∧ E ≤ D s + P s := by
    have h := cuttingProductCoefficient_energy_hasSum_le b v (cuttingLabelSplit s) hw f hf
    rw [cuttingAssignment_cuttingLabelSplit] at h
    exact h
  choose E hE hBound using hBranch
  have hU₀ (a : CuttingOutcome b v w) : 0 ≤ U a :=
    mul_nonneg (cuttingOutcomeEnergy_nonneg b v w a) (sq_nonneg _)
  have hRows : (fun s ↦ ∑' a, U ⟨s, a⟩) = E := funext fun s ↦ (hE s).tsum_eq
  have hEₛ : HasSum E (∑ s, E s) := hasSum_fintype E
  have hU : Summable U := (summable_sigma_of_nonneg hU₀).2
    ⟨fun s ↦ (hE s).summable, by rw [hRows]; exact hEₛ.summable⟩
  refine ⟨∑ s, E s, hEₛ.sigma_of_hasSum hE hU, ?_⟩
  have hPair := sum_cuttingSmoothTest_pairEnergy_le b v hw f
  have hPairEq : (∫ X, v.pairEnergy b X * ‖f.toFun X‖ ^ 2) = ∫ X, v.pairEnergy b X * ‖f.jet.1 X‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [f.memLp.coeFn_toLp] with X hX
    change f.jet.1 X = f.toFun X at hX
    rw [hX]
  calc
    _ ≤ ∑ s, (D s + P s) := Finset.sum_le_sum (fun s _ ↦ hBound s)
    _ = (∑ s, D s) + (∑ s, P s) := Finset.sum_add_distrib
    _ ≤ ((∑ p : Direction b, ‖f.jet.2 p‖ ^ 2) + C * b.particles / w ^ 2 * ‖f.jet.1‖ ^ 2) +
        ∫ X, v.pairEnergy b X * ‖f.toFun X‖ ^ 2 := add_le_add (hKin b v w hw f) hPair
    _ = _ := by rw [quadraticEnergy, hPairEq]; ring

end
end BoseEinstein
