import BoseEinstein.DisplacedThermalTrialSpectrum
import BoseEinstein.SharpScatteringErrorAbsorptionFreeEnergy

/-! Exact massive ideal input free energy for the native upper exchange. -/
namespace BoseEinstein

open scoped BigOperators

open private occupationGapEnergy_idealModeGap from BoseEinstein.SharpScatteringErrorAbsorptionFreeEnergy

noncomputable section

local notation "Labels" => ℕ × ExcitedOccupation

/-- The number of particles in the ideal occupation eigenvector. -/
def idealExchangeInputNumber (x : Labels) : ℕ :=
  (grandOccupationZeroModeEquiv.symm x).1

/-- The native rescaled kinetic energy of the ideal occupation eigenvector. -/
def idealExchangeInputKinetic (L : SideLength) (x : Labels) : ℝ :=
  rescaledKineticCoefficient * occupationKineticEnergy L (grandOccupationZeroModeEquiv.symm x).2

theorem idealExchangeInputKinetic_nonneg (L : SideLength) (x : Labels) :
    0 ≤ idealExchangeInputKinetic L x :=
  mul_nonneg rescaledKineticCoefficient_pos.le (occupationKineticEnergy_nonneg L _)

private theorem displacedThermalWeight_eq_idealExchangeInput
    (L : SideLength) (β u : ℝ) (x : Labels) :
    displacedThermalWeight L β u x = Real.exp
      (-massiveIdealLogPartition L β u - β * (idealExchangeInputKinetic L x + u * idealExchangeInputNumber x)) := by
  unfold displacedThermalWeight
  dsimp only
  change Real.exp (-massiveIdealLogPartition L β u -
    occupationGapEnergy (idealModeGap L β u) (grandOccupationZeroModeEquiv.symm x).2.counts) = _
  rw [occupationGapEnergy_idealModeGap]
  unfold idealExchangeInputKinetic idealExchangeInputNumber
  congr 1
  ring

set_option maxHeartbeats 1700000 in
/-- The actual ideal Gibbs spectrum has finite mean kinetic energy, particle
number and entropy. Its mean free energy after adding the mass is exactly
the negative massive ideal log partition function divided by inverse temperature. -/
theorem idealExchangeInputFreeEnergy_eq (L : SideLength) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    let w := displacedThermalWeight L β u
    let K (x : Labels) := w x * idealExchangeInputKinetic L x
    let N (x : Labels) := w x * (idealExchangeInputNumber x : ℝ)
    let S (x : Labels) := -(w x * Real.log (w x))
    Summable K ∧ Summable N ∧ Summable S ∧
      (∑' x, K x) - (∑' x, S x) / β + u * (∑' x, N x) =
        -(massiveIdealLogPartition L β u / β) := by
  intro w K N S
  let J := massiveIdealLogPartition L β u
  let J₂ := massiveIdealLogPartition L (β / 2) u
  let D (x : Labels) := idealExchangeInputKinetic L x + u * (idealExchangeInputNumber x : ℝ)
  let g (x : Labels) := β * D x
  let v := displacedThermalWeight L (β / 2) u
  have hD₀ (x : Labels) : 0 ≤ D x :=
    add_nonneg (idealExchangeInputKinetic_nonneg L x) (mul_nonneg hu.le (Nat.cast_nonneg _))
  have hw (x : Labels) : w x = Real.exp (-J - g x) := displacedThermalWeight_eq_idealExchangeInput L β u x
  have hv (x : Labels) : v x = Real.exp (-J₂ - g x / 2) := by
    rw [show v x = _ from displacedThermalWeight_eq_idealExchangeInput L (β / 2) u x]
    unfold J₂ g D
    congr 1
    ring
  have hw₀ (x : Labels) : 0 ≤ w x := (displacedThermalWeight_pos L β u x).le
  have hG : Summable (fun x ↦ w x * g x) := by
    apply ((displacedThermalWeight_hasSum L (half_pos hβ) hu).summable.mul_left
      (2 * Real.exp (J₂ - J))).of_nonneg_of_le (fun x ↦ mul_nonneg (hw₀ x) (mul_nonneg hβ.le (hD₀ x)))
    intro x
    have h := Real.add_one_le_exp (g x / 2)
    have hGrow : g x ≤ 2 * Real.exp (g x / 2) := by linarith only [h]
    calc
      _ ≤ w x * (2 * Real.exp (g x / 2)) := mul_le_mul_of_nonneg_left hGrow (hw₀ x)
      _ = (2 * Real.exp (J₂ - J)) * v x := by
        rw [hw, hv]
        calc
          _ = 2 * (Real.exp (-J - g x) * Real.exp (g x / 2)) := by ring
          _ = 2 * (Real.exp (J₂ - J) * Real.exp (-J₂ - g x / 2)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 2
            ring
          _ = _ := by ring
  have hD : Summable (fun x ↦ w x * D x) := by
    refine (hG.mul_left β⁻¹).congr (fun x ↦ ?_)
    unfold g
    field_simp
  have hK : Summable K := hD.of_nonneg_of_le
    (fun x ↦ mul_nonneg (hw₀ x) (idealExchangeInputKinetic_nonneg L x))
    (fun x ↦ mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (hw₀ x))
  have hN : Summable N := by
    apply (hD.mul_left u⁻¹).of_nonneg_of_le (fun x ↦ mul_nonneg (hw₀ x) (Nat.cast_nonneg _))
    intro x
    calc
      _ = u⁻¹ * (w x * (u * (idealExchangeInputNumber x : ℝ))) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (idealExchangeInputKinetic_nonneg L x)) (hw₀ x))
        (inv_nonneg.mpr hu.le)
  have hRow (x : Labels) : S x = J * w x + β * K x + (β * u) * N x := by
    have hlog : Real.log (w x) = -J - g x := by rw [hw, Real.log_exp]
    dsimp only [S, K, N]
    rw [hlog]
    dsimp only [g, D]
    ring
  have hS : HasSum S (J * 1 + β * (∑' x, K x) + (β * u) * (∑' x, N x)) := by
    refine ((((displacedThermalWeight_hasSum L hβ hu).mul_left J).add (hK.hasSum.mul_left β)).add
      (hN.hasSum.mul_left (β * u))).congr_fun hRow
  refine ⟨hK, hN, hS.summable, ?_⟩
  rw [hS.tsum_eq]
  change _ = -(J / β)
  field_simp
  ring

end
end BoseEinstein
