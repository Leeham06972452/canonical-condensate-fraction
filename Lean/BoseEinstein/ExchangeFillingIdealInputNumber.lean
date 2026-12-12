import BoseEinstein.ExchangeFillingIdealInputFreeEnergy

/-! Number square integrability of the native ideal input. -/
namespace BoseEinstein

open private displacedThermalWeight_eq_idealExchangeInput from BoseEinstein.ExchangeFillingIdealInputFreeEnergy

noncomputable section

/-- The actual massive ideal occupation law has a finite second number moment,
also before any large-volume or small-mass limit. -/
theorem summable_idealExchangeInputNumber_sq (L : SideLength) {β u : ℝ}
    (hβ : 0 < β) (hu : 0 < u) :
    Summable (fun x ↦ displacedThermalWeight L β u x * (idealExchangeInputNumber x : ℝ) ^ 2) := by
  let w := displacedThermalWeight L β u
  let v := displacedThermalWeight L (β / 2) u
  let A := massiveIdealLogPartition L β u
  let B := massiveIdealLogPartition L (β / 2) u
  let c := β * u
  let g (x : ℕ × ExcitedOccupation) :=
    β * (idealExchangeInputKinetic L x + u * (idealExchangeInputNumber x : ℝ))
  have hc : 0 < c := mul_pos hβ hu
  have hw (x : ℕ × ExcitedOccupation) : w x = Real.exp (-A - g x) :=
    displacedThermalWeight_eq_idealExchangeInput L β u x
  have hv (x : ℕ × ExcitedOccupation) : v x = Real.exp (-B - g x / 2) := by
    rw [show v x = _ from displacedThermalWeight_eq_idealExchangeInput L (β / 2) u x]
    unfold B g
    congr 1
    ring
  apply ((displacedThermalWeight_hasSum L (half_pos hβ) hu).summable.mul_left
    ((4 / c) ^ 2 * Real.exp (B - A))).of_nonneg_of_le
      (fun x ↦ mul_nonneg (displacedThermalWeight_pos L β u x).le (sq_nonneg _))
  intro x
  have hN : (idealExchangeInputNumber x : ℝ) ≤ g x / c := by
    apply (le_div_iff₀ hc).mpr
    unfold g c
    have hK := mul_nonneg hβ.le (idealExchangeInputKinetic_nonneg L x)
    linarith only [hK]
  have hg : g x / c ≤ (4 / c) * Real.exp (g x / 4) := by
    have hExp : g x ≤ 4 * Real.exp (g x / 4) := by linarith only [Real.add_one_le_exp (g x / 4)]
    exact (div_le_div_of_nonneg_right hExp hc.le).trans_eq (by ring)
  have hSq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (idealExchangeInputNumber x)) (hN.trans hg) 2
  calc
    _ ≤ w x * (((4 / c) * Real.exp (g x / 4)) ^ 2) :=
      mul_le_mul_of_nonneg_left hSq (displacedThermalWeight_pos L β u x).le
    _ = ((4 / c) ^ 2 * Real.exp (B - A)) * v x := by
      rw [hw, hv, mul_pow, pow_two (Real.exp _), ← Real.exp_add]
      calc
        _ = (4 / c) ^ 2 * (Real.exp (-A - g x) * Real.exp (g x / 4 + g x / 4)) := by ring
        _ = (4 / c) ^ 2 * (Real.exp (B - A) * Real.exp (-B - g x / 2)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
        _ = _ := by ring

end
end BoseEinstein
