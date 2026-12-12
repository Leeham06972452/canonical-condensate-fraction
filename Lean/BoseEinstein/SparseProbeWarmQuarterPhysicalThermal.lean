import BoseEinstein.SparseProbeWholePeriodClock
import BoseEinstein.LongProbeShortThermalLimit

/-! Match the odd-half-period warm cutoff to the thermal series in the ordered limits. -/

namespace BoseEinstein

open Filter MeasureTheory Set MarkedSegment OAI.HardSphere
open scoped Topology

noncomputable section

private theorem sparseWholePeriodArmIndex_cutoff_le_doubleClock {u β τ : ℝ}
    (hPos : 0 < u * β) (hRate : u * β ≤ τ) :
    halfPieces (sparseWholePeriodArmIndex u β τ) ≤ 2 * ⌊(2 * τ) / (u * β)⌋₊ := by
  let x := τ / (u * β)
  let k := sparseWholePeriodArmIndex u β τ
  have hx : 1 ≤ x := (le_div_iff₀ hPos).mpr (by simpa only [one_mul] using hRate)
  have hk : (k : ℝ) ≤ x - 1 / 2 := Nat.floor_le (by linarith)
  have hLe : k + 1 ≤ ⌊(2 * τ) / (u * β)⌋₊ := by
    apply Nat.le_floor
    rw [mul_div_assoc, Nat.cast_add, Nat.cast_one]
    change (k : ℝ) + 1 ≤ 2 * x
    linarith
  unfold halfPieces
  omega

set_option maxHeartbeats 1300000 in
/-- At the actual rounded odd warm window, the aggregate short-cycle
return series differs from the continuum thermal density by arbitrarily
little from above in the ordered volume and dilute limits. -/
theorem eventually_sparseProbeWarm_shortReturn_le_thermal
    {ι κ : Type*} {dilute : Filter ι} {box : Filter κ}
    (L : ι → κ → SideLength) (T : ι → Temperature) (u β μ : ι → ℝ)
    {τ B βmin err : ℝ} (hτ : 0 < τ) (hB : 0 ≤ B) (hβmin : 0 < βmin) (hErr : 0 < err)
    (hβpos : ∀ i, 0 < β i) (hβ : ∀ᶠ i in dilute, βmin ≤ β i)
    (hInv : ∀ i, (T i).val⁻¹ = β i / (4 * Real.pi))
    (hPos : ∀ᶠ i in dilute, 0 < u i * β i)
    (hRate : Tendsto (fun i ↦ u i * β i) dilute (𝓝 0))
    (hTilt : ∀ᶠ i in dilute, μ i / (T i).val ≤ B * (u i * β i))
    (hSide : ∀ i, Tendsto (fun s ↦ (L i s).val ^ 2 * (4 * Real.pi / β i)) box atTop) :
    ∀ᶠ i in dilute, ∀ᶠ s in box,
      (∑ l ∈ Finset.range (halfPieces (sparseWholePeriodArmIndex (u i) (β i) τ)),
        (freeTorusHeatKernel (L i s) ((l + 1 : ℕ) * (T i).val⁻¹) 0 0).toReal *
          Real.exp (μ i * (l + 1 : ℕ) / (T i).val)) ≤
        zetaThreeHalves * (β i) ^ (-(3 / 2 : ℝ)) + err := by
  have hThermal := eventually_longProbe_shortThermalError_physical_successive L u β
    (show 0 < 2 * τ by positivity) hB hβmin hβpos hβ hPos hRate hSide hErr
  filter_upwards [hThermal, hPos, hRate.eventually_lt_const hτ, hTilt] with i hTherm hiPos hiRate hiTilt
  filter_upwards [hTherm] with s hs
  let Q := halfPieces (sparseWholePeriodArmIndex (u i) (β i) τ)
  let P := 2 * ⌊(2 * τ) / (u i * β i)⌋₊
  have hCut : Q ≤ P := sparseWholePeriodArmIndex_cutoff_le_doubleClock hiPos hiRate.le
  let K (l : ℕ) := (freeTorusHeatKernel (L i s) (((l + 1 : ℕ) : ℝ) * (β i / (4 * Real.pi))) 0 0).toReal
  let f (l : ℕ) := Real.exp ((B * (u i * β i)) * ((l : ℝ) + 1)) * K l
  change |(∑ l ∈ Finset.range P, f l) - zetaThreeHalves * (β i) ^ (-(3 / 2 : ℝ))| < err at hs
  calc
    _ ≤ ∑ l ∈ Finset.range Q, f l := by
      rw [hInv i]
      apply Finset.sum_le_sum
      intro l _
      have hExp : μ i * (l + 1 : ℕ) / (T i).val ≤ (B * (u i * β i)) * ((l : ℝ) + 1) := by
        rw [show μ i * (l + 1 : ℕ) / (T i).val = (μ i / (T i).val) * ((l : ℝ) + 1) by push_cast; ring]
        exact mul_le_mul_of_nonneg_right hiTilt (by positivity)
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) ENNReal.toReal_nonneg).trans_eq (mul_comm _ _)
    _ ≤ ∑ l ∈ Finset.range P, f l :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hCut) fun _ _ _ ↦ mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg
    _ ≤ _ := by linarith only [(abs_lt.mp hs).2]

end
end BoseEinstein
