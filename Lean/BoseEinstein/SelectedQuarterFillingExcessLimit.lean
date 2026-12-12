import BoseEinstein.SelectedQuarterFillingPhysicalData

/-! The exact original tilted-sector defect vanishes on the selected surface scale. -/
namespace BoseEinstein

open Filter Set GoodSiteRouting GoodSiteWitness
open scoped Topology

noncomputable section

/-- The active quarter-sector excess has a negligible healing surface cost
along every fixed nominal scale and balanced selected test family. -/
theorem selectedQuarterFillingTest_excessLimit
    {I : Type} {l : Filter I} {coarseFactor base : ℕ} (hBase : 0 < base)
    {ζ gain nominal : ℝ} (hNom : 1 ≤ nominal) (hζ : ζ < 1) (hGain : gain ∈ Icc (0 : ℝ) 1)
    (b : I → Box) (v : I → Interaction) (T : I → Temperature) (K μ slope : I → ℝ)
    {β₀ : ℝ} (hK : Tendsto K l atTop)
    (s : ∀ i, WarmSelectedQuarterFillingTest coarseFactor base ζ gain nominal (b i) (v i) (T i) (K i) (μ i))
    (hSupport : ∀ᶠ i in l, SelectedQuarterPhysicalSupport (b i) (v i) (T i) (K i) (μ i) β₀ (slope i)) :
    Tendsto (fun i ↦ (s i).excess / (((s i).coarse.card : ℝ) * K i)) l (𝓝 0) ∧
      ∀ᶠ i in l, 0 ≤ (s i).excess ∧ (s i).excess ≤ ((s i).coarse.card : ℝ) * K i := by
  let r (i : I) := (s i).mesh.fineSide
  let C : ℝ := ((2 * (coarseFactor * base) + 1 : ℕ) : ℝ) ^ 3 * (54 * (4 : ℝ) ^ ζ) / 32
  have hR : ∀ i, 0 ≤ r i := fun i ↦ zero_le_one.trans (hNom.trans (s i).mesh.fineSide_mem.1)
  have hSmall : Tendsto (fun i ↦ r i / K i) l (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hK).const_mul ((base : ℝ) * nominal)
    refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero, div_eq_mul_inv] using h)
    · filter_upwards [hSupport] with i hi
      exact div_nonneg (hR i) (zero_le_one.trans hi.healing)
    · filter_upwards [hSupport] with i hi
      exact div_le_div_of_nonneg_right (s i).mesh.fineSide_mem.2.le (zero_le_one.trans hi.healing)
  have hExp : 0 < 1 - ζ := sub_pos.mpr hζ
  have hPow : Tendsto (fun i ↦ C * (r i / K i) ^ (1 - ζ)) l (𝓝 0) := by
    have h := (((Real.continuousAt_rpow_const 0 _ (.inr hExp.le)).tendsto.comp hSmall).const_mul C)
    simpa only [Real.zero_rpow hExp.ne', mul_zero, Function.comp_apply] using h
  have hEvent : ∀ᶠ i in l, 0 ≤ (s i).excess ∧
      (s i).excess / (((s i).coarse.card : ℝ) * K i) ≤ C * (r i / K i) ^ (1 - ζ) := by
    filter_upwards [hSupport, hK.eventually_ge_atTop ((base : ℝ) * nominal)] with i hi hKi
    exact (s i).excess_div_surface_le hBase (zero_lt_one.trans_le hi.healing)
      ((s i).mesh.fineSide_mem.2.le.trans hKi) hGain hi.density hi.partition (hi.removal (s i).sector)
  have hLimit : Tendsto (fun i ↦ (s i).excess / (((s i).coarse.card : ℝ) * K i)) l (𝓝 0) := by
    refine squeeze_zero' ?_ (hEvent.mono (fun _ hi ↦ hi.2)) hPow
    filter_upwards [hEvent, hSupport] with i hi hS
    exact div_nonneg hi.1 (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hS.healing))
  refine ⟨hLimit, ?_⟩
  filter_upwards [hEvent, hSupport, hLimit.eventually_lt_const zero_lt_one] with i hi hS hTiny
  have hDen : 0 < ((s i).coarse.card : ℝ) * K i :=
    mul_pos (Nat.cast_pos.mpr (s i).nonempty.card_pos) (zero_lt_one.trans_le hS.healing)
  exact ⟨hi.1, by simpa only [one_mul] using (div_le_iff₀ hDen).mp hTiny.le⟩

end
end BoseEinstein
