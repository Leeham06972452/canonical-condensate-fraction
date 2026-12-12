import BoseEinstein.SparseProbeWarmBoundedQuarterGroupedDensity
import BoseEinstein.SparseProbeWholePeriodClock

/-! Choose the warm healing duration and then absorb the winding term in volume. -/

namespace BoseEinstein

open Filter MeasureTheory MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open scoped Topology ENNReal

noncomputable section

/-- The exact self-contact budget at the rounded many-period clock holds
after first choosing a sufficiently small healing duration and then
taking the thermodynamic limit at each fixed temperature and repulsion. -/
theorem eventually_sparseProbeWarmBoundedQuarter_self_le
    {κ : Type*} {box : Filter κ} (L : κ → SideLength) (hSide : Tendsto (fun s ↦ (L s).val) box atTop)
    {Cself c₀ δ U : ℝ} (hCself : 0 ≤ Cself) (hδ : 0 < δ) (hU : 0 ≤ U) :
    ∃ arm₀ : ℝ, 0 < arm₀ ∧ ∀ {arm u β : ℝ} (T : Temperature),
      0 < arm → arm ≤ arm₀ → 0 < u → 0 < β → u * β ≤ arm / 2 → T.val⁻¹ = β / (4 * Real.pi) →
      let k := sparseWholePeriodArmIndex u β arm
      let t := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
      let count := sparseWarmPhysicalMeshSize u (T.val⁻¹ / 2)
      ∀ᶠ s in box,
        ENNReal.ofReal (Cself * u * t) + ((count * (2 * halfPieces k) ^ 2 : ℕ) : ℝ≥0∞) *
          sparseWarmSelfWindingTail (L s).val (Real.sqrt (2 * t)) (8 / Real.sqrt (2 * c₀)) ≤
          ENNReal.ofReal (δ / (8 * (U + 1))) := by
  let threshold := δ / (16 * (U + 1))
  have hThreshold : 0 < threshold := by dsimp only [threshold]; positivity
  let arm₀ := (4 * Real.pi) * threshold / (Cself + 1)
  have hArm₀ : 0 < arm₀ := by dsimp only [arm₀]; positivity
  refine ⟨arm₀, hArm₀, ?_⟩
  intro arm u β T hArm hArm' hu hβ hSmall hInv k t count
  have hClock := (sparseWholePeriodArmClock_duration_bounds hu hβ hArm hSmall).2
  change (halfPieces k : ℝ) * (β / 2) ≤ arm / u at hClock
  have hUT : (4 * Real.pi) * (u * t) ≤ arm := by
    have h := mul_le_mul_of_nonneg_left hClock hu.le
    rwa [mul_div_cancel₀ _ hu.ne', show u * ((halfPieces k : ℝ) * (β / 2)) = 4 * Real.pi * (u * t) by
      dsimp only [t]; rw [hInv]; field_simp] at h
  have hSelf : Cself * u * t ≤ threshold := by
    have ht : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) (by have := T.property; positivity)
    have huT : 0 ≤ u * t := mul_nonneg hu.le ht
    have hB := (le_div_iff₀ (show 0 < Cself + 1 by positivity)).mp (hUT.trans hArm')
    have hC := (mul_le_mul_of_nonneg_right (show Cself ≤ Cself + 1 by linarith) huT)
    apply le_of_mul_le_mul_left (a := 4 * Real.pi) _ (by positivity)
    calc
      _ = (4 * Real.pi) * (Cself * (u * t)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hC (by positivity)
      _ = (4 * Real.pi * (u * t)) * (Cself + 1) := by ring
      _ ≤ _ := hB
  let n : ℝ≥0∞ := ((count * (2 * halfPieces k) ^ 2 : ℕ) : ℝ≥0∞)
  have hW : Tendsto (fun s ↦ n * sparseWarmSelfWindingTail (L s).val
      (Real.sqrt (2 * t)) (8 / Real.sqrt (2 * c₀))) box (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, n] using ENNReal.Tendsto.const_mul
      ((tendsto_sparseWarmSelfWindingTail (Real.sqrt (2 * t)) (8 / Real.sqrt (2 * c₀))).comp hSide)
      (Or.inr (ENNReal.natCast_ne_top _))
  filter_upwards [hW.eventually_lt_const (ENNReal.ofReal_pos.mpr hThreshold)] with s hs
  refine (add_le_add (ENNReal.ofReal_le_ofReal hSelf) hs.le).trans_eq ?_
  rw [← ENNReal.ofReal_add hThreshold.le hThreshold.le]
  congr 1
  dsimp only [threshold]
  field_simp
  norm_num

end
end BoseEinstein
