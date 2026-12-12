import BoseEinstein.SparseProbeWarmLongDensityBudget
import BoseEinstein.SparseProbeWarmBoundedQuarterBathScale

/-! Choose the warm entrance window before the healing duration and
send the direct-bridge winding term to zero in the volume limit. -/

namespace BoseEinstein

open Filter MeasureTheory OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology

noncomputable section

/-- The normalized initial and bulk contact allowance, summed over the
coarse unit cells at every common root offset. -/
def sparseProbeWarmBathCoefficient (C A H u l t rStay rClear : ℝ) (h M : ℕ) (K₁ K₂ : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal ((5 * H) ^ 3) * (h : ℝ≥0∞) * (M : ℝ≥0∞) *
    (2 * (ENNReal.ofReal (C * (Real.sqrt (2 * t) / rStay) ^ 3) +
      (ENNReal.ofReal (1 + 2 * A) * ENNReal.ofReal (4 * Real.pi * 4 ^ 3)) *
        (ENNReal.ofReal (Real.sqrt t / (rClear / 2)) * K₁)) +
      ENNReal.ofReal (4 * u * l) * (ENNReal.ofReal (1 + 2 * A) * K₂))

/-- The window may be chosen below any positive lower bound for the
native period. The permissible arm scale can depend on the resulting bulk constant. -/
theorem exists_sparseProbeWarm_contactScale {C δ A rStay rClear β₀ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hA : 0 ≤ A) (hStay : 0 < rStay) (hClear : 0 < rClear) (hβ₀ : 0 < β₀) (M : ℕ)
    {K₁ : ℝ≥0∞} (hK₁ : K₁ ≠ ∞) :
    ∃ t : ℝ, 0 < t ∧ t ≤ β₀ / 4 ∧
    ∀ {K₂ : ℝ≥0∞}, K₂ ≠ ∞ → ∃ arm₀ : ℝ, 0 < arm₀ ∧
    ∀ (h : ℕ) {H u l : ℝ}, 0 ≤ H → 0 ≤ u * l → u * l ≤ arm₀ →
    sparseProbeWarmBathCoefficient C A H u l t rStay rClear h M K₁ K₂ ≤
      ENNReal.ofReal ((δ / 24) * (h : ℝ) * H ^ 3) := by
  obtain ⟨start, hs, _, hScale⟩ := exists_sparseProbeWarmBoundedQuarter_bathScale
    (δ := δ / 3) (J := 1) hC (by positivity) hA (by norm_num) hStay hClear M hK₁
  let t := min start (β₀ / 4)
  refine ⟨t, lt_min hs (by positivity), min_le_right _ _, ?_⟩
  intro K₂ hK₂
  obtain ⟨arm₀, hArm₀, hScale⟩ := hScale hK₂
  refine ⟨arm₀, hArm₀, ?_⟩
  intro h H u l hH huL hUL
  have ht : t ≤ start := min_le_left _ _
  calc
    _ ≤ sparseProbeWarmBathCoefficient C A H u l start rStay rClear h M K₁ K₂ := by
      unfold sparseProbeWarmBathCoefficient
      gcongr
    _ ≤ _ := by
      have h := hScale h hH hH (by rw [one_mul]) huL hUL
      exact h.trans_eq (congrArg ENNReal.ofReal (by ring))

/-- Use precisely the normalized prefix time required by the physical
half-period bath estimate. -/
theorem exists_sparseProbeWarm_prefixTime (T : Temperature) {β₀ t u : ℝ} (hβ : β₀ ≤ T.val⁻¹)
    (ht : 0 < t) (htβ : t ≤ β₀ / 4) (hu : u ^ 2 ≤ t / 2) :
    ∃ cutoff : Time, 0 < (cutoff : ℝ) ∧ (T.val⁻¹ / 2) * (cutoff : ℝ) = t ∧
      t / 2 + u ^ 2 ≤ (T.val⁻¹ / 2) * (cutoff : ℝ) := by
  have hHalf : 0 < T.val⁻¹ / 2 := half_pos (inv_pos.mpr T.property)
  let d : Time := ⟨t / (T.val⁻¹ / 2), (div_pos ht hHalf).le,
    (div_le_one hHalf).mpr (by linarith only [hβ, htβ, ht])⟩
  have hd : (T.val⁻¹ / 2) * (d : ℝ) = t := mul_div_cancel₀ _ hHalf.ne'
  refine ⟨d, div_pos ht hHalf, hd, ?_⟩
  rw [hd]
  linarith only [hu]

/-- After the bath constant is fixed, the field and self action fit a
single budget by reducing the coupling and duration independently. -/
theorem exists_sparseProbeWarm_dryScale {B J : ℝ} (hB : 0 ≤ B) (hJ : 0 ≤ J) :
    ∃ ε₀ arm₀ : ℝ, 0 < ε₀ ∧ 0 < arm₀ ∧
    ∀ {ε u l err : ℝ}, ε ≤ ε₀ → u * l ≤ arm₀ → err ≤ 1 / 8 →
      1 / 2 ≤ (1 - B * (Real.exp (1 / 4) * ε)) - (J * u * l + err) := by
  let ε₀ := (1 / 8) / ((B + 1) * Real.exp (1 / 4))
  let arm₀ := (1 / 8) / (J + 1)
  have hε : 0 < ε₀ := by dsimp only [ε₀]; positivity
  have hArm : 0 < arm₀ := by dsimp only [arm₀]; positivity
  refine ⟨ε₀, arm₀, hε, hArm, ?_⟩
  intro ε u l err hε' hArm' hErr
  have hField : B * (Real.exp (1 / 4) * ε) ≤ 1 / 8 := by
    calc
      _ ≤ B * (Real.exp (1 / 4) * ε₀) := by gcongr
      _ ≤ (B + 1) * (Real.exp (1 / 4) * ε₀) := by gcongr; linarith
      _ = _ := by
        rw [← mul_assoc]
        exact mul_div_cancel₀ _ (by positivity)
  have hSelf : J * u * l ≤ 1 / 8 := by
    calc
      _ = J * (u * l) := by ring
      _ ≤ J * arm₀ := by gcongr
      _ ≤ (J + 1) * arm₀ := by gcongr; linarith
      _ = _ := mul_div_cancel₀ _ (by positivity)
  linarith only [hField, hSelf, hErr]

/-- Enlarging the normalized pin bound only enlarges the two winding
events controlling the direct warm bridge. -/
theorem sparseWarmSelfWindingTail_mono_pin (L a : ℝ) (ha : 0 ≤ a) :
    Monotone (sparseWarmSelfWindingTail L a) := by
  intro H H' hH
  unfold sparseWarmSelfWindingTail
  apply add_le_add
  all_goals
    apply measure_mono
    intro ω hω
    exact hω.trans_le (mul_le_mul_of_nonneg_left (add_le_add hH le_rfl) ha)

/-- In fixed winding normalization the exact finite-mesh winding error
vanishes uniformly over the admissible coarse widths. -/
theorem eventually_sparseProbeWarm_winding_le {κ : Type*} {box : Filter κ} (L : κ → SideLength)
    (hSide : Tendsto (fun s ↦ (L s).val) box atTop) {c₀ l η : ℝ}
    (hc₀ : 0 < c₀) (hl : 0 < l) (hη : 0 < η) (n : ℕ) :
    ∀ᶠ s in box, ∀ {H : ℝ}, 0 ≤ H → c₀ * H ^ 2 ≤ l →
      ((n : ℝ≥0∞) * sparseWarmSelfWindingTail (L s).val (Real.sqrt (2 * l))
        (8 * H / Real.sqrt (2 * l))).toReal ≤ η := by
  let G := 8 / Real.sqrt (2 * c₀)
  have hW : Tendsto (fun s ↦ (n : ℝ≥0∞) * sparseWarmSelfWindingTail (L s).val (Real.sqrt (2 * l)) G) box (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using ENNReal.Tendsto.const_mul
      ((tendsto_sparseWarmSelfWindingTail (Real.sqrt (2 * l)) G).comp hSide) (Or.inr (ENNReal.natCast_ne_top n))
  filter_upwards [hW.eventually_lt_const (ENNReal.ofReal_pos.mpr hη)] with s hs H hH hRatio
  have hSqrt : 0 < Real.sqrt (2 * l) := Real.sqrt_pos_of_pos (by positivity)
  have hSqrt₀ : 0 < Real.sqrt (2 * c₀) := Real.sqrt_pos_of_pos (by positivity)
  have hHR : H * Real.sqrt (2 * c₀) ≤ Real.sqrt (2 * l) := by
    have hSq : 2 * c₀ * H ^ 2 ≤ 2 * l := by linarith only [hRatio]
    have hLe := Real.sqrt_le_sqrt hSq
    rwa [Real.sqrt_mul (by positivity : 0 ≤ 2 * c₀), Real.sqrt_sq hH, mul_comm] at hLe
  have hG : 8 * H / Real.sqrt (2 * l) ≤ G := by
    apply (div_le_div_iff₀ hSqrt hSqrt₀).mpr
    nlinarith only [hHR]
  have hLower := sparseWarmSelfWindingTail_mono_pin (L s).val (Real.sqrt (2 * l)) hSqrt.le hG
  have hUpper : (n : ℝ≥0∞) * sparseWarmSelfWindingTail (L s).val (Real.sqrt (2 * l))
        (8 * H / Real.sqrt (2 * l)) ≤ ENNReal.ofReal η := (mul_le_mul' le_rfl hLower).trans hs.le
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hUpper
  simpa only [ENNReal.toReal_ofReal hη.le] using hReal

end
end BoseEinstein
