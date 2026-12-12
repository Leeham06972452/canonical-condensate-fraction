import BoseEinstein.SparseProbeWarmBoundedQuarterPhysicalDensity

/-! Choose the entrance duration before choosing the healing-scale duration. -/

namespace BoseEinstein

open Filter MeasureTheory OAI.HardSphere
open scoped ENNReal Topology

noncomputable section

/-- The physical fixed-offset bath budget is absorbed by the retained
coarse population. The entrance duration is chosen using only the initial
constants. The possibly buffer-dependent bulk constant is fixed before the
healing duration is chosen. -/
theorem exists_warmBoundedQuarter_bathScale_of_periodLowerBound
    {Cbath δ A J rStay rClear β₀ : ℝ} (hCbath : 0 ≤ Cbath) (hδ : 0 < δ) (hA : 0 ≤ A)
    (hJ : 0 ≤ J) (hβ₀ : 0 < β₀) (hStay : 0 < rStay) (hClear : 0 < rClear) (M : ℕ)
    {K₁ : ℝ≥0∞} (hK₁ : K₁ ≠ ∞) :
    ∃ start : ℝ, 0 < start ∧ start ≤ β₀ / 4 ∧
    ∀ {K₂ : ℝ≥0∞}, K₂ ≠ ∞ → ∃ arm₀ : ℝ, 0 < arm₀ ∧
    ∀ (sources : ℕ) {H R u t : ℝ}, 0 ≤ H → 0 ≤ R → H ≤ J * R → 0 ≤ u * t → u * t ≤ arm₀ →
    ENNReal.ofReal ((5 * H) ^ 3) * (sources : ℝ≥0∞) * (M : ℝ≥0∞) *
      (2 * (ENNReal.ofReal (Cbath * (Real.sqrt (2 * start) / rStay) ^ 3) +
        (ENNReal.ofReal (1 + 2 * A) * ENNReal.ofReal (4 * Real.pi * 4 ^ 3)) *
          (ENNReal.ofReal (Real.sqrt start / (rClear / 2)) * K₁)) +
        ENNReal.ofReal (4 * u * t) * (ENNReal.ofReal (1 + 2 * A) * K₂)) ≤
      ENNReal.ofReal (δ / 8 * ((sources : ℝ) * R ^ 3)) := by
  let W := (5 * J) ^ 3 * (M : ℝ)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  let err := δ / (16 * (W + 1))
  have hErr : 0 < err := by dsimp only [err]; positivity
  let f (x : ℝ) := 2 * (Cbath * (Real.sqrt (2 * x) / rStay) ^ 3 +
    ((1 + 2 * A) * (4 * Real.pi * 4 ^ 3)) * (Real.sqrt x / (rClear / 2) * K₁.toReal))
  have hf : Continuous f := by unfold f; fun_prop
  have hf₀ : f 0 = 0 := by simp [f]
  have hNear : {x : ℝ | f x < err} ∈ 𝓝 (0 : ℝ) :=
    hf.continuousAt.eventually_lt_const (by rwa [hf₀])
  obtain ⟨radius, hRadius, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let start := min (radius / 2) (β₀ / 4)
  have hStart : 0 < start := lt_min (by positivity) (by positivity)
  have hStart' : start ≤ β₀ / 4 := min_le_right _ _
  have hMem : start ∈ Metric.ball 0 radius := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hStart]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hInitial : f start ≤ err := (show f start < err from hBall hMem).le
  refine ⟨start, hStart, hStart', ?_⟩
  intro K₂ hK₂
  let G := (1 + 2 * A) * K₂.toReal
  have hG : 0 ≤ G := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  let arm₀ := err / (4 * (G + 1))
  have hArm₀ : 0 < arm₀ := by dsimp only [arm₀]; positivity
  refine ⟨arm₀, hArm₀, ?_⟩
  intro sources H R u t hH hR hHR huT hUT
  have hBulk : 4 * u * t * G ≤ err := by
    have h := (le_div_iff₀ (show 0 < 4 * (G + 1) by positivity)).mp hUT
    calc
      4 * u * t * G ≤ 4 * u * t * (G + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by simpa only [mul_assoc] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) huT)
      _ = u * t * (4 * (G + 1)) := by ring
      _ ≤ err := h
  have hA' : 0 ≤ 1 + 2 * A := by positivity
  have hπ : 0 ≤ 4 * Real.pi * 4 ^ 3 := by positivity
  have hStayTerm : 0 ≤ Cbath * (Real.sqrt (2 * start) / rStay) ^ 3 := by positivity
  have hClearTerm : 0 ≤ Real.sqrt start / (rClear / 2) := by positivity
  have hE₁ : 2 * (ENNReal.ofReal (Cbath * (Real.sqrt (2 * start) / rStay) ^ 3) +
      (ENNReal.ofReal (1 + 2 * A) * ENNReal.ofReal (4 * Real.pi * 4 ^ 3)) *
        (ENNReal.ofReal (Real.sqrt start / (rClear / 2)) * K₁)) = ENNReal.ofReal (f start) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hK₁]
    rw [← ENNReal.ofReal_mul hClearTerm, ← ENNReal.ofReal_mul hA',
      ← ENNReal.ofReal_mul (mul_nonneg hA' hπ),
      ← ENNReal.ofReal_add hStayTerm (by positivity), ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hE₂ : ENNReal.ofReal (4 * u * t) * (ENNReal.ofReal (1 + 2 * A) * K₂) =
      ENNReal.ofReal (4 * u * t * G) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hK₂]
    rw [← ENNReal.ofReal_mul hA', ← ENNReal.ofReal_mul]
    simpa only [mul_assoc] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) huT
  rw [hE₁, hE₂]
  refine (mul_le_mul' le_rfl (add_le_add (ENNReal.ofReal_le_ofReal hInitial) (ENNReal.ofReal_le_ofReal hBulk))).trans ?_
  rw [← ENNReal.ofReal_add hErr.le hErr.le, ← ENNReal.ofReal_natCast sources,
    ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (5 * H) ^ 3),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (5 * H) ^ 3 * (sources : ℝ)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (5 * H) ^ 3 * (sources : ℝ) * (M : ℝ))]
  apply ENNReal.ofReal_le_ofReal
  have hG₀ : (5 * H) ^ 3 ≤ (5 * J) ^ 3 * R ^ 3 := by
    calc
      _ ≤ (5 * (J * R)) ^ 3 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hHR (by norm_num)) _
      _ = _ := by ring
  have hSmall : W * (err + err) ≤ δ / 8 := by
    have hδ' : err * (16 * (W + 1)) = δ := div_mul_cancel₀ δ (by positivity)
    nlinarith only [hErr, hδ']
  calc
    _ ≤ ((5 * J) ^ 3 * R ^ 3) * (sources : ℝ) * (M : ℝ) * (err + err) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hG₀ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by positivity)
    _ = (W * (err + err)) * ((sources : ℝ) * R ^ 3) := by dsimp only [W]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hSmall (by positivity)

end
end BoseEinstein


