import BoseEinstein.CanonicalJointGoodSiteMarkTail

/-! A common exponential rate for the physical whole-period mark shortage. -/

namespace BoseEinstein

open Classical Filter MeasureTheory ProbabilityTheory Set MarkedSegment
open scoped Topology
open scoped ENNReal

noncomputable section

/-- An unordered factorial coefficient retains its geometric factor after
enlarging the single-path activity by a factor of two. -/
theorem factorialCoefficient_le_exp_log_two (A : ℝ≥0∞) (hA : A ≠ ∞) (k : ℕ) :
    A ^ k / (k.factorial : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (2 * A.toReal - (k : ℝ) * Real.log 2)) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr k.factorial_pos)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  calc
    A.toReal ^ k / (k.factorial : ℝ) =
        ((2 * A.toReal) ^ k / (k.factorial : ℝ)) / (2 : ℝ) ^ k := by
      rw [mul_pow]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (Real.pow_div_factorial_le_exp _ (by positivity) k) (by positivity)

/-- The physical escape counts and the marked diameter coefficient enter
the same base as the two Laplace estimates and the Bernoulli error. The
factor six is uniform in the number of sites, including an empty list. -/
theorem canonicalMarkedLoop_measure_jointGoodSiteMarkTail_pow_of_costs {I : Type*}
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    (J : Finset I) (A : I → Set (Torus b.side)) (hA : ∀ i ∈ J, MeasurableSet (A i))
    {D : Set (Torus b.side)} (hD : MeasurableSet D)
    (Q k escapeCount diameterCount : ℕ) (R : ℝ) (hPQ : halfPieces k ≤ Q)
    (α : Icc (0 : ℝ) 1) (hα : 0 < (α : ℝ)) (hαP : 4 * (halfPieces k : ℝ) * (α : ℝ) ≤ 1 / 2)
    {field fieldShort thermal margin scale m rate : ℝ} (hfield : 0 ≤ field) (hfieldShort : 0 ≤ fieldShort)
    (hPressure : canonicalStaticFieldPressure b v T (D.indicator 1) (-field * T.val) ≤
      T.val * (-field * ((thermal + margin) * scale)))
    (hShort : mgf (canonicalShortCycleProbeCount b T D Q) (canonicalLoopMeasure b v T) fieldShort ≤
      Real.exp (fieldShort * ((thermal + margin / 8) * scale)))
    (hReserve : m / (α : ℝ) + escapeCount ≤ (margin / 4) * scale)
    (u : I → ℝ) (hu : (∑ i ∈ J, u i) + diameterCount ≤ m / 20)
    {escapeActivity : ℝ≥0∞} (hEscapeActivity : escapeActivity ≠ ∞)
    (hEscape : ∀ i : Bool, canonicalLoopMeasure b v T
      {p | escapeCount ≤ (canonicalProbeEscapingLabels b D (⋃ j ∈ J, A j) (canonicalLoopHalfPath b T i p)).card} ≤
      escapeActivity ^ escapeCount / (escapeCount.factorial : ℝ≥0∞))
    (diameterCost : ℝ)
    (hDiameter : (∫⁻ p, ∑ S ∈ admissibleCollections p.1 (halfPieces k + 1) (k + 1)
      (canonicalTerminalLargeDiameterLabels b T (⋃ j ∈ J, A j) Q k R p) diameterCount,
      ∏ _i ∈ S, (unitInterval.toNNReal α : ℝ≥0∞) ∂canonicalLoopMeasure b v T) ≤
      ENNReal.ofReal (Real.exp (diameterCost - (diameterCount : ℝ) * Real.log 2)))
    (hTotalRate : (J.card : ℝ) * rate ≤ field * (margin * scale / 2))
    (hShortRate : (J.card : ℝ) * rate ≤ fieldShort * (margin * scale / 8))
    (hMarkRate : (J.card : ℝ) * rate ≤ m / 80)
    (hEscapeRate : (J.card : ℝ) * rate ≤ (escapeCount : ℝ) * Real.log 2 - 2 * escapeActivity.toReal)
    (hDiameterRate : (J.card : ℝ) * rate ≤ (diameterCount : ℝ) * Real.log 2 - diameterCost) :
    canonicalMarkedLoopMeasure b v T α {p | ∀ j ∈ J,
      ((canonicalTerminalShortDiameterEligibleLabels b T (A j) Q k R p).card : ℝ) ≤ u j} ≤
      ENNReal.ofReal ((6 * Real.exp (-rate)) ^ J.card) := by
  let E := ENNReal.ofReal (Real.exp (-((J.card : ℝ) * rate)))
  have hexp {x : ℝ} (hx : (J.card : ℝ) * rate ≤ x) : ENNReal.ofReal (Real.exp (-x)) ≤ E :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hx))
  have hEscapeCost : ENNReal.ofReal (Real.exp (2 * escapeActivity.toReal -
      (escapeCount : ℝ) * Real.log 2)) ≤ E := by
    rw [← neg_sub]
    exact hexp hEscapeRate
  have hDiameterCost : ENNReal.ofReal (Real.exp (diameterCost -
      (diameterCount : ℝ) * Real.log 2)) ≤ E := by
    rw [← neg_sub]
    exact hexp hDiameterRate
  have hEscape' (i : Bool) := (hEscape i).trans
    ((factorialCoefficient_le_exp_log_two escapeActivity hEscapeActivity escapeCount).trans hEscapeCost)
  have hDiameter' := hDiameter.trans hDiameterCost
  have hTail := canonicalMarkedLoop_measure_jointGoodSiteMarkTail b v T hZ J A hA hD Q k escapeCount
    diameterCount R hPQ α hα hαP hfield hfieldShort hPressure hShort hReserve u hu
    (fun _ ↦ E) hEscape' E hDiameter'
  by_cases hJ : J.card = 0
  · rw [hJ, pow_zero, ENNReal.ofReal_one]
    let _ : IsProbabilityMeasure (canonicalLoopMeasure b v T) := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
    let _ : IsProbabilityMeasure (markLaw (ι := Fin b.particles) α) := by unfold markLaw; infer_instance
    unfold canonicalMarkedLoopMeasure
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hJpos : 1 ≤ J.card := by omega
  have hSix : (6 : ℝ) ≤ 6 ^ J.card := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 6) hJpos)
  refine hTail.trans ?_
  rw [ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
  calc
    _ ≤ (E + E) + (E + E) + E + E := by
      simpa only [Fintype.sum_bool, ← neg_mul, ← neg_div] using
        add_le_add (add_le_add (add_le_add (add_le_add (hexp hTotalRate) (hexp hShortRate))
          (show E + E ≤ E + E from le_rfl)) (hexp hMarkRate)) (show E ≤ E from le_rfl)
    _ = ENNReal.ofReal (6 * Real.exp (-((J.card : ℝ) * rate))) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
      change (E + E) + (E + E) + E + E = ENNReal.ofReal 6 * E
      calc
        _ = ((1 + 1) + (1 + 1) + 1 + 1 : ℝ≥0∞) * E := by simp only [add_mul, one_mul]
        _ = _ := by norm_num
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_pow, ← Real.exp_nat_mul, show (J.card : ℝ) * -rate = -((J.card : ℝ) * rate) by ring]
      exact mul_le_mul_of_nonneg_right hSix (Real.exp_nonneg _)

/-- The Gaussian activity per tested site in the actual canonical half-path
escape estimate, with `R` the clearance to the outside of the larger probe. -/
def warmProbeEscapeActivity (T : Temperature) (C M : ℝ≥0∞) (c r R : ℝ) : ℝ≥0∞ :=
  C * (ENNReal.ofReal ((1 + r) ^ 3) *
    (3 * M * ENNReal.ofReal (Real.exp (-c * ((R / Real.sqrt (T.val⁻¹ / 2)) / 36) ^ 2))) ^
      (1 / 2 : ℝ))

theorem warmProbeEscapeActivity_ne_top (T : Temperature) {C M : ℝ≥0∞}
    (hC : C ≠ ∞) (hM : M ≠ ∞) (c r R : ℝ) : warmProbeEscapeActivity T C M c r R ≠ ∞ := by
  refine ENNReal.mul_ne_top hC (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
  exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hM) ENNReal.ofReal_ne_top)

/-- A fixed fractional buffer makes the escape coefficient negligible
relative to the volume of one probe. -/
theorem tendsto_warmProbeEscapeActivity_div_cube (T : Temperature) (C M : ℝ≥0∞)
    {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    Tendsto (fun r : ℝ ↦ (warmProbeEscapeActivity T C M c r (κ * r)).toReal / r ^ 3)
      atTop (𝓝 0) := by
  let d := κ / Real.sqrt (T.val⁻¹ / 2) / 36
  let K := C.toReal * (3 * M.toReal) ^ (1 / 2 : ℝ)
  have ht : 0 < T.val := T.property
  have hd : 0 < d := by dsimp [d]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hExp : Tendsto (fun r : ℝ ↦ Real.exp (-(c / 2) * (d * r) ^ 2)) atTop (𝓝 0) := by
    have hLin : Tendsto (fun r : ℝ ↦ d * r) atTop atTop := tendsto_id.const_mul_atTop hd
    have hSq : Tendsto (fun r : ℝ ↦ (d * r) ^ 2) atTop atTop := by
      simpa only [pow_two] using hLin.atTop_mul_atTop₀ hLin
    have hRate : Tendsto (fun r : ℝ ↦ c / 2 * (d * r) ^ 2) atTop atTop :=
      hSq.const_mul_atTop (half_pos hc)
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hRate).congr fun r ↦ ?_
    change Real.exp (-(c / 2 * (d * r) ^ 2)) = _
    rw [neg_mul]
  have hUpper := hExp.const_mul (K * 8)
  rw [mul_zero] at hUpper
  refine squeeze_zero' ?_ ?_ hUpper
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    exact div_nonneg ENNReal.toReal_nonneg (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have harg : ((κ * r / Real.sqrt (T.val⁻¹ / 2)) / 36) = d * r := by unfold d; ring
  have hRatio : (1 + r) ^ 3 / r ^ 3 ≤ 8 := by
    have hPow := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + r) (show 1 + r ≤ 2 * r by linarith) 3
    rw [mul_pow] at hPow
    exact (div_le_iff₀ (by positivity)).2 (by norm_num at hPow ⊢; exact hPow)
  unfold warmProbeEscapeActivity
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ (1 + r) ^ 3 by positivity),
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofNat, harg]
  rw [Real.mul_rpow (by positivity : 0 ≤ 3 * M.toReal) (Real.exp_nonneg _), ← Real.exp_mul]
  have hExponent : -c * (d * r) ^ 2 * (1 / 2) = -(c / 2) * (d * r) ^ 2 := by ring
  rw [hExponent]
  calc
    _ = K * ((1 + r) ^ 3 / r ^ 3) * Real.exp (-(c / 2) * (d * r) ^ 2) := by dsimp [K]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio hK) (Real.exp_nonneg _)

/-- In the dilute hard-sphere law a local geometric buffer supplies both
half-leg escape terms. The remaining costs are the repulsive pressure,
the short-cycle moment, and the whole-period marked diameter coefficient. -/
theorem exists_uniform_canonicalWarmGoodSiteMarkTail {I : Type*} (a : {a : ℝ // 0 < a})
    (T : Temperature) {density : ℝ} (hDensity : 0 < density)
    (hDilute : 8 * density * (20 * a.val) ^ 3 ≤ 1) :
    ∃ (C M : ℝ≥0∞) (c : ℝ), C ≠ ∞ ∧ M ≠ ∞ ∧ 0 < c ∧
      ∀ (b : Box), 20 * a.val ≤ b.side.val → 1 ≤ b.side.val →
      (b.particles : ℝ) ≤ density * b.volume →
      0 < interactionPartitionFunction b (.hardSphere a) T →
      ∀ (J : Finset I) (A : I → Set (Torus b.side)), (∀ i ∈ J, MeasurableSet (A i)) →
      ∀ {D : Set (Torus b.side)}, MeasurableSet D →
      ∀ (z : I → Torus b.side) {r R : ℝ}, 0 ≤ r → 0 ≤ R →
      (∀ x ∈ D, ∃ i ∈ J, torusDistance b.side (z i) x ≤ r) →
      (∀ x ∈ D, ∀ y ∉ ⋃ i ∈ J, A i, R < torusDistance b.side x y) →
      ∀ (Q k escapeCount diameterCount : ℕ) (diameter : ℝ), halfPieces k ≤ Q →
      ∀ (α : Icc (0 : ℝ) 1), 0 < (α : ℝ) → 4 * (halfPieces k : ℝ) * (α : ℝ) ≤ 1 / 2 →
      ∀ {field fieldShort thermal margin scale m rate : ℝ}, 0 ≤ field → 0 ≤ fieldShort →
      canonicalStaticFieldPressure b (.hardSphere a) T (D.indicator 1) (-field * T.val) ≤
        T.val * (-field * ((thermal + margin) * scale)) →
      mgf (canonicalShortCycleProbeCount b T D Q) (canonicalLoopMeasure b (.hardSphere a) T) fieldShort ≤
        Real.exp (fieldShort * ((thermal + margin / 8) * scale)) →
      m / (α : ℝ) + escapeCount ≤ (margin / 4) * scale →
      ∀ (u : I → ℝ), (∑ i ∈ J, u i) + diameterCount ≤ m / 20 →
      ∀ (diameterCost : ℝ), (∫⁻ p, ∑ S ∈ admissibleCollections p.1 (halfPieces k + 1) (k + 1)
        (canonicalTerminalLargeDiameterLabels b T (⋃ j ∈ J, A j) Q k diameter p) diameterCount,
        ∏ _i ∈ S, (unitInterval.toNNReal α : ℝ≥0∞) ∂canonicalLoopMeasure b (.hardSphere a) T) ≤
        ENNReal.ofReal (Real.exp (diameterCost - (diameterCount : ℝ) * Real.log 2)) →
      (J.card : ℝ) * rate ≤ field * (margin * scale / 2) →
      (J.card : ℝ) * rate ≤ fieldShort * (margin * scale / 8) →
      (J.card : ℝ) * rate ≤ m / 80 →
      (J.card : ℝ) * rate ≤ (escapeCount : ℝ) * Real.log 2 -
        2 * (J.card : ℝ) * (warmProbeEscapeActivity T C M c r R).toReal →
      (J.card : ℝ) * rate ≤ (diameterCount : ℝ) * Real.log 2 - diameterCost →
      canonicalMarkedLoopMeasure b (.hardSphere a) T α {p | ∀ j ∈ J,
        ((canonicalTerminalShortDiameterEligibleLabels b T (A j) Q k diameter p).card : ℝ) ≤ u j} ≤
        ENNReal.ofReal ((6 * Real.exp (-rate)) ^ J.card) := by
  obtain ⟨C, M, c, hC, hM, hc, hDom⟩ := exists_uniform_canonicalProbeEscapeTail (I := I) a T hDensity hDilute
  refine ⟨C, M, c, hC, hM, hc, ?_⟩
  intro b hSide hL hN hZ J A hA D hD z r R hr hR hProbe hClear Q k e n diameter hPQ α hα hαP
    field fieldShort thermal margin scale m rate hf hf' hPressure hShort hReserve u hu cost hDiameter
    hTotalRate hShortRate hMarkRate hEscapeRate hDiameterRate
  let activity := (J.card : ℝ≥0∞) * warmProbeEscapeActivity T C M c r R
  have hActivity : activity ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (warmProbeEscapeActivity_ne_top T hC hM c r R)
  have hEscape (i : Bool) := hDom b hSide hL hN hD (J.measurableSet_biUnion hA) J z hr hR hProbe hClear i e
  refine canonicalMarkedLoop_measure_jointGoodSiteMarkTail_pow_of_costs b (.hardSphere a) T
    hZ J A hA hD Q k e n diameter hPQ α hα hαP hf hf' hPressure hShort hReserve
    u hu hActivity (fun i ↦ by simpa only [activity, warmProbeEscapeActivity, mul_left_comm] using hEscape i)
    cost hDiameter hTotalRate hShortRate hMarkRate ?_ hDiameterRate
  simpa only [activity, ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_assoc] using hEscapeRate

/-- A common rate diverging with the probe size gives the required
vanishing per-site base. -/
theorem tendsto_warmGoodSiteMarkBase {ι : Type*} {l : Filter ι} {rate : ι → ℝ}
    (hRate : Tendsto rate l atTop) : Tendsto (fun i ↦ 6 * Real.exp (-(rate i))) l (𝓝 0) := by
  simpa only [Function.comp_apply, mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hRate).const_mul 6

/-- Integer thresholds leave enough of the unmarked population for
thinning and enough of the marked population for both the diameter loss
and the site quota. `width` is the unmarked occupation per site available
from the long-cycle lower tail. -/
theorem warmGoodSiteMark_countReserves {I : Type*} (J : Finset I) (u : I → ℝ)
    {α width margin scale escapeActivity diameterCost rate : ℝ}
    (hα : 0 < α) (hWidth : 4 ≤ width) (hMarked : 160 ≤ α * width)
    (hVolume : (J.card : ℝ) * width ≤ (margin / 4) * scale)
    (hSite : ∀ i ∈ J, u i ≤ α * width / 80)
    (hEscapeCost : 2 * escapeActivity ≤ (J.card : ℝ) * (width / 8 * Real.log 2))
    (hDiameterCost : diameterCost ≤ (J.card : ℝ) * (α * width / 320 * Real.log 2))
    (hRateEscape : rate ≤ width / 8 * Real.log 2)
    (hRateDiameter : rate ≤ α * width / 320 * Real.log 2)
    (hRateMarks : rate ≤ α * width / 160) :
    let escapeCount := J.card * ⌊width / 2⌋₊
    let diameterCount := J.card * ⌊α * width / 80⌋₊
    let m := (J.card : ℝ) * (α * width / 2)
    m / α + escapeCount ≤ (margin / 4) * scale ∧
      (∑ i ∈ J, u i) + diameterCount ≤ m / 20 ∧
      (J.card : ℝ) * rate ≤ m / 80 ∧
      (J.card : ℝ) * rate ≤ (escapeCount : ℝ) * Real.log 2 - 2 * escapeActivity ∧
      (J.card : ℝ) * rate ≤ (diameterCount : ℝ) * Real.log 2 - diameterCost := by
  intro escapeCount diameterCount m
  have hn : 0 ≤ (J.card : ℝ) := Nat.cast_nonneg _
  have hLog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have floorLower {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one x]
  have hE := Nat.floor_le (show 0 ≤ width / 2 by linarith)
  have hE' : width / 4 ≤ (⌊width / 2⌋₊ : ℝ) := by
    linarith only [floorLower (show 2 ≤ width / 2 by linarith)]
  have hD := Nat.floor_le (show 0 ≤ α * width / 80 by linarith)
  have hD' : α * width / 160 ≤ (⌊α * width / 80⌋₊ : ℝ) := by
    linarith only [floorLower (show 2 ≤ α * width / 80 by linarith)]
  have hEscapeHigh : (escapeCount : ℝ) ≤ (J.card : ℝ) * (width / 2) := by
    simpa only [escapeCount, Nat.cast_mul] using mul_le_mul_of_nonneg_left hE hn
  have hEscapeLow : (J.card : ℝ) * (width / 4) ≤ (escapeCount : ℝ) := by
    simpa only [escapeCount, Nat.cast_mul] using mul_le_mul_of_nonneg_left hE' hn
  have hDiameterHigh : (diameterCount : ℝ) ≤ (J.card : ℝ) * (α * width / 80) := by
    simpa only [diameterCount, Nat.cast_mul] using mul_le_mul_of_nonneg_left hD hn
  have hDiameterLow : (J.card : ℝ) * (α * width / 160) ≤ (diameterCount : ℝ) := by
    simpa only [diameterCount, Nat.cast_mul] using mul_le_mul_of_nonneg_left hD' hn
  have hU : (∑ i ∈ J, u i) ≤ (J.card : ℝ) * (α * width / 80) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hSite
  have hm : m / α = (J.card : ℝ) * (width / 2) := by
    dsimp [m]
    field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hm]
    linarith only [hEscapeHigh, hVolume]
  · dsimp only [m]
    linarith only [hU, hDiameterHigh]
  · have hRate := mul_le_mul_of_nonneg_left hRateMarks hn
    dsimp only [m]
    linarith only [hRate]
  · have hElog := mul_le_mul_of_nonneg_right hEscapeLow hLog
    have hRate := mul_le_mul_of_nonneg_left hRateEscape hn
    linarith only [hElog, hRate, hEscapeCost]
  · have hDlog := mul_le_mul_of_nonneg_right hDiameterLow hLog
    have hRate := mul_le_mul_of_nonneg_left hRateDiameter hn
    linarith only [hDlog, hRate, hDiameterCost]

end
end BoseEinstein
