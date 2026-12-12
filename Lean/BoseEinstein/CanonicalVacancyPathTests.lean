import BoseEinstein.HardSphereCloseChain
import BoseEinstein.SingletonLocalDiameter
import BoseEinstein.SingletonPathModulus
import BoseEinstein.SingletonSmallBall
import BoseEinstein.TorusPairClearance

/-!
# Uniform probability bounds on the local tests for vacancy groups
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal Topology

noncomputable section

/-- An ordered tuple of distinct labels passes a path test. -/
def canonicalOrderedPathEvent (b : Box) (k : ℕ) (S : Set (ConfigurationPath k b.side)) :
    Set (ConfigurationPath b.particles b.side) :=
  ⋃ e : Fin k ↪ Fin b.particles, restrictConfigurationPath b e ⁻¹' S

set_option maxHeartbeats 850000 in
theorem measureReal_canonicalOrderedPathEvent_le (b : Box) (v : Interaction) (T : Temperature)
    (k : ℕ) {S : Set (ConfigurationPath k b.side)} (hS : MeasurableSet S) {C : ℝ} (hC : 0 ≤ C)
    (hDom : canonicalHalfFactorialPathMeasure b v T k ≤
      (ENNReal.ofReal C) ^ k • freePathLaw k b.side (T.val⁻¹ / 2)) :
    (canonicalHalfPathMeasure b v T).real (canonicalOrderedPathEvent b k S) ≤
      C ^ k * (freePathLaw k b.side (T.val⁻¹ / 2)).real S := by
  let μ := freePathLaw k b.side (T.val⁻¹ / 2)
  let _ : IsFiniteMeasure μ := by unfold μ freePathLaw; infer_instance
  let Q := (ENNReal.ofReal C) ^ k
  have h := (measure_canonicalHalfPath_orderedEvent_le b v T k hS).trans (hDom S)
  change canonicalHalfPathMeasure b v T (canonicalOrderedPathEvent b k S) ≤ (Q • μ) S at h
  rw [Measure.smul_apply, smul_eq_mul] at h
  have hQ : Q ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top hQ (measure_ne_top μ S)) h
  simpa only [Measure.real_def, Q, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hC] using hR

/-- The five path events excluded at a regular vacancy center. -/
def vacancyPathDefects (b : Box) (z : Torus b.side) (a r gap : ℝ) (m : ℕ) (δ : ℝ → ℝ) :
    Fin 5 → Set (ConfigurationPath b.particles b.side) :=
  let R := (m + 12 : ℝ) * a
  ![canonicalCloseChainDuring b z a (6 * a) (3 * a) m,
    canonicalOrderedPathEvent b 1
      ({ω | pathVisitsBall b.side (5 * R) z 0 ω} ∩ {ω | R / 4 < intervalDiameter 0 1 ω}),
    canonicalOrderedPathEvent b 1
      ({ω | pathVisitsBall b.side (5 * R) z 0 ω} ∩ (singletonPathModulus b.side δ)ᶜ),
    canonicalOrderedPathEvent b 1 {ω | pathVisitsBall b.side r z 0 ω},
    canonicalOrderedPathEvent b 2 (confinedPairSmallPositiveClearance b.side z a (6 * R) gap)]

set_option maxHeartbeats 1950000 in
/-- For a dilute canonical hard-sphere half-period, the chain, diameter,
modulus, center-distance and pair-clearance tests can all be imposed at
one center with arbitrarily small total failure probability. -/
theorem exists_uniform_canonicalVacancyPathDefects_small
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D ε : ℝ}
    (hD : 0 < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) (hε : 0 < ε) :
    ∃ (m : ℕ) (r gap : ℝ) (δ : ℝ → ℝ), 0 < r ∧ r ≤ a.val ∧ 0 < gap ∧ gap ≤ a.val ∧
      (∀ η > 0, 0 < δ η) ∧ ∀ (b : Box) (z : Torus b.side), 20 * a.val ≤ b.side.val →
        1 ≤ b.side.val → 2 * (6 * ((m + 12 : ℝ) * a.val)) ≤ b.side.val / 2 →
        (b.particles : ℝ) ≤ D * b.volume →
        (canonicalHalfPathMeasure b (.hardSphere a) T).real (⋃ i, vacancyPathDefects b z a.val r gap m δ i) < ε := by
  obtain ⟨C, hC, hFactor⟩ := exists_uniform_hardSphereHalfFactorialDomination a T hD hDilute
  let t := T.val⁻¹ / 2
  let e := ε / 5
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have he : 0 < e := div_pos hε (by norm_num)
  have he₁ : 0 < e / C := div_pos he hC
  have he₂ : 0 < e / C ^ 2 := div_pos he (pow_pos hC _)
  have hChain := eventually_uniform_hardSphereCloseChainDuring_small a T hD hDilute he
  have hDiam := eventually_uniform_freeSingletonPathLaw_localDiameter_small (d := a.val / 4)
    (D := 60 * a.val) ht (div_pos a.property (by norm_num)) (mul_nonneg (by norm_num) a.property.le) he₁
  obtain ⟨m, hmChain, hmDiam⟩ := (hChain.and hDiam).exists
  let R := (m + 12 : ℝ) * a.val
  have hR : 0 ≤ R := mul_nonneg (by positivity) a.property.le
  have hR₅ : 0 ≤ 5 * R := mul_nonneg (by norm_num) hR
  have hR₆ : 0 ≤ 6 * R := mul_nonneg (by norm_num) hR
  have hRad : 5 * R ≤ 60 * a.val * (m + 1 : ℝ) := by
    dsimp only [R]
    nlinarith [mul_nonneg (Nat.cast_nonneg m) a.property.le]
  have hDia : a.val / 4 * (m + 1 : ℝ) ≤ R / 4 := by dsimp only [R]; nlinarith [a.property]
  obtain ⟨δ, hδ, hMod⟩ := exists_singletonPathModulus_localEvent_small ht hR₅ he₁
  have hPoint := eventually_uniform_freeSingletonPathLaw_visitSmallBall ht he₁
  have hPointToZero : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa only [one_div_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  obtain ⟨n, hnPoint, hnRadius⟩ :=
    (hPoint.and ((tendsto_order.1 hPointToZero).2 a.val a.property)).exists
  let r := 1 / (n + 1 : ℝ) ^ 2
  have hr : 0 < r := by dsimp only [r]; positivity
  have hPair := eventually_uniform_freePathLaw_confinedPairSmallPositiveClearance t a.val (6 * R) hR₆
    (ENNReal.ofReal_pos.mpr he₂)
  obtain ⟨j, hjPair, hjGap⟩ :=
    (hPair.and ((tendsto_order.1 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).2 a.val a.property)).exists
  let gap := 1 / (j + 1 : ℝ)
  have hGap : 0 < gap := by dsimp only [gap]; positivity
  refine ⟨m, r, gap, δ, hr, hnRadius.le, hGap, hjGap.le, hδ, ?_⟩
  intro b z hSide hL hChart hN
  let μ := canonicalHalfPathMeasure b (.hardSphere a) T
  let ν (k : ℕ) := freePathLaw k b.side t
  let V := vacancyPathDefects b z a.val r gap m δ
  let _ : IsFiniteMeasure (ν 2) := by unfold ν freePathLaw; infer_instance
  have hZ : 0 < interactionPartitionFunction b (.hardSphere a) T :=
    hardSpherePartitionFunction_pos_of_dilute_density b a T hDilute hSide hN
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalHalfPathMeasure b (.hardSphere a) T hZ
  have hTest (k : ℕ) {S : Set (ConfigurationPath k b.side)} (hS : MeasurableSet S)
      (h : (ν k).real S < e / C ^ k) :
      μ.real (canonicalOrderedPathEvent b k S) < e := by
    have hBound := measureReal_canonicalOrderedPathEvent_le b (.hardSphere a) T k hS hC.le
      (hFactor b hSide hL hN k)
    exact hBound.trans_lt ((mul_lt_mul_of_pos_left h (pow_pos hC k)).trans_eq (mul_div_cancel₀ _ (pow_ne_zero _ hC.ne')))
  have hV₀ : μ.real (V 0) < e := hmChain b z hSide hL hN
  have hV₁ : μ.real (V 1) < e := by
    have hS : MeasurableSet ({ω | pathVisitsBall b.side (5 * R) z (0 : Fin 1) ω} ∩
        {ω | R / 4 < intervalDiameter 0 1 ω}) :=
      (pathVisitsBall_isClosed b.side (5 * R) z (0 : Fin 1)).measurableSet.inter
      (measurableSet_lt measurable_const (intervalDiameter_continuous b.side 0 1).measurable)
    exact hTest 1 hS (by simpa only [pow_one] using hmDiam b.side z hR₅ hRad hDia)
  have hV₂ : μ.real (V 2) < e := by
    have hS := (pathVisitsBall_isClosed b.side (5 * R) z (0 : Fin 1)).measurableSet.inter
      (isClosed_singletonPathModulus b.side δ).measurableSet.compl
    exact hTest 1 hS (by simpa only [pow_one] using hMod b.side z)
  have hV₃ : μ.real (V 3) < e :=
    hTest 1 (pathVisitsBall_isClosed b.side r z (0 : Fin 1)).measurableSet
      (by simpa only [pow_one] using hnPoint b.side z)
  have hV₄ : μ.real (V 4) < e := by
    let S := confinedPairSmallPositiveClearance b.side z a.val (6 * R) gap
    have hS : MeasurableSet S := measurableSet_confinedPairSmallPositiveClearance b.side z a.val (6 * R) gap
    have h : (ν 2) S < ENNReal.ofReal (e / C ^ 2) := hjPair b.side z hChart
    have hReal := (ENNReal.toReal_lt_toReal (measure_ne_top (ν 2) S) ENNReal.ofReal_ne_top).2 h
    rw [ENNReal.toReal_ofReal he₂.le] at hReal
    exact hTest 2 hS hReal
  have hV (i : Fin 5) : μ.real (V i) < e := by
    fin_cases i
    · exact hV₀
    · exact hV₁
    · exact hV₂
    · exact hV₃
    · exact hV₄
  calc
    _ ≤ ∑ i, μ.real (V i) := measureReal_iUnion_fintype_le V
    _ < ∑ _ : Fin 5, e := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ ↦ hV i)
    _ = ε := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [e]
      ring

end
end BoseEinstein
