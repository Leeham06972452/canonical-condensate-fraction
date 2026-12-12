import BoseEinstein.PinnedBridgeMesh

/-! # High-moment probability bounds for retained arm meshes -/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere.Bridge OAI.HardSphere.PathCutoff OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The constant in the physical bridge fluctuation bound at moment order p. -/
def deletionArmBinMomentConstant (p : ℕ) : ℝ :=
  (3 ^ p * 3 * 2 ^ (p + 1)) * normPowerMean p

/-- The order-p moment of the centered fluctuation in one normalized time
bin is bounded by the square root of the bin's physical duration to power p. -/
theorem integral_deletionArmBinFluctuation_pow_le {n p : ℕ} (hp : p ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) (i : Fin n) :
    (∫ β, pinnedBridgeBinFluctuation t i β ^ p ∂OAI.HardSphere.Bridge.law) ≤
      deletionArmBinMomentConstant p * (Real.sqrt (2 * t / n)) ^ p := by
  have h := incrementSize_power_mean (meshTime i 0) (meshRemainder i) p hp
  rw [mesh_remaining] at h
  simp only [pinnedBridgeBinFluctuation, mul_pow, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg (Real.sqrt_nonneg _) _)).trans_eq ?_
  unfold deletionArmBinMomentConstant
  rw [show Real.sqrt (2 * t / n) ^ p =
      (Real.sqrt (2 * t)) ^ p * (Real.sqrt (1 / (n : ℝ))) ^ p by
    rw [div_eq_mul_one_div, Real.sqrt_mul (by positivity : 0 ≤ 2 * t), mul_pow]]
  ring

/-- The fluctuation bound at an arbitrary moment order makes both the
coarse buffer modulus and the finer contact-mesh modulus available. -/
theorem measure_deletionArmBinFluctuation_ge {n p : ℕ} (hp : p ≠ 0) {t δ : ℝ}
    (ht : 0 ≤ t) (hδ : 0 < δ) (i : Fin n) :
    OAI.HardSphere.Bridge.law {β | δ ≤ pinnedBridgeBinFluctuation t i β} ≤
      ENNReal.ofReal (deletionArmBinMomentConstant p * (Real.sqrt (2 * t / n) / δ) ^ p) := by
  let f β := ENNReal.ofReal (pinnedBridgeBinFluctuation t i β ^ p)
  have hF : Measurable f := (((incrementSize_continuous (meshTime i 0) (meshRemainder i)).const_mul
    (Real.sqrt (2 * t))).pow p).measurable.ennreal_ofReal
  have hMap : {β | δ ≤ pinnedBridgeBinFluctuation t i β} ⊆ {β | ENNReal.ofReal (δ ^ p) ≤ f β} :=
    fun β hβ ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hδ.le hβ _)
  have hI : Integrable (fun β ↦ pinnedBridgeBinFluctuation t i β ^ p) OAI.HardSphere.Bridge.law := by
    have h := (incrementSize_memLp_power (meshTime i 0) (meshRemainder i) p).integrable_norm_pow hp
    have h' : Integrable (fun β ↦ incrementSize (meshTime i 0) (meshRemainder i) β ^ p)
        OAI.HardSphere.Bridge.law := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (incrementSize_nonneg _ _ _)] using h
    simpa only [pinnedBridgeBinFluctuation, mul_pow] using h'.const_mul ((Real.sqrt (2 * t)) ^ p)
  have hInt : (∫⁻ β, f β ∂OAI.HardSphere.Bridge.law) ≤
      ENNReal.ofReal (deletionArmBinMomentConstant p * (Real.sqrt (2 * t / n)) ^ p) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (Eventually.of_forall fun β ↦ pow_nonneg (pinnedBridgeBinFluctuation_nonneg t i β) _)]
    exact ENNReal.ofReal_le_ofReal (integral_deletionArmBinFluctuation_pow_le hp ht i)
  calc
    _ ≤ _ := measure_mono hMap
    _ ≤ (∫⁻ β, f β ∂OAI.HardSphere.Bridge.law) / ENNReal.ofReal (δ ^ p) :=
      meas_ge_le_lintegral_div hF.aemeasurable (ENNReal.ofReal_pos.mpr (pow_pos hδ _)).ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (deletionArmBinMomentConstant p * (Real.sqrt (2 * t / n)) ^ p) /
        ENNReal.ofReal (δ ^ p) := by
      simpa only [div_eq_mul_inv] using mul_le_mul' hInt le_rfl
    _ = _ := by rw [← ENNReal.ofReal_div_of_pos (pow_pos hδ _), div_pow, mul_div_assoc]

/-- Failure of the centered modulus test on at least one mesh bin. -/
def deletionArmBadMesh (t : ℝ) (n : ℕ) (δ : ℝ) : Set OAI.HardSphere.Bridge.Noise :=
  ⋃ i : Fin n, {β | δ ≤ pinnedBridgeBinFluctuation t i β}

theorem measurableSet_deletionArmBadMesh (t : ℝ) (n : ℕ) (δ : ℝ) :
    MeasurableSet (deletionArmBadMesh t n δ) := by
  unfold deletionArmBadMesh
  exact MeasurableSet.iUnion fun i ↦ measurableSet_le measurable_const
    (((incrementSize_continuous (meshTime i 0) (meshRemainder i)).const_mul
      (Real.sqrt (2 * t))).measurable)

theorem measure_deletionArmBadMesh_le {n p : ℕ} (hp : p ≠ 0) {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) :
    OAI.HardSphere.Bridge.law (deletionArmBadMesh t n δ) ≤ (n : ℝ≥0∞) *
      ENNReal.ofReal (deletionArmBinMomentConstant p * (Real.sqrt (2 * t / n) / δ) ^ p) := by
  unfold deletionArmBadMesh
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, ENNReal.ofReal
        (deletionArmBinMomentConstant p * (Real.sqrt (2 * t / n) / δ) ^ p) :=
      Finset.sum_le_sum fun i _ ↦ measure_deletionArmBinFluctuation_ge hp ht hδ i
    _ = _ := by simp [nsmul_eq_mul]

/-- Rounding up chooses bins of physical duration at most (u^a). -/
def deletionArmBinCount (t u a : ℝ) : ℕ :=
  ⌈t / u ^ a⌉₊

/-- The two useful powers in the mesh union bound are the number of bins
and the ratio of their fluctuation scale to the prescribed cutoff. -/
theorem measure_deletionArmBadMesh_scaled_le {p : ℕ} (hp : p ≠ 0)
    {t T u a b c : ℝ} (ht : 0 < t) (hT : t ≤ T) (hu : 0 < u)
    (hu₁ : u ≤ 1) (ha : 0 ≤ a) (hc : 0 < c) :
    OAI.HardSphere.Bridge.law (deletionArmBadMesh t (deletionArmBinCount t u a) (c * u ^ b)) ≤
      ENNReal.ofReal ((T + 1) * deletionArmBinMomentConstant p *
        (Real.sqrt 2 / c) ^ p * u ^ (((a / 2 - b) * (p : ℝ)) - a)) := by
  let n := deletionArmBinCount t u a
  have hua : 0 < u ^ a := Real.rpow_pos_of_pos hu a
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (div_pos ht hua))
  have hn₀ : t / u ^ a ≤ n := Nat.le_ceil _
  have hn₁ : (n : ℝ) ≤ (T + 1) / u ^ a := by
    have h := (Nat.ceil_lt_add_one (div_nonneg ht.le hua.le) :
      (n : ℝ) < t / u ^ a + 1).le
    apply (le_div_iff₀ hua).mpr
    have hSmall : u ^ a ≤ 1 := Real.rpow_le_one hu.le hu₁ ha
    have hprod := mul_le_mul_of_nonneg_right h hua.le
    rw [add_mul, div_mul_cancel₀ _ hua.ne', one_mul] at hprod
    change (n : ℝ) * u ^ a ≤ t + u ^ a at hprod
    linarith only [hprod, hSmall, hT]
  have hTime : 2 * t / (n : ℝ) ≤ 2 * u ^ a := by
    apply (div_le_iff₀ hn).mpr
    have hh := (div_le_iff₀ hua).mp hn₀
    linarith only [hh]
  have hδ : 0 < c * u ^ b := mul_pos hc (Real.rpow_pos_of_pos hu _)
  have hRatio : Real.sqrt (2 * t / n) / (c * u ^ b) ≤
      Real.sqrt 2 / c * u ^ (a / 2 - b) := by
    calc
      _ ≤ Real.sqrt (2 * u ^ a) / (c * u ^ b) :=
        div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hTime) hδ.le
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow (u ^ a),
          ← Real.rpow_mul hu.le, Real.rpow_sub hu]
        ring_nf
  have hK : 0 ≤ deletionArmBinMomentConstant p := by
    unfold deletionArmBinMomentConstant
    exact mul_nonneg (by positivity) (normPowerMean_nonneg _)
  have hNumerator : 0 ≤ T + 1 := by linarith only [hT, ht]
  refine (measure_deletionArmBadMesh_le hp ht.le hδ).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((T + 1) / u ^ a) *
        (deletionArmBinMomentConstant p * (Real.sqrt 2 / c * u ^ (a / 2 - b)) ^ p) :=
      mul_le_mul hn₁ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRatio _) hK)
        (by positivity) (div_nonneg hNumerator hua.le)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hu.le, Real.rpow_sub hu ((a / 2 - b) * (p : ℝ)) a]
      ring_nf

/-- The buffer mesh regularity loss vanishes with a positive power of
the dilute parameter. -/
theorem measure_deletionArmBadMesh_coarse_le {t T u : ℝ} (ht : 0 < t) (hT : t ≤ T)
    (hu : 0 < u) (hu₁ : u ≤ 1) :
    OAI.HardSphere.Bridge.law
      (deletionArmBadMesh t (deletionArmBinCount t u (1 / 4)) ((1 / 160 : ℝ) * u ^ (1 / 16 : ℝ))) ≤
      ENNReal.ofReal ((T + 1) * deletionArmBinMomentConstant 8 *
        (Real.sqrt 2 / (1 / 160)) ^ 8 * u ^ (1 / 4 : ℝ)) := by
  have h := measure_deletionArmBadMesh_scaled_le (p := 8) (by decide) ht hT hu hu₁
    (show 0 ≤ (1 / 4 : ℝ) by norm_num) (b := 1 / 16) (show 0 < (1 / 160 : ℝ) by norm_num)
  norm_num only [Nat.cast_ofNat] at h
  convert h using 1

/-- The finer contact mesh uses the thirty-second moment to compensate
for its larger number of bins. -/
theorem measure_deletionArmBadMesh_fine_le {t T u : ℝ} (ht : 0 < t) (hT : t ≤ T)
    (hu : 0 < u) (hu₁ : u ≤ 1) :
    OAI.HardSphere.Bridge.law
      (deletionArmBadMesh t (deletionArmBinCount t u (7 / 4)) ((1 / 16 : ℝ) * u ^ (4 / 5 : ℝ))) ≤
      ENNReal.ofReal ((T + 1) * deletionArmBinMomentConstant 32 *
        (Real.sqrt 2 / (1 / 16)) ^ 32 * u ^ (13 / 20 : ℝ)) := by
  have h := measure_deletionArmBadMesh_scaled_le (p := 32) (by decide) ht hT hu hu₁
    (show 0 ≤ (7 / 4 : ℝ) by norm_num) (b := 4 / 5) (show 0 < (1 / 16 : ℝ) by norm_num)
  norm_num only [Nat.cast_ofNat] at h
  convert h using 1

end
end BoseEinstein
