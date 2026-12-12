import BoseEinstein.SingletonMeshOscillation
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Uniform smallness of local oscillations along the refinement mesh
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology

noncomputable section

private theorem meshGaussian_exponent_le {c d t N δ : ℝ}
    (hc : 0 < c) (hd : 0 < d) (ht : 0 < t) (hN : 1 ≤ N)
    (hδ : d / N ^ 2 ≤ δ) :
    -c * ((δ / Real.sqrt (t / N ^ 5)) / 36) ^ 2 ≤ -(c * d ^ 2 / (36 ^ 2 * t)) * N := by
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have htN : 0 < t / N ^ 5 := div_pos ht (pow_pos hN₀ _)
  let r := Real.sqrt (t / N ^ 5)
  have hr : 0 < r := Real.sqrt_pos.2 htN
  have hsq : (((d / N ^ 2) / r) / 36) ^ 2 ≤ ((δ / r) / 36) ^ 2 :=
    pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hδ hr.le) (by norm_num)) _
  have hEq : (((d / N ^ 2) / r) / 36) ^ 2 = d ^ 2 * N / (36 ^ 2 * t) := by
    have hr₂ : r ^ 2 = t / N ^ 5 := Real.sq_sqrt htN.le
    rw [div_pow, div_pow, div_pow, hr₂, ← pow_mul]
    field_simp [hN₀.ne', ht.ne']
  have h := mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr hc.le)
  rw [hEq] at h
  exact h.trans_eq (by ring)

set_option maxHeartbeats 1200000 in
/-- If the visiting radius grows at most linearly and the increment
threshold decreases at most quadratically, the five-power time mesh
makes the local oscillation mass tend to zero uniformly in the box. -/
theorem eventually_uniform_freeSingletonPathLaw_localMeshOscillation_small {t d D ε : ℝ}
    (ht : 0 < t) (hd : 0 < d) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (L : SideLength) (z : Torus L) {R δ : ℝ}, 0 ≤ R →
      R ≤ D * (n + 1 : ℝ) → d / (n + 1 : ℝ) ^ 2 ≤ δ →
      (freePathLaw 1 L t).real ({ω | pathVisitsBall L R z 0 ω} ∩ singletonMeshOscillation L ((n + 1) ^ 5) δ) < ε := by
  obtain ⟨C, M, c, hC, hM, hc, hLocal⟩ := exists_freeSingletonPathLaw_localMeshOscillation_le ht
  let κ := c * d ^ 2 / (36 ^ 2 * t)
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  let q := Real.exp (-κ / 2)
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hκ) (by norm_num))
  let K := C.toReal * (1 + D) ^ 3 * (3 * M.toReal) ^ (1 / 2 : ℝ)
  have hDecay : Tendsto (fun n : ℕ ↦ K * (((n + 1 : ℕ) : ℝ) ^ 6 * q ^ (n + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (((tendsto_pow_const_mul_const_pow_of_lt_one 6 hq.le hq₁).comp (tendsto_add_atTop_nat 1)).const_mul K)
  filter_upwards [(tendsto_order.1 hDecay).2 ε hε] with n hn
  intro L z R δ hR hRN hδ
  let N := (n + 1 : ℝ)
  let m := (n + 1) ^ 5
  have hN : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hm : 0 < m := pow_pos (Nat.succ_pos n) _
  have hmN : (m : ℝ) = N ^ 5 := by simp only [m, N, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  let r := Real.sqrt (t / N ^ 5)
  have htN : 0 < t / N ^ 5 := div_pos ht (pow_pos hN₀ _)
  have hr : 0 < r := Real.sqrt_pos.2 htN
  have htr : t / (m : ℝ) ≤ r ^ 2 := by rw [hmN, Real.sq_sqrt htN.le]
  have hδ₀ := (div_nonneg hd.le (sq_nonneg N)).trans hδ
  let G := Real.exp (-c * ((δ / r) / 36) ^ 2)
  let W := (m : ℝ≥0∞) * (3 * M * ENNReal.ofReal G)
  have hW : W ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top m)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hM) ENNReal.ofReal_ne_top)
  have hFin : C * ENNReal.ofReal ((1 + R) ^ 3) * W ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hW)
  have hReal : (freePathLaw 1 L t).real
       ({ω | pathVisitsBall L R z 0 ω} ∩ singletonMeshOscillation L m δ) ≤
      C.toReal * (1 + R) ^ 3 * ((m : ℝ) * (3 * M.toReal * G)) ^ (1 / 2 : ℝ) := by
    have h := ENNReal.toReal_mono hFin (hLocal L z hR hδ₀ hr m hm htr)
    have hG₀ : 0 ≤ G := (Real.exp_pos _).le
    simpa only [Measure.real_def, W, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal (show 0 ≤ (1 + R) ^ 3 by positivity),
      ENNReal.toReal_ofReal hG₀] using h
  have hG : G ≤ Real.exp (-κ * N) :=
    Real.exp_le_exp.mpr (meshGaussian_exponent_le hc hd ht hN hδ)
  have hGpow : G ^ (1 / 2 : ℝ) ≤ q ^ (n + 1) := by
    refine (Real.rpow_le_rpow (Real.exp_pos _).le hG (by norm_num)).trans_eq ?_
    rw [← Real.exp_mul, ← Real.rpow_natCast q, show (((n + 1 : ℕ) : ℝ)) = N by
      simp only [N, Nat.cast_add, Nat.cast_one]]
    change Real.exp ((-κ * N) * (1 / 2)) = (Real.exp (-κ / 2)) ^ N
    rw [← Real.exp_mul]
    congr 1
    ring
  have hMpow : (m : ℝ) ^ (1 / 2 : ℝ) ≤ N ^ 3 := by
    rw [hmN]
    have hP : N ^ 5 ≤ N ^ 6 := by
      rw [pow_succ N 5]
      exact le_mul_of_one_le_right (pow_nonneg hN₀.le _) hN
    refine (Real.rpow_le_rpow (pow_nonneg hN₀.le _) hP (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast N 6, ← Real.rpow_mul hN₀.le]
    norm_num [Real.rpow_natCast]
  have hRadius : (1 + R) ^ 3 ≤ (1 + D) ^ 3 * N ^ 3 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [hRN]
  have hPoly : C.toReal * (1 + R) ^ 3 * ((m : ℝ) * (3 * M.toReal * G)) ^ (1 / 2 : ℝ) ≤
      K * (N ^ 6 * q ^ (n + 1)) := by
    rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity), Real.mul_rpow (by positivity) (Real.exp_pos _).le]
    calc
      _ ≤ C.toReal * ((1 + D) ^ 3 * N ^ 3) *
          (N ^ 3 * ((3 * M.toReal) ^ (1 / 2 : ℝ) * q ^ (n + 1))) := by
        gcongr
      _ = _ := by dsimp only [K]; ring
  exact (hReal.trans hPoly).trans_lt (by simpa only [N, Nat.cast_add, Nat.cast_one] using hn)

end
end BoseEinstein
