import BoseEinstein.SingletonMeshOscillation
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Large diameters of local singleton paths have vanishing mass
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal Topology

noncomputable section

theorem singletonMeshOscillation_one (L : SideLength) (δ : ℝ) :
    singletonMeshOscillation L 1 δ = {ω | δ < intervalDiameter 0 1 ω} := by
  ext ω
  change (∃ j : Fin 1, δ < intervalDiameter 0 1 (meshSegment j ω)) ↔ δ < intervalDiameter 0 1 ω
  constructor
  · rintro ⟨j, hj⟩
    have h : j = 0 := Subsingleton.elim _ _
    rwa [h, meshSegment_one] at hj
  · intro h
    exact ⟨0, by simpa only [meshSegment_one] using h⟩

set_option maxHeartbeats 1150000 in
/-- If the diameter cutoff grows linearly with the visiting radius,
the mass of local paths exceeding the cutoff tends to zero uniformly. -/
theorem eventually_uniform_freeSingletonPathLaw_localDiameter_small {t d D ε : ℝ}
    (ht : 0 < t) (hd : 0 < d) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (L : SideLength) (z : Torus L) {R δ : ℝ}, 0 ≤ R →
      R ≤ D * (n + 1 : ℝ) → d * (n + 1 : ℝ) ≤ δ →
      (freePathLaw 1 L t).real ({ω | pathVisitsBall L R z 0 ω} ∩ {ω | δ < intervalDiameter 0 1 ω}) < ε := by
  obtain ⟨C, M, c, hC, hM, hc, hLocal⟩ := exists_freeSingletonPathLaw_localMeshOscillation_le ht
  let κ := c * d ^ 2 / (36 ^ 2 * t)
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  let q := Real.exp (-κ / 2)
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hκ) (by norm_num))
  let K := C.toReal * (1 + D) ^ 3 * (3 * M.toReal) ^ (1 / 2 : ℝ)
  have hDecay : Tendsto (fun n : ℕ ↦ K * (((n + 1 : ℕ) : ℝ) ^ 3 * q ^ (n + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (((tendsto_pow_const_mul_const_pow_of_lt_one 3 hq.le hq₁).comp (tendsto_add_atTop_nat 1)).const_mul K)
  filter_upwards [(tendsto_order.1 hDecay).2 ε hε] with n hn
  intro L z R δ hR hRN hδ
  let N := (n + 1 : ℝ)
  have hN : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  let r := Real.sqrt t
  have hr : 0 < r := Real.sqrt_pos.2 ht
  have hr₂ : r ^ 2 = t := Real.sq_sqrt ht.le
  have htr : t / (1 : ℕ) ≤ r ^ 2 := by simp only [Nat.cast_one, div_one, hr₂, le_refl]
  have hδ₀ : 0 ≤ δ := (mul_nonneg hd.le hN₀.le).trans hδ
  let G := Real.exp (-c * ((δ / r) / 36) ^ 2)
  have hG₀ : 0 ≤ G := (Real.exp_pos _).le
  let W := 3 * M * ENNReal.ofReal G
  have hW : W ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hM) ENNReal.ofReal_ne_top
  have hFin : C * ENNReal.ofReal ((1 + R) ^ 3) * W ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hW)
  have hUpper := hLocal L z hR hδ₀ hr 1 Nat.one_pos htr
  rw [singletonMeshOscillation_one] at hUpper
  simp only [Nat.cast_one, one_mul] at hUpper
  have hReal : (freePathLaw 1 L t).real
       ({ω | pathVisitsBall L R z 0 ω} ∩ {ω | δ < intervalDiameter 0 1 ω}) ≤
      C.toReal * (1 + R) ^ 3 * (3 * M.toReal * G) ^ (1 / 2 : ℝ) := by
    simpa only [Measure.real_def, W, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (show 0 ≤ (1 + R) ^ 3 by positivity),
      ENNReal.toReal_ofReal hG₀] using ENNReal.toReal_mono hFin hUpper
  have hExp : -c * ((δ / r) / 36) ^ 2 ≤ -κ * N := by
    have hs : (((d * N) / r) / 36) ^ 2 ≤ ((δ / r) / 36) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hδ hr.le) (by norm_num)) 2
    calc
      _ ≤ -c * (((d * N) / r) / 36) ^ 2 := mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr hc.le)
      _ = -κ * N ^ 2 := by rw [div_pow, div_pow, hr₂]; dsimp only [κ]; ring
      _ ≤ _ := mul_le_mul_of_nonpos_left (by rw [pow_two]; exact le_mul_of_one_le_right hN₀.le hN)
        (neg_nonpos.mpr hκ.le)
  have hGpow : G ^ (1 / 2 : ℝ) ≤ q ^ (n + 1) := by
    refine (Real.rpow_le_rpow hG₀ (Real.exp_le_exp.mpr hExp) (by norm_num)).trans_eq ?_
    rw [← Real.exp_mul, ← Real.rpow_natCast q, show ((n + 1 : ℕ) : ℝ) = N by
      simp only [N, Nat.cast_add, Nat.cast_one]]
    change Real.exp ((-κ * N) * (1 / 2)) = (Real.exp (-κ / 2)) ^ N
    rw [← Real.exp_mul]
    congr 1
    ring
  have hRadius : (1 + R) ^ 3 ≤ (1 + D) ^ 3 * N ^ 3 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [hRN]
  have hPoly : C.toReal * (1 + R) ^ 3 * (3 * M.toReal * G) ^ (1 / 2 : ℝ) ≤
      K * (N ^ 3 * q ^ (n + 1)) := by
    rw [Real.mul_rpow (by positivity) hG₀]
    calc
      _ ≤ C.toReal * ((1 + D) ^ 3 * N ^ 3) * ((3 * M.toReal) ^ (1 / 2 : ℝ) * q ^ (n + 1)) := by
        gcongr
      _ = _ := by dsimp only [K]; ring
  exact (hReal.trans hPoly).trans_lt (by simpa only [N, Nat.cast_add, Nat.cast_one] using hn)

end
end BoseEinstein
