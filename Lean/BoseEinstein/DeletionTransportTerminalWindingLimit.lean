import BoseEinstein.DeletionTransportTerminalWinding

/-! # Vanishing terminal winding correction at fixed time -/

namespace BoseEinstein

open Filter
open scoped Topology

/-- At fixed positive heat time, the relative winding remainder tends to zero
as the torus side length tends to infinity. -/
theorem tendsto_deletionTerminalWindingRemainder {ι : Type*} {F : Filter ι}
    (L : ι → SideLength) (hL : Tendsto (fun i ↦ (L i).val) F atTop) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i ↦ deletionTerminalWindingRemainder (L i) t) F (𝓝 0) := by
  let q (i : ι) := Real.exp (-((L i).val ^ 2 / (8 * t)))
  have hSquare : Tendsto (fun i ↦ (L i).val ^ 2) F atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hL
  have hExponent : Tendsto (fun i ↦ -((L i).val ^ 2 / (8 * t))) F atBot :=
    tendsto_neg_atTop_atBot.comp (hSquare.atTop_div_const (by positivity : 0 < 8 * t))
  have hq : Tendsto q F (𝓝 0) := Real.tendsto_exp_atBot.comp hExponent
  have hDenom := (tendsto_const_nhds (x := (1 : ℝ)) (f := F)).sub hq
  have hRatio := (hq.const_mul 2).div hDenom (by norm_num : (1 : ℝ) - 0 ≠ 0)
  change Tendsto (fun i ↦ 2 * q i / (1 - q i)) F _ at hRatio
  change Tendsto (fun i ↦ 2 * q i / (1 - q i)) F (𝓝 0)
  simpa only [mul_zero, zero_div] using hRatio

/-- The relative upper bound for the three-dimensional kernel tends to one,
independently of the lifts satisfying the quarter-box bound. -/
theorem tendsto_deletionTerminalWindingFactor {ι : Type*} {F : Filter ι}
    (L : ι → SideLength) (hL : Tendsto (fun i ↦ (L i).val) F atTop) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i ↦ (1 + deletionTerminalWindingRemainder (L i) t) ^ 3) F (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := F)).add
    (tendsto_deletionTerminalWindingRemainder L hL ht)
  simpa using h.pow 3

end BoseEinstein
