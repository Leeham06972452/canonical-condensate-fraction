import BoseEinstein.SparseProbeWarmBathEvenMesh

/-! # Ordered prefix and bulk tolerances for the cold quarter contact bound -/

namespace BoseEinstein

open Filter Set OAI.HardSphere.Wiener
open scoped ENNReal Topology

/-- The prefix constants are fixed before choosing its positive physical duration.
The bulk constant can depend on that choice. A small enough microscopic scale
then gives an exact covering cutoff and the prescribed contact error. -/
theorem exists_coldQuarterContactScales {C A rStay rClear η : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hStay : 0 < rStay) (hClear : 0 < rClear) (hη : 0 < η)
    {K₀ : ℝ≥0∞} (hK₀ : K₀ ≠ ∞) :
    ∃ duration ∈ Ioc (0 : ℝ) (1 / 4), ∀ {K₁ : ℝ≥0∞}, K₁ ≠ ∞ →
      ∃ arm > (0 : ℝ), ∀ {u t : ℝ}, 0 < u → u ^ 2 ≤ duration / 2 → duration ≤ t →
        8 * u ^ 2 ≤ t → u * t ≤ arm →
        ∃ cutoff : Time, 0 < (cutoff : ℝ) ∧ t * (cutoff : ℝ) = duration ∧
          duration / 2 + t / (sparseProbeWarmBathEvenMesh u t : ℝ) ≤ t * (cutoff : ℝ) ∧
          ENNReal.ofReal (C * (Real.sqrt (2 * t * (cutoff : ℝ)) / rStay) ^ 3) +
            (ENNReal.ofReal (1 + 2 * A) * ENNReal.ofReal (4 * Real.pi * 3 ^ 3)) *
              (ENNReal.ofReal (Real.sqrt (t * (cutoff : ℝ)) / (rClear / 2)) * K₀) +
            ENNReal.ofReal (2 * u * t) * (ENNReal.ofReal (1 + 2 * A) * K₁) ≤ ENNReal.ofReal η := by
  let E (d : ℝ) := C * (Real.sqrt (2 * d) / rStay) ^ 3 +
    ((1 + 2 * A) * (4 * Real.pi * 3 ^ 3)) * ((Real.sqrt d / (rClear / 2)) * K₀.toReal)
  have hE : Continuous E := by unfold E; fun_prop
  have hE₀ : E 0 = 0 := by simp [E]
  have hLimit : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto E (𝓝[>] 0) (𝓝 (E 0)) :=
      hE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hE₀] at h
  have hSmall : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 / 4 :=
    (tendsto_order.1 (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds)).2
      (1 / 4) (by norm_num)
  obtain ⟨duration, hPrefix₀, hPrefix₁, hEarly⟩ :=
    (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < 1 / 4 ∧ E d < η / 2 from by
      filter_upwards [self_mem_nhdsWithin, hSmall, hLimit.eventually_lt_const (half_pos hη)] with d hd hd₁ hEd
      exact ⟨hd, hd₁, hEd⟩).exists
  refine ⟨duration, ⟨hPrefix₀, hPrefix₁.le⟩, ?_⟩
  intro K₁ hK₁
  let D := (1 + 2 * A) * K₁.toReal
  let arm := η / (4 * (D + 1))
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hArm : 0 < arm := by dsimp only [arm]; positivity
  refine ⟨arm, hArm, ?_⟩
  intro u t hu huPrefix hd htMesh hArmUse
  have ht : 0 < t := hPrefix₀.trans_le hd
  let cutoff : Time := ⟨duration / t, (div_pos hPrefix₀ ht).le, (div_le_one ht).mpr hd⟩
  have hCutoff : 0 < (cutoff : ℝ) := div_pos hPrefix₀ ht
  have hTime : t * (cutoff : ℝ) = duration := by
    change t * (duration / t) = duration
    field_simp
  have hMesh := sparseProbeWarmBathEvenMesh_bounds hu (show 4 * u ^ 2 ≤ t by nlinarith only [htMesh, sq_nonneg u])
  have hMesh₀ : 0 < sparseProbeWarmBathEvenMesh u t := (by decide : 0 < 4).trans_le hMesh.1
  have hWidth : t / (sparseProbeWarmBathEvenMesh u t : ℝ) ≤ u ^ 2 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hMesh₀)).mpr
    exact ((div_le_iff₀ (sq_pos_of_pos hu)).mp hMesh.2.1).trans_eq (mul_comm _ _)
  have hCover : duration / 2 + t / (sparseProbeWarmBathEvenMesh u t : ℝ) ≤ t * (cutoff : ℝ) := by
    rw [hTime]
    linarith only [hWidth, huPrefix]
  refine ⟨cutoff, hCutoff, hTime, hCover, ?_⟩
  have hLate : (2 * u * t) * D ≤ η / 2 := by
    calc
      _ ≤ 2 * arm * (D + 1) := by
        exact mul_le_mul (by nlinarith only [hArmUse]) (by linarith only) hD (by positivity)
      _ = η / 2 := by dsimp only [arm]; field_simp; ring
  have hTwice : 2 * t * (cutoff : ℝ) = 2 * duration := by rw [mul_assoc, hTime]
  have hA₀ : 0 ≤ 1 + 2 * A := by positivity
  have hPi : 0 ≤ 4 * Real.pi * 3 ^ 3 := by positivity
  have hMove : 0 ≤ Real.sqrt duration / (rClear / 2) := by positivity
  have hEscape : 0 ≤ C * (Real.sqrt (2 * duration) / rStay) ^ 3 := by positivity
  have hBulk : 0 ≤ 2 * u * t := by positivity
  have hEarly : E duration ≤ η / 2 := hEarly.le
  rw [hTwice, hTime, ← ENNReal.ofReal_toReal hK₀, ← ENNReal.ofReal_toReal hK₁,
    ← ENNReal.ofReal_mul hA₀, ← ENNReal.ofReal_mul hMove, ← ENNReal.ofReal_mul (mul_nonneg hA₀ hPi),
    ← ENNReal.ofReal_add hEscape (by positivity), ← ENNReal.ofReal_mul hA₀,
    ← ENNReal.ofReal_mul hBulk, ← ENNReal.ofReal_add (by positivity) (mul_nonneg hBulk hD)]
  exact ENNReal.ofReal_le_ofReal (by change E duration + _ ≤ η; linarith only [hEarly, hLate])

end BoseEinstein
