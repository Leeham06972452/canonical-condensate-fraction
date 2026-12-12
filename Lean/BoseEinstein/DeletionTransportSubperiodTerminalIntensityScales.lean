import BoseEinstein.CanonicalSubperiodTerminalIntensityBounds

/-! # Smallness of the physical terminal intensity costs -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Topology Classical

noncomputable section

set_option maxHeartbeats 900000 in
/-- With fixed cap and terminal cube scale, the excluded-volume
replacement cost vanishes uniformly in the radius and box. -/
theorem eventually_canonicalSubperiodTerminalExclusionCost
    (cap : ℕ) (lower upper : ℝ) {t₀ densityCap ε : ℝ}
    (ht₀ : 0 < t₀) (hDensity : 0 ≤ densityCap) (hε : 0 < ε) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ R ≥ (1 : ℝ), ∀ anchorCap visitorCap : ℕ,
      anchorCap ≤ cap → visitorCap ≤ cap →
      let clearance := u ^ (1 / 16 : ℝ)
      let vBall := 4 * Real.pi * clearance ^ 3
      let M := max (deletionRetainedUnaryDensityConstant lower upper) 2 / R ^ 3
      let d := 1 - M * (((visitorCap + anchorCap : ℕ) : ℝ) * vBall)
      let loss := M / d * (((2 * anchorCap : ℕ) : ℝ) * vBall)
      1 / 2 ≤ d ∧ 0 ≤ loss ∧ loss < 1 ∧
        ∀ ρ V : ℝ, 0 ≤ ρ → ρ ≤ densityCap → (t₀ ^ 2 * R / 4) ^ 3 ≤ V →
          (loss / V) * (ρ * (4 * Real.pi * (6 * R + R) ^ 3)) ≤ ε := by
  let g := max (deletionRetainedUnaryDensityConstant lower upper) 2
  let γ := (t₀ ^ 2 / 4) ^ 3
  let C := densityCap * (4 * Real.pi * (7 : ℝ) ^ 3) / γ
  let v (u : ℝ) := 4 * Real.pi * (u ^ (1 / 16 : ℝ)) ^ 3
  let H (u : ℝ) := g * (2 * (cap : ℝ) + 1) * v u
  let small := min (1 / 8 : ℝ) (ε / (2 * (C + 1)))
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hg : 0 ≤ g := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_right _ _)
  have hSmallPos : 0 < small := lt_min (by norm_num) (by positivity)
  have hPow : Tendsto (fun u : ℝ ↦ u ^ (1 / 16 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := Real.continuousAt_rpow_const 0 (1 / 16) (Or.inr (by norm_num))
    rw [ContinuousAt, Real.zero_rpow (by norm_num : (1 / 16 : ℝ) ≠ 0)] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hV : Tendsto v (𝓝[>] 0) (𝓝 0) := by simpa [v] using (hPow.pow 3).const_mul (4 * Real.pi)
  have hH : Tendsto H (𝓝[>] 0) (𝓝 0) := by simpa [H] using hV.const_mul (g * (2 * (cap : ℝ) + 1))
  filter_upwards [self_mem_nhdsWithin, (tendsto_order.1 hH).2 _ hSmallPos] with u hu hNearly
  intro R hR anchorCap visitorCap hAnchor hVisitor clearance vBall M d loss
  have hu₀ : 0 < u := hu
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hM : 0 ≤ M := div_nonneg hg (pow_nonneg hR₀.le _)
  have hM' : M ≤ g := div_le_self hg (one_le_pow₀ hR)
  have hBall : 0 ≤ vBall := by dsimp only [vBall, clearance]; positivity
  have hCost (k : ℕ) (hk : k ≤ 2 * cap + 1) : M * ((k : ℝ) * vBall) ≤ H u := by
    have hk' : (k : ℝ) ≤ 2 * (cap : ℝ) + 1 := by exact_mod_cast hk
    refine (mul_le_mul hM' (mul_le_mul_of_nonneg_right hk' hBall) (by positivity) hg).trans_eq ?_
    change g * ((2 * (cap : ℝ) + 1) * v u) = H u
    exact (mul_assoc _ _ _).symm
  have hOuter := hCost (visitorCap + anchorCap) (by omega)
  have hInner := hCost (2 * anchorCap) (by omega)
  have hd : 1 / 2 ≤ d := by
    dsimp only [d]
    linarith only [hOuter, hNearly.trans_le (min_le_left _ _)]
  have hdPos : 0 < d := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hd
  have hLoss₀ : 0 ≤ loss := mul_nonneg (div_nonneg hM hdPos.le) (mul_nonneg (Nat.cast_nonneg _) hBall)
  have hLossBound : loss ≤ 2 * H u := by
    have hH₀ : 0 ≤ H u := (mul_nonneg hM (mul_nonneg (Nat.cast_nonneg _) hBall)).trans hInner
    change M / d * (((2 * anchorCap : ℕ) : ℝ) * vBall) ≤ _
    rw [← mul_div_right_comm, div_le_iff₀ hdPos]
    exact hInner.trans (calc
      H u = (2 * H u) * (1 / 2) := by ring
      _ ≤ (2 * H u) * d := mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num) hH₀))
  refine ⟨hd, hLoss₀, hLossBound.trans_lt (by linarith only [hNearly.trans_le (min_le_left _ _)]), ?_⟩
  intro ρ V hρ hρCap hVol
  have hVol' : γ * R ^ 3 ≤ V := by
    convert hVol using 1
    dsimp only [γ]
    ring
  have hVPos : 0 < V := (mul_pos hγ (pow_pos hR₀ _)).trans_le hVol'
  have hRatio : ρ * (4 * Real.pi * (6 * R + R) ^ 3) / V ≤ C := by
    apply (div_le_iff₀ hVPos).mpr
    calc
      _ ≤ densityCap * (4 * Real.pi * (6 * R + R) ^ 3) := mul_le_mul_of_nonneg_right hρCap (by positivity)
      _ = C * (γ * R ^ 3) := by
        have hCancel : C * γ = densityCap * (4 * Real.pi * (7 : ℝ) ^ 3) := div_mul_cancel₀ _ hγ.ne'
        rw [← mul_assoc C γ, hCancel]
        ring
      _ ≤ C * V := mul_le_mul_of_nonneg_left hVol' hC
  have hIntensityBound : loss * (C + 1) ≤ ε := by
    have hC₁ : 0 < C + 1 := by positivity
    apply (le_div_iff₀ hC₁).mp
    have h := hNearly.trans_le (min_le_right (1 / 8 : ℝ) (ε / (2 * (C + 1))))
    apply hLossBound.trans
    calc
      _ ≤ 2 * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left h.le (by norm_num)
      _ = _ := by rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  calc
    _ = loss * (ρ * (4 * Real.pi * (6 * R + R) ^ 3) / V) := by rw [div_mul_eq_mul_div, mul_div_assoc]
    _ ≤ loss * C := mul_le_mul_of_nonneg_left hRatio hLoss₀
    _ ≤ loss * (C + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hLoss₀
    _ ≤ ε := hIntensityBound

/-- A fixed recording parameter can satisfy all finite cap constraints
and any prescribed upper bound on the recording rate. -/
theorem exists_subperiodTerminalRecordingScale (cap : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ q edge : ℝ, 0 < q ∧ q ≤ 1 / 2 ∧ q ≤ η ∧ 0 < edge ∧
      ∀ anchorCap ≤ cap, edge ≤ q ^ (4 * (anchorCap + 1)) ∧
        2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3 := by
  let A : ℝ := 2 * 2 ^ (2 * cap)
  let q := min (1 / 2 : ℝ) (min η ((1 / 3) / A))
  have hA : 0 < A := by dsimp only [A]; positivity
  have hq : 0 < q := lt_min (by norm_num) (lt_min hη (div_pos (by norm_num) hA))
  have hHalf : q ≤ 1 / 2 := min_le_left _ _
  have hRight : q ≤ min η ((1 / 3) / A) := min_le_right _ _
  have hAq : A * q ≤ 1 / 3 := by
    rw [mul_comm A q]
    exact (le_div_iff₀ hA).mp (hRight.trans (min_le_right _ _))
  refine ⟨q, q ^ (4 * (cap + 1)), hq, hHalf, hRight.trans (min_le_left _ _), pow_pos hq _, ?_⟩
  intro anchorCap hCap
  refine ⟨pow_le_pow_of_le_one hq.le (hHalf.trans (by norm_num)) (by omega), ?_⟩
  apply LE.le.trans _ hAq
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.mul_le_mul_left 2 hCap)) (by norm_num)) hq.le

end
end BoseEinstein
