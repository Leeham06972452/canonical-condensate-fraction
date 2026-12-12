import BoseEinstein.CanonicalSubperiodTerminalNativeAcceptedRectangle

/-! # Uniform smallness of the actual native terminal route error -/
namespace BoseEinstein

open Filter Set
open scoped ENNReal Topology

noncomputable section

/-- For large nominal width and then small regularity, the inverse-width
atoms and the exclusions meet all finite route hypotheses with
arbitrarily small physical route error. The visitor and anchor caps
may grow with the nominal width. -/
theorem eventually_canonicalSubperiodNativeRouteError
    {base : ℕ} (hb : 0 < base)
    (cap : ℝ → ℕ) (lower upper : ℝ) {a δ ε : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ radius ≥ nominal,
      ∀ (anchorCap visitorCap : ℕ), anchorCap ≤ cap nominal → visitorCap ≤ cap nominal →
      let clearance := u ^ (1 / 16 : ℝ)
      let vBall := 4 * Real.pi * clearance ^ 3
      let G := deletionRetainedUnaryDensityConstant lower upper
      let M := max G 2 / radius ^ 3
      let ratio := max 1 (2 * G)
      let d := 1 - M * (((visitorCap + anchorCap : ℕ) : ℝ) * vBall)
      let q := max ((2 / a) / radius) ((2 * (max G 2 / d) / δ) / radius)
      let κ := 14 * (4 * M * vBall) + q * (ratio / d - 1)
      let bound := Real.sqrt (Real.exp
        ((54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1) *
          (κ * (379 * (base : ℝ) * 61 ^ 3))) - 1)
      1 ≤ radius ∧ 0 ≤ clearance ∧ clearance ≤ radius ∧
      ((visitorCap + anchorCap : ℕ) : ℝ) * vBall ≤ radius ^ 3 / 2 ∧
      M * (((visitorCap + anchorCap : ℕ) : ℝ) * vBall) ≤ 1 / 2 ∧
      M * (((2 * anchorCap : ℕ) : ℝ) * vBall) ≤ 1 / 4 ∧ M * vBall ≤ 1 / 8 ∧
      κ * (379 * (base : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (base : ℝ)))⁻¹ ∧
      bound + 6 * M * (anchorCap : ℝ) * vBall + bound < ε := by
  let G := deletionRetainedUnaryDensityConstant lower upper
  let g := max G 2
  let ratio := max 1 (2 * G)
  let A := max (2 / a) (4 * g / δ)
  let K := 379 * (base : ℝ) * 61 ^ 3
  let C := 54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1
  let φ (k : ℝ) := Real.sqrt (Real.exp (C * (k * K)) - 1)
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hφ₀ : φ 0 = 0 := by simp [φ]
  obtain ⟨κ₀, hκ₀, hNear⟩ := Metric.continuousAt_iff.mp (hφ.continuousAt (x := 0))
    (ε / 3) (by positivity)
  let κ₁ := min κ₀ ((319 * (10233 * (base : ℝ)))⁻¹ / K)
  have hbase : 0 < (base : ℝ) := Nat.cast_pos.mpr hb
  have hK : 0 < K := by dsimp only [K]; positivity
  have hκ₁ : 0 < κ₁ := lt_min hκ₀ (by positivity)
  have hg : 1 ≤ g := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right G 2)
  have hg₀ : 0 ≤ g := zero_le_one.trans hg
  have hA : 0 < A := (by positivity : 0 < 2 / a).trans_le (le_max_left ..)
  have hratio : 1 ≤ ratio := le_max_left _ _
  have hratio₀ : 0 ≤ ratio := zero_le_one.trans hratio
  let η := min (1 / 8 : ℝ) (min (ε / 18) (κ₁ / 112))
  have hη : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_gt_atTop ((2 * ratio * A) / (κ₁ / 2))]
    with nominal hNom hWide
  let v (u : ℝ) := 4 * Real.pi * (u ^ (1 / 16 : ℝ)) ^ 3
  let H (u : ℝ) := g * (2 * (cap nominal : ℝ) + 1) * v u
  have hPow : Tendsto (fun u : ℝ ↦ u ^ (1 / 16 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := Real.continuousAt_rpow_const 0 (1 / 16) (Or.inr (by norm_num))
    rw [ContinuousAt, Real.zero_rpow (by norm_num : (1 / 16 : ℝ) ≠ 0)] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hV : Tendsto v (𝓝[>] 0) (𝓝 0) := by simpa [v] using (hPow.pow 3).const_mul (4 * Real.pi)
  have hH : Tendsto H (𝓝[>] 0) (𝓝 0) := by simpa [H] using hV.const_mul (g * (2 * (cap nominal : ℝ) + 1))
  have hu_lt : ∀ᶠ u : ℝ in 𝓝[>] 0, u < 1 :=
    (((tendsto_order.1 (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) _)).2 (1 : ℝ)
      (by norm_num)).filter_mono nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, hu_lt, (tendsto_order.1 hH).2 _ hη] with u hu hu₁ hLoss
  intro radius hRadius anchorCap visitorCap hAnchor hVisitor clearance vBall G' M ratio' d q κ bound
  have hu₀ : 0 < u := hu
  have hr : 1 ≤ radius := hNom.le.trans hRadius
  have hr₀ : 0 < radius := zero_lt_one.trans_le hr
  have hRadiusCubed : 1 ≤ radius ^ 3 := by exact one_le_pow₀ hr
  have hv : 0 ≤ vBall := by dsimp only [vBall, clearance]; positivity
  have hM : 0 ≤ M := div_nonneg hg₀ (by positivity)
  have hMg : M ≤ g := div_le_self hg₀ hRadiusCubed
  have hCapCast (n : ℕ) (hn : n ≤ 2 * cap nominal + 1) : (n : ℝ) ≤ 2 * (cap nominal : ℝ) + 1 := by
    exact_mod_cast hn
  have hSize (m : ℝ) (hm : m ≤ g) (n : ℕ) (hn : n ≤ 2 * cap nominal + 1) :
      m * ((n : ℝ) * vBall) ≤ H u := by
    calc
      _ ≤ g * ((2 * (cap nominal : ℝ) + 1) * vBall) :=
        mul_le_mul hm (mul_le_mul_of_nonneg_right (hCapCast n hn) hv) (by positivity) hg₀
      _ = H u := by change g * ((2 * (cap nominal : ℝ) + 1) * v u) = _; dsimp only [H]; ring
  have hExt : visitorCap + anchorCap ≤ 2 * cap nominal + 1 := by omega
  have hTwo : 2 * anchorCap ≤ 2 * cap nominal + 1 := by omega
  have hSmall : H u < 1 / 8 := hLoss.trans_le (min_le_left _ _)
  have hOuter : M * (((visitorCap + anchorCap : ℕ) : ℝ) * vBall) ≤ 1 / 2 :=
    (hSize M hMg _ hExt).trans (hSmall.le.trans (by norm_num))
  have hHalf : 1 / 2 ≤ d := by dsimp only [d]; linarith only [hOuter]
  have hd : 0 < d := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hHalf
  have hdOne : d ≤ 1 := sub_le_self _ (by positivity)
  have hRatio₀ : 0 ≤ ratio' / d - 1 := sub_nonneg.mpr ((le_div_iff₀ hd).mpr
    (by simpa only [one_mul] using hdOne.trans hratio))
  have hTwice (z : ℝ) (hz : 0 ≤ z) : z / d ≤ 2 * z := (div_le_iff₀ hd).mpr (calc
    z = (2 * z) * (1 / 2) := by ring
    _ ≤ (2 * z) * d := mul_le_mul_of_nonneg_left hHalf (by positivity))
  have hTwiceRatio : ratio' / d - 1 ≤ 2 * ratio := by
    exact (sub_le_self _ zero_le_one).trans (hTwice ratio hratio₀)
  have hq₀ : 0 ≤ q := (by positivity : 0 ≤ (2 / a) / radius).trans (le_max_left ..)
  have hq : q ≤ A / radius := by
    refine max_le (div_le_div_of_nonneg_right (le_max_left ..) hr₀.le) (div_le_div_of_nonneg_right ?_ hr₀.le)
    calc
      _ ≤ (2 * (2 * g)) / δ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hTwice g hg₀) (by norm_num)) hδ.le
      _ = (4 * g) / δ := by ring
      _ ≤ A := le_max_right ..
  have hκ₂ : q * (ratio' / d - 1) < κ₁ / 2 := by
    calc
      _ ≤ (A / radius) * (2 * ratio) :=
        mul_le_mul hq hTwiceRatio hRatio₀ (by positivity)
      _ = (2 * ratio * A) / radius := by ring
      _ < _ := by
        have hNominal : 2 * ratio * A < nominal * (κ₁ / 2) :=
          (div_lt_iff₀ (by positivity : 0 < κ₁ / 2)).mp hWide
        have hRadius' : nominal * (κ₁ / 2) ≤ radius * (κ₁ / 2) :=
          mul_le_mul_of_nonneg_right hRadius (by positivity)
        exact (div_lt_iff₀ hr₀).mpr (by rw [mul_comm (κ₁ / 2)]; exact hNominal.trans_le hRadius')
  have hOneH : M * vBall ≤ H u := by simpa using hSize M hMg 1 (by omega)
  have hκ₁' : 14 * (4 * M * vBall) < κ₁ / 2 := by
    have h := hLoss.trans_le ((min_le_right _ _).trans (min_le_right (ε / 18) (κ₁ / 112)))
    linarith only [hOneH, h]
  have hκSmall : κ < κ₁ := by dsimp only [κ]; linarith only [hκ₂, hκ₁']
  have hκNonneg : 0 ≤ κ := by dsimp only [κ]; positivity
  have hNear' : dist κ 0 < κ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hκNonneg]
    exact hκSmall.trans_le (min_le_left _ _)
  have hBound : bound < ε / 3 := by
    have h := hNear hNear'
    rwa [hφ₀, Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have hCap : M * (anchorCap : ℝ) * vBall ≤ H u := by
    rw [mul_assoc]
    exact hSize M hMg _ (by omega)
  have hPenalty : 6 * M * (anchorCap : ℝ) * vBall < ε / 3 := by
    have h := hLoss.trans_le ((min_le_right _ _).trans (min_le_left (ε / 18) (κ₁ / 112)))
    nlinarith only [hCap, h]
  have hCell : ((visitorCap + anchorCap : ℕ) : ℝ) * vBall ≤ radius ^ 3 / 2 := by
    have hSum : ((visitorCap + anchorCap : ℕ) : ℝ) * vBall ≤ H u := by
      simpa only [one_mul] using hSize 1 hg _ hExt
    linarith only [hSum, hRadiusCubed, hSmall]
  have hClear : clearance ≤ radius := by
    have h := Real.rpow_le_rpow hu₀.le hu₁.le (by norm_num : (0 : ℝ) ≤ 1 / 16)
    rw [Real.one_rpow] at h
    exact h.trans hr
  exact ⟨hr, by dsimp only [clearance]; positivity, hClear, hCell, hOuter,
    (hSize M hMg _ hTwo).trans (hSmall.le.trans (by norm_num)),
    hOneH.trans hSmall.le,
    (le_div_iff₀ hK).mp (hκSmall.le.trans (min_le_right _ _)), by linarith only [hBound, hPenalty]⟩

end
end BoseEinstein



