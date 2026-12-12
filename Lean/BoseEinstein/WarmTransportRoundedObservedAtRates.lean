import BoseEinstein.WarmTransportRoundedObservedSiteError
import BoseEinstein.WarmTransportRoundedSiteFailure

/-! The observed terminal error at the same fixed marking and selection rates as the route. -/

namespace BoseEinstein

open Filter MeasureTheory Set MarkedSegment OAI.HardSphere
open scoped ENNReal Topology

open private roundedWarmSelectionProbability_pos from BoseEinstein.WarmTransportRoundedRetainedMean

noncomputable section

set_option maxHeartbeats 1950000 in
/-- Prescribed marking and selection rates give the rounded observed
terminal error provided their explicit losses fit the error budget. -/
theorem exists_eventually_roundedWarmObservedDensityConcentration_atRates
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hb : 1 < base) {tolerance η limit : ℝ} (hTol : 0 < tolerance)
    (hη : η ∈ Ioc (0 : ℝ) 1) (hMark : 12 * η ≤ tolerance / 4)
    (hLimit : 0 < limit) (hSelection : 6 * limit * (1 + tolerance / 24) ≤ tolerance / 4) :
    ∃ tMax > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) tMax,
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
        RoundedWarmObservedDensityBoundAt (scaledBox (hρ i) box) (v.densityDilation (hρ i))
          (densityDilationTemperature (hρ i) (T i)) (scaledInverseTemperature (ρ i) (T i))
          base nominal t₀ η limit (fun _ _ _ _ ↦ tolerance) := by
  obtain ⟨obsMax, hObsMax, hObs⟩ := exists_eventually_roundedWarmObservedDensityBound v ρ T hρ hρ₀ hθ hθ₁ hWarm hb
  obtain ⟨c, C, hc, _, hDiameter⟩ := exists_eventually_roundedWarmDiameterCost v ρ T hρ hρ₀ hθ hθ₁ hWarm hb
  have hDecay : Tendsto (fun x : ℝ ↦ C * Real.exp (-x)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  obtain ⟨x₀, hTail⟩ := eventually_atTop.1 (hDecay.eventually_lt_const (by positivity : 0 < tolerance / 8))
  let X := max 1 x₀
  have hX : 0 < X := zero_lt_one.trans_le (le_max_left _ _)
  let tMax := min obsMax (min ((1 / 8 : ℝ) ^ 4) ((c / X) ^ 2))
  refine ⟨tMax, lt_min hObsMax (lt_min (by positivity) (by positivity)), ?_⟩
  intro t₀ ht₀
  obtain ⟨htObs, htTrim, htTiny⟩ := by simpa only [tMax, lt_min_iff] using ht₀.2
  have hw : t₀ ^ (1 / 4 : ℝ) < 1 / 8 := by
    have h := Real.rpow_lt_rpow ht₀.1.le htTrim (by norm_num : 0 < (1 / 4 : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)] at h
    norm_num at h
    exact h
  have hRoot : 0 < Real.sqrt t₀ := Real.sqrt_pos.mpr ht₀.1
  have hRootUpper : Real.sqrt t₀ ≤ c / X := (Real.sqrt_le_left (div_nonneg hc.le hX.le)).mpr htTiny.le
  have hLarge : x₀ ≤ c / Real.sqrt t₀ := (le_max_right _ _).trans ((le_div_iff₀ hRoot).mpr (by
    have h := (le_div_iff₀ hX).mp hRootUpper
    rwa [mul_comm]))
  have hDiamSmall : C * Real.exp (-c / Real.sqrt t₀) ≤ tolerance / 8 := by
    simpa only [neg_div] using (hTail _ hLarge).le
  have hS := eventually_roundedWarmCanonicalSiteFailure v ρ T hρ hρ₀ hθ hθ₁ hWarm hb
    (show 0 < tolerance / 8 by positivity)
  let δ := tolerance / 24
  filter_upwards [hObs t₀ ⟨ht₀.1, htObs⟩ hη.1 hη.2 (show 0 < δ by positivity) hLimit, hDiameter ht₀.1, hS]
    with nominal hO hD hS
  filter_upwards [hO, hD, hS] with i hO hD hS
  filter_upwards [hO, hD, hS] with box hO hD hS
  let b := scaledBox (hρ i) box
  let τ := densityDilationTemperature (hρ i) (T i)
  intro L mesh r w k u clearance cap α q target law
  obtain ⟨hProb, hCells⟩ := hO L mesh
  refine ⟨hProb, ?_⟩
  intro n hn a ha₀ ha₁ site cell U observed siteFail diameter
  have hU := measurableSet_torusTerminalCube b.side site w cell
  have hwHalf : w < 1 / 2 := hw.trans (by norm_num)
  have hm := mesh.siteCount_pos (zero_lt_one.trans hb)
  have hVolume : 0 < (volume : Measure (Torus b.side)).real U := by
    change 0 < (volume : Measure (Torus b.side)).real (torusTerminalCube b.side site w cell)
    rw [Measure.real_def, volume_torusTerminalCube b.side hm hn site cell (Real.rpow_pos_of_pos ht₀.1 _).le hwHalf.le,
      ENNReal.toReal_ofReal (pow_nonneg (torusTerminalCubeWidth_pos b.side hm hn hwHalf).le _)]
    exact pow_pos (torusTerminalCubeWidth_pos b.side hm hn hwHalf) _
  have hDiam : diameter ≤ tolerance / 8 := (hD L mesh hU hVolume).trans hDiamSmall
  have hSite : target * siteFail ≤ tolerance / 8 :=
    (mul_le_of_le_one_left ENNReal.toReal_nonneg (idealFraction_le_one zero_le_one τ)).trans (hS L mesh site k)
  have hSelection' : 6 * q * (target + δ) ≤ tolerance / 4 := calc
    _ ≤ 6 * q * (1 + δ) := mul_le_mul_of_nonneg_left (add_le_add (idealFraction_le_one zero_le_one τ) le_rfl)
      (mul_nonneg (by norm_num) (roundedWarmSelectionProbability_pos base nominal hLimit).le)
    _ ≤ 6 * limit * (1 + δ) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) (by positivity)
    _ ≤ _ := hSelection
  exact (hCells hn ha₀ ha₁ site cell).trans (by dsimp only [δ] at *; linarith only [hMark, hSite, hDiam, hSelection'])

end
end BoseEinstein
