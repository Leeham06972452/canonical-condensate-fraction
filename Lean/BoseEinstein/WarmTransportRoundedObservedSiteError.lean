import BoseEinstein.WarmTransportRoundedObservedDensity
import BoseEinstein.WarmTransportRoundedCanonicalDiameter

/-! # Ordered warm terminal density with the physical site error -/

namespace BoseEinstein

open Filter Set MeasureTheory MarkedSegment
open scoped ENNReal Topology

noncomputable section

open private roundedWarmSelectionProbability_pos from BoseEinstein.WarmTransportRoundedRetainedMean

set_option maxHeartbeats 1900000 in
/-- All actual rounded terminal densities obey the observed (L^1) bound
under a single normalized selected law per mesh. The remaining error
is the exact local site-failure probability. -/
theorem exists_eventually_roundedWarmObservedSiteBudget
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hbase : 1 < base) {tolerance : ℝ} (hTol : 0 < tolerance) :
    ∃ η > (0 : ℝ), ∃ limit > (0 : ℝ), ∃ tMax > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) tMax,
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
        RoundedWarmObservedDensityBoundAt (scaledBox (hρ i) b) (v.densityDilation (hρ i))
          (densityDilationTemperature (hρ i) (T i)) (scaledInverseTemperature (ρ i) (T i))
          base nominal t₀ η limit (fun _ _ siteFail _ ↦ tolerance + siteFail) := by
  obtain ⟨obsMax, hObsMax, hObs⟩ := exists_eventually_roundedWarmObservedDensityBound v ρ T hρ hρ₀ hθ hθ₁ hWarm hbase
  obtain ⟨c, C, hc, _, hDiameter⟩ := exists_eventually_roundedWarmDiameterCost v ρ T hρ hρ₀ hθ hθ₁ hWarm hbase
  let η := min (1 / 2 : ℝ) (tolerance / 64)
  let δ := tolerance / 32
  let limit := tolerance / (24 * (1 + δ))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hLimit : 0 < limit := by dsimp only [limit]; positivity
  have hDecay : Tendsto (fun x : ℝ ↦ C * Real.exp (-x)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  obtain ⟨x₀, hTail⟩ := eventually_atTop.1 (hDecay.eventually_lt_const (by positivity : 0 < tolerance / 4))
  let A := max 1 x₀
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  let tMax := min obsMax (min ((1 / 8 : ℝ) ^ 4) ((c / A) ^ 2))
  refine ⟨η, hη, limit, hLimit, tMax, lt_min hObsMax (lt_min (by positivity) (by positivity)), ?_⟩
  intro t₀ ht₀
  have htObs : t₀ ∈ Ioo (0 : ℝ) obsMax := ⟨ht₀.1, (lt_min_iff.mp ht₀.2).1⟩
  have htTrim : t₀ < (1 / 8 : ℝ) ^ 4 := (lt_min_iff.mp (lt_min_iff.mp ht₀.2).2).1
  have htTiny : t₀ < (c / A) ^ 2 := (lt_min_iff.mp (lt_min_iff.mp ht₀.2).2).2
  have hw : t₀ ^ (1 / 4 : ℝ) < 1 / 8 := by
    have h := Real.rpow_lt_rpow ht₀.1.le htTrim (by norm_num : 0 < (1 / 4 : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)] at h
    norm_num at h
    exact h
  have hRoot : 0 < Real.sqrt t₀ := Real.sqrt_pos.mpr ht₀.1
  have hRootUpper : Real.sqrt t₀ ≤ c / A :=
    (Real.sqrt_le_left (div_nonneg hc.le hA.le)).mpr htTiny.le
  have hLarge : x₀ ≤ c / Real.sqrt t₀ := (le_max_right _ _).trans
    ((le_div_iff₀ hRoot).mpr (by
      have h := (le_div_iff₀ hA).mp hRootUpper
      rwa [mul_comm]))
  have hTail' : C * Real.exp (-c / Real.sqrt t₀) ≤ tolerance / 4 := by
    simpa only [neg_div] using (hTail _ hLarge).le
  filter_upwards [hObs t₀ htObs hη hη₁ hδ hLimit, hDiameter ht₀.1] with nominal hO hD
  filter_upwards [hO, hD] with i hO hD
  filter_upwards [hO, hD] with box hO hD
  let b := scaledBox (hρ i) box
  let τ := densityDilationTemperature (hρ i) (T i)
  intro L mesh r w k u clearance cap α q target law
  obtain ⟨hProb, hCells⟩ := hO L mesh
  refine ⟨hProb, ?_⟩
  intro n hn a ha₀ ha₁ site cell U obs siteFail diameter
  have hU := measurableSet_torusTerminalCube b.side site w cell
  have hwHalf : w < 1 / 2 := hw.trans (by norm_num)
  have hm := mesh.siteCount_pos (zero_lt_one.trans hbase)
  have hVolume : 0 < (volume : Measure (Torus b.side)).real U := by
    change 0 < (volume : Measure (Torus b.side)).real (torusTerminalCube b.side site w cell)
    rw [Measure.real_def, volume_torusTerminalCube b.side hm hn site cell (Real.rpow_pos_of_pos ht₀.1 _).le hwHalf.le,
      ENNReal.toReal_ofReal (pow_nonneg (torusTerminalCubeWidth_pos b.side hm hn hwHalf).le _)]
    exact pow_pos (torusTerminalCubeWidth_pos b.side hm hn hwHalf) _
  have hDiam : diameter ≤ tolerance / 4 := (hD L mesh hU hVolume).trans hTail'
  have hS : 0 ≤ siteFail := ENNReal.toReal_nonneg
  have ht : target ≤ 1 := idealFraction_le_one zero_le_one τ
  have hq : 0 ≤ q := (roundedWarmSelectionProbability_pos base nominal hLimit).le
  have hqLim : q ≤ limit := min_le_left _ _
  have hLoss : 6 * q * (target + δ) ≤ tolerance / 4 := calc
    _ ≤ 6 * q * (1 + δ) := mul_le_mul_of_nonneg_left (by linarith only [ht]) (by positivity)
    _ ≤ 6 * limit * (1 + δ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqLim (by norm_num))
      (by positivity)
    _ = _ := by dsimp only [limit]; field_simp; ring
  have hSite : target * siteFail ≤ siteFail := mul_le_of_le_one_left hS ht
  have hEta : η ≤ tolerance / 64 := min_le_right _ _
  exact (hCells hn ha₀ ha₁ site cell).trans (by dsimp only [δ] at *; linarith only [hSite, hDiam, hLoss, hEta, hTol])

end
end BoseEinstein
