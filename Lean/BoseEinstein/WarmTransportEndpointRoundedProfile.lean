import BoseEinstein.WarmTransportEndpointProfileBudgets

/-! The warm endpoint profile on the physical rounded mesh in the ordered limit. -/

namespace BoseEinstein

open Filter MeasureTheory Set MarkedSegment MarkedSegment.WholePeriodBath
open scoped Topology ENNReal

open private nativeInverseTemperature_le_scaled from BoseEinstein.OpenArmWholePeriodCanonicalRoundedWarmMean

noncomputable section

/-- The actual rounded warm profile uses the same odd cutoff and the
same terminal width band as the warm population law. The subdivision
can be chosen once per mesh, and the profile is valid for every choice
in that band. -/
def RoundedWarmTerminalProfileAt (b : Box) (v : Interaction) (τ : Temperature)
    (β : ℝ) (base : ℕ) (nominal t₀ ε : ℝ) : Prop :=
  ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal b.side.val),
    let r := torusMeshWidth b.side mesh.siteCount
    let k := ⌊t₀ * r ^ 2 / β⌋₊
    let u := v.scatteringLength
    let cap := ⌊r ^ 10⌋₊
    let w := t₀ ^ (1 / 4 : ℝ)
    let a (n : ℕ) := torusTerminalCubeWidth b.side mesh.siteCount n w
    (∃ n > 0, (t₀ ^ 2 * r / 4) ^ 3 ≤ (a n) ^ 3 ∧ 2 * a n ≤ t₀ ^ 2 * r) ∧
    ∀ {n : ℕ}, 0 < n → (t₀ ^ 2 * r / 4) ^ 3 ≤ (a n) ^ 3 → 2 * a n ≤ t₀ ^ 2 * r →
      WarmTerminalProfileBound b τ k v r u cap cap mesh.siteCount n w (1 + ε)

set_option maxHeartbeats 2100000 in
/-- The original warm terminal profile has arbitrarily small flatness
error on the actual rounded mesh. Fix a small cutoff multiplier first,
then take large nominal widths, dilution, and thermodynamic volume. -/
theorem exists_eventually_roundedWarmTerminalProfile
    (v : Interaction) (ρ : ℕ → ℝ) (temp : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ)
    (hWarm : Tendsto (fun i ↦ (temp i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hbase : 1 < base) {ε : ℝ} (hε : 0 < ε) :
    ∃ tMax > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) tMax,
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
        RoundedWarmTerminalProfileAt (scaledBox (hρ i) box) (v.densityDilation (hρ i))
          (densityDilationTemperature (hρ i) (temp i)) (scaledInverseTemperature (ρ i) (temp i))
          base nominal t₀ ε := by
  obtain ⟨threshold,hThreshold,hIntervals⟩ := exists_warmTerminalProfileBound_of_intervals hε
  refine ⟨min threshold ((1 / 8 : ℝ) ^ 4), lt_min hThreshold (by positivity), ?_⟩
  intro t₀ ht₀
  have htInterval : t₀ ∈ Ioo (0 : ℝ) threshold := ⟨ht₀.1, (lt_min_iff.mp ht₀.2).1⟩
  have hSmall : t₀ < (1 / 8 : ℝ) ^ 4 := (lt_min_iff.mp ht₀.2).2
  have htOne : t₀ ≤ 1 := hSmall.le.trans (by norm_num)
  have hTrim : t₀ ^ (1 / 4 : ℝ) < 1 / 8 := by
    have h := Real.rpow_lt_rpow ht₀.1.le hSmall (by norm_num : 0 < (1 / 4 : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)] at h
    norm_num at h
    exact h
  let β₀ := (idealTemperature 1 * θ)⁻¹
  let βMin := β₀ / 2
  let βMax := 2 * β₀
  let τ (i : ℕ) := densityDilationTemperature (hρ i) (temp i)
  let w (i : ℕ) := v.densityDilation (hρ i)
  let u (i : ℕ) := (w i).scatteringLength
  have hβ₀ : 0 < β₀ := inv_pos.mpr (mul_pos (idealTemperature_pos one_pos) hθ)
  have hβMin : 0 < βMin := by dsimp only [βMin]; positivity
  have hβMax : β₀ < βMax := by dsimp only [βMax]; linarith only [hβ₀]
  have hβMin' : βMin < β₀ := by dsimp only [βMin]; linarith only [hβ₀]
  have hTemp := (tendsto_inverseTemperatures_of_reducedTemperature ρ temp hρ hθ hWarm).1
  have huLim : Tendsto u atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [u,w,Interaction.scatteringLength_densityDilation,zero_mul,Function.comp_apply] using
      h.mul_const v.scatteringLength
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((4 * Real.pi * βMax) / t₀)]
    with nominal hNominal hNominalLarge
  have hNominal₀ : 0 < nominal := one_pos.trans_le hNominal
  let RMax := (base : ℝ) * nominal
  have hBase : 0 < base := zero_lt_one.trans hbase
  have hRMax : nominal ≤ RMax := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 hBase) hNominal₀.le
  let K := ⌊t₀ * RMax ^ 2 / βMin⌋₊
  let visitorMax := ⌊RMax ^ 10⌋₊
  obtain ⟨uMax,huMax,LMin,_,hMean⟩ :=
    hIntervals t₀ htInterval hNominal₀ hRMax hβMin (hβMin'.trans hβMax).le K visitorMax
  filter_upwards [hTemp.eventually_const_lt hβMin', hTemp.eventually_lt_const hβMax,
    huLim.eventually_lt_const huMax, eventually_confinementRange_densityDilation_le v ρ hρ hρ₀]
    with i hβLo hβHi huHi hRange
  have hSide : Tendsto (fun box ↦ (scaledBox (hρ i) box).side.val) (thermodynamic (ρ i)) atTop :=
    (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  filter_upwards [hSide.eventually_ge_atTop LMin] with box hLarge
  let b := scaledBox (hρ i) box
  let β := scaledInverseTemperature (ρ i) (temp i)
  intro L mesh r k u' cap trim width
  have hr : r ∈ Icc nominal RMax := by
    dsimp only [r]
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact ⟨mesh.fineSide_mem.1, mesh.fineSide_mem.2.le⟩
  have hr₀ := hNominal₀.trans_le hr.1
  have hβNative : (τ i).val⁻¹ ≤ β := nativeInverseTemperature_le_scaled (hρ i) (temp i)
  have hβBounds : (τ i).val⁻¹ ∈ Icc βMin βMax := ⟨hβLo.le,hβHi.le⟩
  have hβ' : βMin ≤ β := hβBounds.1.trans hβNative
  have hk : k ≤ K := by
    apply Nat.floor_mono
    exact (div_le_div_of_nonneg_left (mul_nonneg ht₀.1.le (sq_nonneg r)) hβMin hβ').trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le hr.2 2) ht₀.1.le) hβMin.le)
  have hCap : cap ≤ visitorMax := Nat.floor_mono (pow_le_pow_left₀ hr₀.le hr.2 10)
  have hTime : β ≤ t₀ * r ^ 2 := by
    have hβCalc : β = (4 * Real.pi) * (τ i).val⁻¹ := by
      rw [show β = scaledInverseTemperature (ρ i) (temp i) from rfl, scaledInverseTemperature_eq_reducedTemperature (hρ i),
        show (τ i).val = _ from densityDilationTemperature_eq_reducedTemperature (hρ i) (temp i), div_eq_mul_inv]
    rw [hβCalc]
    have hN : 4 * Real.pi * βMax ≤ t₀ * nominal := by
      simpa only [mul_comm nominal t₀] using (div_le_iff₀ ht₀.1).mp hNominalLarge
    have hnSq : nominal ≤ r ^ 2 := by
      have hOne : 1 ≤ r := hNominal.trans hr.1
      exact hr.1.trans (by nlinarith only [mul_nonneg hr₀.le (sub_nonneg.mpr hOne)])
    exact (mul_le_mul_of_nonneg_left hβBounds.2 (by positivity)).trans
      (hN.trans (mul_le_mul_of_nonneg_left hnSq ht₀.1.le))
  have hArm := densityDilation_roundedWarmArmDuration_bounds (hρ i) (temp i) ht₀.1 hTime
  have hScale : 3 * t₀ / (8 * Real.pi) ≤ 2 * t₀ := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * Real.pi)).mpr
    have hPi := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ 16 * Real.pi by linarith only [Real.pi_gt_three]) ht₀.1.le
    nlinarith only [hPi]
  have hTimeHigh := hArm.2.trans (mul_le_mul_of_nonneg_right hScale (sq_nonneg r))
  have hM := mesh.siteCount_pos hBase
  have hz : 0 < t₀ ^ 2 * r / 2 := div_pos (mul_pos (pow_pos ht₀.1 _) hr₀) (by norm_num)
  have hFit : t₀ ^ 2 * r / 2 ≤ torusMeshWidth b.side mesh.siteCount * (1 - 2 * t₀ ^ (1 / 4 : ℝ)) := by
    change t₀ ^ 2 * r / 2 ≤ r * (1 - 2 * t₀ ^ (1 / 4 : ℝ))
    have h : t₀ ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ht₀.1.le htOne 2
    have hs : t₀ ^ 2 / 2 ≤ 1 - 2 * t₀ ^ (1 / 4 : ℝ) := by linarith only [h,hTrim]
    simpa only [div_mul_eq_mul_div, mul_comm r] using mul_le_mul_of_nonneg_right hs hr₀.le
  obtain ⟨n,hn,hlo,hhi⟩ := exists_torusTerminalCubeWidth_between b.side mesh.siteCount hz hFit
  refine ⟨⟨n,hn,?_,by linarith only [hhi]⟩,?_⟩
  · have ha' : t₀ ^ 2 * r / 4 ≤ torusTerminalCubeWidth b.side mesh.siteCount n (t₀ ^ (1 / 4 : ℝ)) := by
      linarith only [hlo]
    exact pow_le_pow_left₀ (by positivity : 0 ≤ t₀ ^ 2 * r / 4) ha' 3
  · intro n₁ hn₁ hl hu
    have haPos := torusTerminalCubeWidth_pos b.side hM hn₁ (hTrim.trans (by norm_num))
    have hMin : t₀ ^ 2 * r / 4 ≤ torusTerminalCubeWidth b.side mesh.siteCount n₁ (t₀ ^ (1 / 4 : ℝ)) :=
      (pow_le_pow_iff_left₀ (by positivity) haPos.le (by decide : (3 : ℕ) ≠ 0)).mp hl
    exact hMean b (τ i) (w i) k cap cap r u' hr hβBounds hk hCap hCap
      ⟨Interaction.scatteringLength_pos _,huHi⟩ hRange hLarge hArm.1 hTimeHigh hM hn₁ rfl hMin hu

end
end BoseEinstein
