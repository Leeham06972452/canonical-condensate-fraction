import BoseEinstein.WarmTransportRoundedHeldThresholdBudget
import BoseEinstein.WarmTransportRoundedObservedAtRates
import BoseEinstein.WarmTransportRoundedReservedAllowance

/-! The cap multiplying the local clearance loss is paid in the dilute limit. -/

namespace BoseEinstein

open Filter Set MeasureTheory GoodSiteRouting
open scoped Topology ENNReal

noncomputable section

/-- At fixed nominal width the product of the physical home cap and the
local unary comparison cost tends to zero uniformly over rounded widths. -/
theorem eventually_roundedWarmHeldClearanceCost_mul_cap_le
    (v : Interaction) (ρ : ℕ → ℝ) (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (base : ℕ) {M tolerance : ℝ} (hM : 0 ≤ M) (hTol : 0 < tolerance) :
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ r ∈ Ico nominal ((base : ℝ) * nominal),
      let u := (v.densityDilation (hρ i)).scatteringLength
      let clearance := u ^ (1 / 16 : ℝ)
      let cap := ⌊r ^ 10⌋₊
      (cap : ℝ) * ((M / r ^ 3) * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))) ≤ tolerance := by
  let u (i : ℕ) := (v.densityDilation (hρ i)).scatteringLength
  let f (i : ℕ) := (u i) ^ (1 / 16 : ℝ)
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [u, Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const v.scatteringLength
  have hf : Tendsto f atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 16 : ℝ) (Or.inr (by norm_num))).tendsto.comp hu
    rw [Real.zero_rpow (by norm_num : (1 / 16 : ℝ) ≠ 0)] at h
    exact h
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with nominal hNominal
  let capMax := ⌊((base : ℝ) * nominal) ^ 10⌋₊
  let C := (capMax : ℝ) * (M * (((2 * capMax : ℕ) : ℝ) * (4 * Real.pi)))
  have hDecay : Tendsto (fun i ↦ C * f i ^ 3) atTop (𝓝 0) := by
    simpa using (hf.pow 3).const_mul C
  filter_upwards [hDecay.eventually_le_const hTol] with i hSmall
  intro r hr u₀ clearance cap
  have hr₁ := hNominal.trans hr.1
  have hr₀ := zero_le_one.trans hr₁
  have hCap : cap ≤ capMax := Nat.floor_mono (pow_le_pow_left₀ hr₀ hr.2.le 10)
  have hDouble : ((2 * cap : ℕ) : ℝ) ≤ ((2 * capMax : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left 2 hCap
  have hM' : M / r ^ 3 ≤ M := div_le_self hM (one_le_pow₀ hr₁)
  have hClear : 0 ≤ clearance := Real.rpow_nonneg (Interaction.scatteringLength_pos _).le _
  calc
    _ ≤ (capMax : ℝ) * (M * (((2 * capMax : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))) := by gcongr
    _ = C * f i ^ 3 := by
      change _ = C * clearance ^ 3
      unfold C
      ring
    _ ≤ _ := hSmall

/-- Each actual terminal unary is integrable and close to the ideal fraction
under the original held law and the prescribed rounded marking rates. -/
def RoundedWarmHeldUnaryBudgetAt (b : Box) (v : Interaction) (τ : Temperature)
    (β : ℝ) (base : ℕ) (nominal t₀ η limit tolerance : ℝ) : Prop :=
  ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal b.side.val),
    let r := torusMeshWidth b.side mesh.siteCount
    let k := ⌊t₀ * r ^ 2 / β⌋₊
    let w := t₀ ^ (1 / 4 : ℝ)
    let u := v.scatteringLength
    let clearance := u ^ (1 / 16 : ℝ)
    let cap := ⌊r ^ 10⌋₊
    let α := roundedWarmCandidateMarkRate η k
    let q := roundedWarmSelectionProbability base nominal limit
    let e := idealFraction 1 τ
    IsProbabilityMeasure (warmTransportClosedEnvironmentMeasure b τ k v r u clearance cap cap α q) ∧
    ∀ {n : ℕ}, 0 < n →
      let a := torusTerminalCubeWidth b.side mesh.siteCount n w
      (t₀ ^ 2 * r / 4) ^ 3 ≤ a ^ 3 → 2 * a ≤ t₀ ^ 2 * r →
      ∀ (site : Child mesh.siteCount) (cell : Child n),
        let home := torusMeshCell b.side site
        let U := torusTerminalCube b.side site w cell
        ∀ {sites : Set (Torus b.side)}, MeasurableSet sites → home ⊆ sites →
          let μ := warmTransportReservedHeldEnvironmentMeasure b τ k v r u clearance cap cap α q sites
          let f := warmTransportReservedHeldUnaryIntensity (b := b) (T := τ) (k := k) v r u clearance cap cap α home U
          (∫ y, |f y - e| ∂μ) ≤ tolerance

set_option maxHeartbeats 2600000 in
/-- The ordered observed density, reserved root allowance and ordinary
unary comparison all use the same rounded physical law. -/
theorem exists_eventually_roundedWarmHeldUnaryBudget_atRates
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hb : 1 < base) {tolerance η limit : ℝ} (hTol : 0 < tolerance)
    (hη : η ∈ Ioc (0 : ℝ) 1) (hMark : 12 * η ≤ tolerance / 4)
    (hLimit : 0 < limit) (hSelection : 6 * limit * (1 + tolerance / 24) ≤ tolerance / 4) :
    ∃ tMax > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) tMax,
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
        RoundedWarmHeldUnaryBudgetAt (scaledBox (hρ i) box) (v.densityDilation (hρ i))
          (densityDilationTemperature (hρ i) (T i)) (scaledInverseTemperature (ρ i) (T i))
          base nominal t₀ η limit (3 * tolerance) := by
  obtain ⟨obsMax, hObsMax, hObs⟩ := exists_eventually_roundedWarmObservedDensityConcentration_atRates
    v ρ T hρ hρ₀ hθ hθ₁ hWarm hb hTol hη hMark hLimit hSelection
  obtain ⟨envMax, hEnvMax, hEnv⟩ := exists_eventually_roundedWarmHeldSiteEnvelope
    v ρ T hρ hρ₀ hθ hWarm hb (show 0 < (1 / 2 : ℝ) by norm_num)
  let tMax := min obsMax (min envMax ((1 / 8 : ℝ) ^ 4))
  refine ⟨tMax, lt_min hObsMax (lt_min hEnvMax (by positivity)), ?_⟩
  intro t₀ ht₀
  obtain ⟨htObs, htEnv, htTrim⟩ := by simpa only [tMax, lt_min_iff] using ht₀.2
  have hw : t₀ ^ (1 / 4 : ℝ) < 1 / 8 := by
    have h := Real.rpow_lt_rpow ht₀.1.le htTrim (by norm_num : 0 < (1 / 4 : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)] at h
    norm_num at h
    exact h
  have hb₀ : 0 < base := zero_lt_one.trans hb
  obtain ⟨M, hM, hE⟩ := hEnv t₀ ⟨ht₀.1, htEnv⟩
  have hO := hObs t₀ ⟨ht₀.1, htObs⟩
  have hA := eventually_one_div_roundedWarmTerminalNormalization_le ρ T hρ hθ hWarm hb₀ hη.1 ht₀.1 hTol
  have hC := eventually_roundedWarmHeldClearanceCost_mul_cap_le v ρ hρ hρ₀ base hM.le (tolerance := 1) zero_lt_one
  filter_upwards [hO, hE, hA, hC, eventually_ge_atTop (1 : ℝ)] with nominal hO hE hA hC hNominal
  filter_upwards [hO, hE, hA, hC] with i hO hE hA hC
  filter_upwards [hO, hE, hA] with box hO hE hA
  let b := scaledBox (hρ i) box
  let W := v.densityDilation (hρ i)
  let τ := densityDilationTemperature (hρ i) (T i)
  intro L mesh r k w u clearance cap α q e
  obtain ⟨hProb, hObs⟩ := hO L mesh
  refine ⟨hProb, ?_⟩
  intro n hn a haLo haHi site cell home U sites hSites hSubset μ f
  have hr : r ∈ Ico nominal ((base : ℝ) * nominal) := by
    change torusMeshWidth b.side mesh.siteCount ∈ _
    rw [mesh.torusMeshWidth_siteCount hb₀]
    exact mesh.fineSide_mem
  have hr₀ := zero_le_one.trans (hNominal.trans hr.1)
  obtain ⟨hq, hq₁, _, _, _⟩ := roundedWarmSelectionScales base nominal limit r hLimit hr₀ hr.2.le
  have hW : w ∈ Ico 0 (1 / 2) := ⟨Real.rpow_nonneg ht₀.1.le _, hw.trans (by norm_num)⟩
  have hm := mesh.siteCount_pos hb₀
  have hVol : 0 < (volume : Measure (Torus b.side)).real U := by
    rw [show U = torusTerminalCube b.side site w cell from rfl,
      volumeReal_torusTerminalCube b.side hm hn site cell hW.1 hW.2]
    exact pow_pos (torusTerminalCubeWidth_pos b.side hm hn hW.2) _
  have hα : 0 < α := by
    unfold α roundedWarmCandidateMarkRate
    exact div_pos hη.1 (by exact_mod_cast MarkedSegment.WholePeriodBath.halfPieces_pos k)
  let d := α * (volume : Measure (Torus b.side)).real U
  have hd : 0 < d := mul_pos hα hVol
  have hE' := hE L mesh
  have hLocal := integral_warmTransportReservedHeldUnaryIntensity_deviation_le_of_siteEnvelope
    W u cap cap hm (Interaction.scatteringLength_pos _).le hM.le (by norm_num : (1 / 2 : ℝ) < 1)
    hE' hq (hq₁.trans (by norm_num)) site hSites hSubset (measurableSet_torusTerminalCube b.side site w cell) hd e hProb
  have hAllowance : 1 / d ≤ tolerance := hA L mesh hn hW haLo site cell
  have hClearCost : (cap : ℝ) * ((M / r ^ 3) * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))) ≤ 1 := hC r hr
  have hLoss : (1 + (cap : ℝ) * ((M / r ^ 3) * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3)))) / d ≤ 2 * tolerance := by
    calc
      _ ≤ 2 / d := div_le_div_of_nonneg_right (by linarith only [hClearCost]) hd.le
      _ = 2 * (1 / d) := by rw [← mul_div_assoc, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hAllowance (by norm_num)
  exact hLocal.trans ((add_le_add (hObs hn haLo haHi site cell) hLoss).trans_eq (by ring))

end
end BoseEinstein
