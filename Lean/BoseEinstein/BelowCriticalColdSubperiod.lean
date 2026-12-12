import BoseEinstein.BelowCriticalTemperatureScales
import BoseEinstein.CanonicalSubperiodTerminalOrderedBounds
import BoseEinstein.CanonicalPhysicalWeylInputs

/-! # The cold endpoint limit from the physical subperiod statistics -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped ENNReal Topology

noncomputable section

/-- The interaction range after spatial dilation satisfies the bath cutoff
at small scattering scale for any of the fixed physical interactions. -/
theorem eventually_confinementRange_densityDilation_le {ι : Type*} {F : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ F (𝓝 0)) :
    ∀ᶠ i in F, confinementRange (v.densityDilation (hρ i)) ≤
      (v.densityDilation (hρ i)).scatteringLength ^ (4 / 5 : ℝ) := by
  let u (i : ι) := (v.densityDilation (hρ i)).scatteringLength
  let C := confinementRange v / v.scatteringLength
  have hu (i : ι) : 0 < u i := Interaction.scatteringLength_pos _
  have hu₀ : Tendsto u F (𝓝 0) := by
    have hρPow := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at hρPow
    simp only [u, Interaction.scatteringLength_densityDilation]
    simpa only [zero_mul, Function.comp_apply] using hρPow.mul_const v.scatteringLength
  have hPow := (Real.continuousAt_rpow_const 0 (1 / 5) (Or.inr (by norm_num))).tendsto.comp hu₀
  rw [Real.zero_rpow (by norm_num : (1 / 5 : ℝ) ≠ 0)] at hPow
  have hSmall : Tendsto (fun i ↦ C * u i ^ (1 / 5 : ℝ)) F (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using hPow.const_mul C
  filter_upwards [(tendsto_order.1 hSmall).2 _ zero_lt_one] with i hi
  have hRange : confinementRange (v.densityDilation (hρ i)) = C * u i := by
    dsimp only [C, u]
    rw [confinementRange_densityDilation, Interaction.densityDilation, Interaction.scatteringLength_canonicalKineticDilation]
    field_simp [(Interaction.scatteringLength_pos v).ne']
  rw [hRange]
  change C * u i ≤ u i ^ (4 / 5 : ℝ)
  calc
    C * u i = (C * u i ^ (1 / 5 : ℝ)) * u i ^ (4 / 5 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add (hu i), show (1 / 5 : ℝ) + 4 / 5 = 1 by norm_num, Real.rpow_one]
    _ ≤ 1 * u i ^ (4 / 5 : ℝ) := mul_le_mul_of_nonneg_right hi.le (Real.rpow_nonneg (hu i).le _)
    _ = _ := one_mul _

/-- The healing length of the dilated physical interaction. -/
def densityDilationHealingLength (v : Interaction) {ρ : ℝ} (hρ : 0 < ρ) : ℝ :=
  (Real.sqrt (v.densityDilation hρ).scatteringLength)⁻¹

/-- The healing length diverges in the dilute limit. -/
theorem tendsto_densityDilationHealingLength {ι : Type*} {F : Filter ι} (v : Interaction)
    (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ F (𝓝 0)) :
    Tendsto (fun i ↦ densityDilationHealingLength v (hρ i)) F atTop := by
  apply tendsto_inv_nhdsGT_zero.comp
  have hρPow := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
  rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at hρPow
  have hu : Tendsto (fun i ↦ (v.densityDilation (hρ i)).scatteringLength) F (𝓝 0) := by
    simp only [Interaction.scatteringLength_densityDilation]
    simpa only [zero_mul, Function.comp_apply] using hρPow.mul_const v.scatteringLength
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun i ↦ Real.sqrt_pos.2 (Interaction.scatteringLength_pos _)⟩
  simpa only [Real.sqrt_zero, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hu

/-- The joint site tests and two population costs on the rounded density-one
meshes in the order of limits of the cold branch. -/
def BelowCriticalColdSubperiodStatistics (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) (base : ℕ) (ζ a : ℝ) (coarseMultiplier : ℝ := 4) : Prop :=
  ∀ ε > 0, ∀ pTest : ℝ≥0∞, 0 < pTest → pTest ≤ 1 → ∃ threshold > (0 : ℝ),
    ∀ t₀ ∈ Ioo (0 : ℝ) threshold, ∃ capA capV : ℝ → ℕ,
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      let f := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let K := densityDilationHealingLength v (hρ i)
      ∀ mesh : RoundedCondensateMesh (base : ℝ) (coarseMultiplier * K) nominal b.side.val,
        let R := torusMeshWidth b.side mesh.siteCount
        let r := t₀ * R ^ 2
        let l := τ.val⁻¹ / 2 - r
        ∀ hr : 0 < r,
          CanonicalSubperiodTerminalStatisticalBounds b f τ l hr f.scatteringLength t₀ a 1
            (4 * K / R) ζ ε (capA nominal) (capV nominal) mesh.siteCount
            (base ^ mesh.coarseLevel) (base ^ mesh.fineLevel) pTest

set_option maxHeartbeats 1800000 in
/-- Once the cold physical counts and joint tests are controlled, the
original temperature-dependent endpoint average has the desired dilute
lower limit along the cold sequence. -/
theorem eventually_openCycleEndpointAverage_ge_of_coldSubperiodStatistics_atScale
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ atTop (𝓝[>] 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ a : ℝ} (hζ : 0 ≤ ζ) (hζb : (base : ℝ) ^ ζ = 2) (ha : 0 < a)
    {coarseMultiplier : ℝ} (hCoarse : 4 ≤ coarseMultiplier)
    (hStatistics : BelowCriticalColdSubperiodStatistics v ρ T hρ base ζ a coarseMultiplier) :
    ∀ ε > 0, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
      ENNReal.ofReal (ρ i * (idealFraction (ρ i) (T i) - ε)) ≤ openCycleEndpointAverage b v (T i) := by
  let K (i : ℕ) := densityDilationHealingLength v (hρ i)
  let τ (i : ℕ) := densityDilationTemperature (hρ i) (T i)
  let f (i : ℕ) := v.densityDilation (hρ i)
  let sideFilter : Filter Box := comap (fun (b : Box) ↦ b.side.val) atTop
  have hSide : Tendsto (fun (b : Box) ↦ b.side.val) sideFilter atTop := tendsto_comap
  have hρZero := hρ₀.mono_right nhdsWithin_le_nhds
  have hK : Tendsto K atTop atTop := tendsto_densityDilationHealingLength v ρ hρ hρZero
  have hβ : Tendsto (fun i ↦ (τ i).val⁻¹) atTop atTop :=
    tendsto_nativeInverseTemperature_atTop_of_reducedTemperature_zero ρ T hρ hCold
  have hu : Tendsto (fun i ↦ (f i).scatteringLength) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun i ↦ Interaction.scatteringLength_pos _⟩
    have hPow := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρZero
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at hPow
    simp only [f, Interaction.scatteringLength_densityDilation]
    simpa only [zero_mul, Function.comp_apply] using hPow.mul_const v.scatteringLength
  have hZ := (eventually_volumeThenDilute ρ).1
    (eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρZero)
  apply eventually_openCycleEndpointAverage_ge_of_densityUnitSmallLoss v ρ T hρ hρ₀
    (B := base) (by omega) (hK.const_mul_atTop ((by norm_num : (0 : ℝ) < 4).trans_le hCoarse))
  intro tolerance hTolerance
  let ε := min (tolerance / 112) 1
  let d := tolerance / 4
  have hε : 0 < ε := lt_min (by positivity) one_pos
  have hεBound : ε ≤ tolerance / 112 := min_le_left _ _
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨pMax, hpMax, hpMax₁, threshold, hThreshold, hCompare⟩ :=
    exists_eventually_terminalCubeKernelLowerBound_of_subperiodStatisticalBounds (id : Box → Box) hSide
      hBase hContract ha (δ := 1 / 2) (e := 1) (densityCap := 2) (by norm_num) (by norm_num)
        le_rfl hd hε (min_le_right _ _) (by norm_num)
  obtain ⟨threshold', hThreshold', hStat⟩ := hStatistics ε hε pMax hpMax hpMax₁
  let wMax := min tolerance (1 / 8 : ℝ)
  have hWMax : 0 < wMax := lt_min hTolerance (by norm_num)
  let t₀ := min threshold (min threshold' (wMax ^ 4)) / 2
  have ht₀ : 0 < t₀ := half_pos (lt_min hThreshold (lt_min hThreshold' (pow_pos hWMax _)))
  have ht₀' : t₀ < min threshold (min threshold' (wMax ^ 4)) :=
    half_lt_self (lt_min hThreshold (lt_min hThreshold' (pow_pos hWMax _)))
  have hw : t₀ ^ (1 / 4 : ℝ) ∈ Icc (0 : ℝ) wMax := by
    refine ⟨Real.rpow_nonneg ht₀.le _, ?_⟩
    have h := Real.rpow_le_rpow ht₀.le ((lt_min_iff.mp (lt_min_iff.mp ht₀').2).2.le)
      (by norm_num : 0 ≤ (1 / 4 : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul hWMax.le] at h
    norm_num at h
    exact h
  obtain ⟨capA, capV, hInputs⟩ := hStat t₀ ⟨ht₀, (lt_min_iff.mp (lt_min_iff.mp ht₀').2).1⟩
  have hFin := hCompare t₀ ⟨ht₀, (lt_min_iff.mp ht₀').1⟩ capA capV
  obtain ⟨nominal, hNominal, hFinNom, hInputsNom⟩ :=
    ((eventually_gt_atTop (1 : ℝ)).and (hFin.and hInputs)).exists
  let Rmax := (base : ℝ) * nominal
  have hRmax : 0 < Rmax := mul_pos (Nat.cast_pos.mpr (by omega)) (zero_lt_one.trans hNominal)
  refine ⟨t₀ ^ (1 / 4 : ℝ), hw, nominal, zero_lt_one.trans hNominal, ?_⟩
  filter_upwards [hu.eventually hFinNom, hInputsNom, hZ, hK.eventually_gt_atTop Rmax,
    hβ.eventually_gt_atTop (2 * (t₀ * Rmax ^ 2)), eventually_confinementRange_densityDilation_le v ρ hρ hρZero]
    with i hi hIn hZi hKi hβi hRange
  have hMapBox : Tendsto (scaledBox (hρ i)) (thermodynamic (ρ i)) sideFilter :=
    tendsto_comap_iff.2 ((tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i)))
  have hFinBox := hMapBox.eventually hi
  have hDensity := ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually
    (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hFinBox, hIn, hZi, hDensity, eventually_particles_pos (hρ i)] with box hb hStatBox hZBox hDensityBox hN
  let b := scaledBox (hρ i) box
  intro mesh
  obtain ⟨J, hJ, hm, hRound, _, hPeriod⟩ := mesh.exists_subperiodRouteDepths
    (show 0 < base by omega) hCoarse (zero_lt_one.trans hNominal) hKi
  let R := torusMeshWidth b.side mesh.siteCount
  let r := t₀ * R ^ 2
  let l := (τ i).val⁻¹ / 2 - r
  have hR : 0 < R := (zero_lt_one.trans hNominal).trans_le hRound.1
  have hr : 0 < r := mul_pos ht₀ (pow_pos hR _)
  have hrMax : r ≤ t₀ * Rmax ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hRound.2.le 2) ht₀.le
  have hl : 0 < l := by dsimp only [l]; linarith only [hβi, hrMax]
  have hClock : l + r = (τ i).val⁻¹ / 2 := sub_add_cancel _ _
  have hStatMesh := hStatBox mesh hr
  have hTerminal := hb (f i) (τ i) l hr hl hClock hZBox hN hDensityBox.le hRange mesh.coarseLevel J
    hPeriod hζ hζb (by rw [← hm]; exact hRound) (by rw [← hm]; rfl) (by rw [← hm, ← hJ]; exact hStatMesh)
  obtain ⟨n, hn, hBound⟩ := hTerminal
  rw [← hm] at hBound
  have hCoeff : idealFraction 1 (τ i) - tolerance ≤ (1 - 28 * ε) / (1 + d) := by
    apply (sub_le_sub_right (idealFraction_le_one zero_le_one (τ i)) _).trans
    apply (le_div_iff₀ (by positivity : 0 < 1 + d)).2
    dsimp only [d]
    nlinarith only [hεBound, hTolerance, sq_nonneg tolerance]
  refine ⟨n, hn, fun x y hxy k l ↦ ?_⟩
  exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hCoeff) le_rfl).trans (hBound x y hxy k l)

/-- The cold endpoint comparison on the original coarse scale. -/
theorem eventually_openCycleEndpointAverage_ge_of_coldSubperiodStatistics
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ atTop (𝓝[>] 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ a : ℝ} (hζ : 0 ≤ ζ) (hζb : (base : ℝ) ^ ζ = 2) (ha : 0 < a)
    (hStatistics : BelowCriticalColdSubperiodStatistics v ρ T hρ base ζ a) :
    ∀ ε > 0, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
      ENNReal.ofReal (ρ i * (idealFraction (ρ i) (T i) - ε)) ≤ openCycleEndpointAverage b v (T i) :=
  eventually_openCycleEndpointAverage_ge_of_coldSubperiodStatistics_atScale v ρ T hρ hρ₀ hCold
    hBase hContract hζ hζb ha le_rfl hStatistics

end
end BoseEinstein
