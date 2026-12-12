import BoseEinstein.WarmQuarterOrderedLongOccupationTail
import BoseEinstein.WarmQuarterWholePeriodWideCaps
import BoseEinstein.WarmQuarterThermalPhysicalBath

/-! The thermal bath bound on the actual rounded quarter field. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness OAI.HardSphere
open scoped ENNReal Topology

noncomputable section

/-- A separated reference layout and coarse mass for the actual quarter
field. Each reference has the same number of associated fine probes. -/
def WarmRoundedQuarterCoarseBathInputs (gain mass energy reach : ℝ)
    (b : Box) (v : Interaction) (τ : Temperature) (K μ : ℝ)
    {m : ℕ} (S : Finset (Child m)) : Prop :=
  ∃ grid refs fiber : ℕ, 0 < grid ∧
    K ≤ torusMeshWidth b.side grid ∧ torusMeshWidth b.side grid ≤ 2 * K ∧
    ∃ reference : Fin refs → Torus b.side, ∃ e : Fin fiber × Fin refs ≃ S,
      (Pairwise fun i j ↦ 2 * torusMeshWidth b.side grid <
        torusDistance b.side (reference i) (reference j)) ∧
      (∀ q i, torusDistance b.side (reference i) (torusMeshCenter b.side (e (q, i)).val) ≤
        reach * K - torusMeshWidth b.side m / 4) ∧
      gain * b.density * (S.card : ℝ) * torusMeshWidth b.side m / 64 +
        τ.val * Real.exp (-1) ≤ energy * (refs : ℝ) * K ∧
      WarmQuarterCoarseMass b v τ S gain μ v.scatteringLength mass grid

private theorem warmQuarter_nativeFineCap (b : Box) (v : Interaction) (τ : Temperature)
    (hZ : 0 < interactionPartitionFunction b v τ) {m : ℕ} (S : Finset (Child m))
    {gain μ distance A : ℝ} :
    WarmQuarterWideDensityCaps b v τ S gain μ distance
      (fun i : S ↦ torusMeshCenter b.side i.val) A →
    match v, hZ with
    | .bounded a, _ => BoundedQuarterWideDensityCaps b a τ S gain μ distance
        (fun i : S ↦ torusMeshCenter b.side i.val) A
    | .hardSphere a, _ => SparseProbeQuarterWideDensityCaps b a τ S gain μ distance
        (fun i : S ↦ torusMeshCenter b.side i.val) A := by
  cases v <;> exact id

set_option maxHeartbeats 2800000 in
/-- The exact tilted thermal bath contact costs at most a fixed constant times
the scattering length for every short cycle below a fixed cutoff. -/
theorem exists_eventually_roundedWarmQuarterLinearBath_of_coarse
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) (ζ : ℝ) {gain mass energy reach : ℝ}
    (hGain : 0 ≤ gain) (hMass : 0 ≤ mass) (hEnergy : 0 ≤ energy)
    (hCoarse : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (WarmRoundedQuarterCoarseBathInputs gain mass energy reach)) (P : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ μ _ S ↦ WarmRoundedQuarterWeightedBathBudget gain
        (A * w.scatteringLength) P b w τ μ S) := by
  let τ (i : ℕ) := densityDilationTemperature (hρ i) (T i)
  let w (i : ℕ) := v.densityDilation (hρ i)
  let u (i : ℕ) := (w i).scatteringLength
  let K (i : ℕ) := densityDilationHealingLength v (hρ i)
  let M := 108 / rescaledKineticCoefficient
  let R := confinementRange v / v.scatteringLength
  let β := (idealTemperature 1 * θ)⁻¹
  let β₀ := β / 2
  let βMax := 2 * β
  have hM : 0 ≤ M := div_nonneg (by norm_num) rescaledKineticCoefficient_pos.le
  have hR : 0 ≤ R := div_nonneg (confinementRange_pos v).le v.scatteringLength_pos.le
  have hβ : 0 < β := inv_pos.mpr (mul_pos (idealTemperature_pos one_pos) hθ)
  have hβ₀ : 0 < β₀ := half_pos hβ
  have hβMax : 0 ≤ βMax := by positivity
  obtain ⟨hNative, _⟩ := tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm
  have hLo : ∀ᶠ i in atTop, β₀ ≤ (τ i).val⁻¹ :=
    (hNative.eventually_const_lt (half_lt_self hβ)).mono fun _ h ↦ h.le
  have hHi : ∀ᶠ i in atTop, (τ i).val⁻¹ ≤ βMax :=
    (hNative.eventually_lt_const (show β < βMax by dsimp only [βMax]; linarith only [hβ])).mono fun _ h ↦ h.le
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [u, w, Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const v.scatteringLength
  have huSmall : ∀ᶠ i in atTop, u i ≤ 1 ∧ u i ^ 2 ≤ β₀ / 8 := by
    have hSq := hu.pow 2
    rw [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hSq
    filter_upwards [hu.eventually_lt_const zero_lt_one, hSq.eventually_lt_const (by positivity : 0 < β₀ / 8)]
      with i h₁ h₂
    exact ⟨h₁.le, h₂.le⟩
  have hRange (i : ℕ) : confinementRange (w i) ≤ u i * R := by
    change confinementRange (v.densityDilation (hρ i)) ≤
      (v.densityDilation (hρ i)).scatteringLength * (confinementRange v / v.scatteringLength)
    rw [confinementRange_densityDilation, Interaction.densityDilation,
      Interaction.scatteringLength_canonicalKineticDilation]
    field_simp [v.scatteringLength_pos.ne']
    exact le_rfl
  have hHealing := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  have hFree := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  obtain ⟨A, hA, hCap⟩ := exists_warmQuarter_commonTranslateWideCap M reach hβ₀ hMass hEnergy
  obtain ⟨C, hC, hLoss⟩ := exists_warmQuarterThermalWeightedBathLoss_le hβ₀ hM hR hA
  refine ⟨C * ((P : ℝ) * βMax), by positivity, ?_⟩
  unfold EventuallyColdRoundedWitnesses at hCoarse ⊢
  filter_upwards [hCoarse] with nominal hNominal
  filter_upwards [hNominal, hLo, hHi, huSmall, hHealing.eventually_ge_atTop (1 : ℝ),
    hHealing.eventually_ge_atTop (Real.sqrt βMax), hPart, hFree]
    with i hiCoarse hiLo hiHi hiSmall hiHealing hiβHealing hiPart hiFree
  have hSide := (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  filter_upwards [hiCoarse, hiPart, hiFree,
    hSide.eventually_gt_atTop (4 * K i), hSide.eventually_ge_atTop (Real.sqrt (2 * β₀))]
    with box hbCoarse hbPart hbFree hbSide hbThermo
  intro b w' τ' K' μ mesh m r n L V hV hValid
  let S := subperiodWitnessSites V hValid
  have hm : 0 < m := mesh.siteCount_pos hBase
  have hu' : 0 < w'.scatteringLength := w'.scatteringLength_pos
  have huK : w'.scatteringLength * K' ^ 2 = 1 := by
    change w'.scatteringLength * (Real.sqrt w'.scatteringLength)⁻¹ ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt hu'.le, mul_inv_cancel₀ hu'.ne']
  have hμ : 0 ≤ μ := mul_nonneg hM hu'.le
  have hμK : μ * K' ^ 2 ≤ M := by
    change (M * w'.scatteringLength) * K' ^ 2 ≤ M
    rw [mul_assoc, huK, mul_one]
  have hμSmall : μ ≤ M := by
    change M * u i ≤ M
    exact mul_le_of_le_one_right hM hiSmall.1
  have hZ : 0 < interactionPartitionFunction b w' τ' := by
    simpa using (hbPart 0 (Nat.zero_le _)).1
  have hSupp (j : Fin (b.particles + 1)) :
      canonicalFreeEnergy b w' τ' - μ * ((b.particles : ℝ) - j.val) ≤
        canonicalFreeEnergy (b.withParticles j) w' τ' := by
    have hj : j.val ≤ b.particles := Nat.le_of_lt_succ j.isLt
    have h := hbFree (b.particles - j.val) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj, Nat.cast_sub hj] at h
  have hβK : τ'.val⁻¹ ≤ K' ^ 2 := hiHi.trans
    (by simpa only [Real.sq_sqrt hβMax] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hiβHealing 2)
  have hSideβ : 2 * β₀ ≤ b.side.val ^ 2 := by
    have hWidthβ : Real.sqrt (2 * β₀) ≤ b.side.val := hbThermo
    simpa only [Real.sq_sqrt (show 0 ≤ 2 * β₀ by positivity)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hWidthβ 2
  have hMicro : 4 * w'.scatteringLength ^ 2 ≤ τ'.val⁻¹ / 2 := by
    change 4 * u i ^ 2 ≤ (τ i).val⁻¹ / 2
    linarith only [hiSmall.2, hiLo]
  have hMicro' : w'.scatteringLength ^ 2 ≤ β₀ / 4 := by
    change u i ^ 2 ≤ β₀ / 4
    linarith only [hiSmall.2, hβ₀]
  obtain ⟨grid, refs, fiber, hGrid, hWidth, hWidth', reference, e, hSep, hNear, hCost, hCoarse'⟩ :=
    hbCoarse mesh V hV hValid
  let : NeZero grid := ⟨hGrid.ne'⟩
  have hCost' : gain * b.density * (S.card : ℝ) * r / 64 + τ'.val * Real.exp (-1) ≤
      energy * (Fintype.card (Fin refs) : ℝ) * K' := by simpa only [Fintype.card_fin] using hCost
  have hCoarseCap := hCap b w' τ' hZ hm S hiHealing hiLo hβK hbSide hWidth hWidth'
    hu' huK hGain hμ hμK hSupp reference hSep hCost' hCoarse'
  have hFine := WarmQuarterWideDensityCaps.of_balancedRefinement b w' τ' S reference
    (fun i : S ↦ torusMeshCenter b.side i.val) e hNear
    (by linarith : reach * K' - r / 4 + r / 4 ≤ reach * K') hCoarseCap
  intro j _ k hk _
  have h := hLoss b w' τ' hZ hm S hGain hμSmall hiLo hSideβ hu' hMicro hMicro' (hRange i)
    (le_refl (r / 4)) (warmQuarter_nativeFineCap b w' τ' hZ S hFine) j k
  have hCast : ((k + 1 : ℕ) : ℝ) ≤ P := by exact_mod_cast Nat.succ_le_of_lt hk
  have hDuration : ((k + 1 : ℕ) : ℝ) * τ'.val⁻¹ ≤ (P : ℝ) * βMax :=
    mul_le_mul hCast hiHi (inv_nonneg.mpr τ'.property.le) (Nat.cast_nonneg _)
  have hFraction : 0 ≤ (S.card : ℝ) * (r / 4) ^ 3 / b.volume := by
    have hr : 0 ≤ r := div_nonneg b.side.property.le (Nat.cast_nonneg _)
    positivity [b.volume_pos]
  refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hFraction))
  simpa only [mul_assoc, mul_comm w'.scatteringLength, mul_left_comm w'.scatteringLength] using
    mul_le_mul_of_nonneg_left hDuration (mul_nonneg hC hu'.le)

/-- The physical coarse mass and retained long quota give a lower tail in
the original warm canonical law on the union of the closed quarter probes. -/
theorem exists_eventually_roundedWarmQuarterLongOccupationTail_of_coarseAndRetained
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ gain arm quota mass energy reach : ℝ} (hζ : ζ < 1)
    (hGain : 0 < gain) (hArm : 0 < arm) (hArmHi : arm ≤ 2) (hQuota : 0 < quota)
    (hMass : 0 ≤ mass) (hEnergy : 0 ≤ energy)
    (hCoarse : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (WarmRoundedQuarterCoarseBathInputs gain mass energy reach))
    (hRetained : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ μ _ S ↦ WarmRoundedQuarterLongSupply gain arm quota b w τ μ S)) :
    ∃ rate > 0, EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦ WarmRoundedQuarterLongOccupationTail arm (quota / 2) rate b w τ S) := by
  refine exists_eventually_roundedWarmQuarterLongOccupationTail_of_retainedAndLinearBath
    v ρ T hρ hρ₀ hθ hθ₁ hWarm hBase hζ hGain hArm hArmHi hQuota hRetained (fun P ↦ ?_)
  obtain ⟨A, _, hBath⟩ := exists_eventually_roundedWarmQuarterLinearBath_of_coarse v ρ T hρ hρ₀
    hθ hθ₁ hWarm hBase ζ hGain.le hMass hEnergy hCoarse P
  exact ⟨A, hBath⟩

end
end BoseEinstein
