import BoseEinstein.SelectedInteractionLowerExchangeComparison
import BoseEinstein.SelectedQuarterFillingExcessLimit
import BoseEinstein.WarmSelectedQuarterAuxiliaryTrials

/-! The actual selected active coarse filling for both subcritical regimes. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness
open scoped Topology
open private tendsto_volumeThenDilute_fst from BoseEinstein.CanonicalTerminalShortCycleThermodynamic

noncomputable section

private theorem eventually_of_comap_selected {I : Type} {l : Filter I} {S : Set I} (hS : S ∈ l)
    {P : I → Prop} (h : ∀ᶠ a : S in comap (Subtype.val : S → I) l, P a.val) :
    ∀ᶠ a in l, P a := by
  have hMap : map (Subtype.val : S → I) (comap (Subtype.val : S → I) l) = l := by
    rw [map_comap_setCoe_val, inf_eq_left.mpr (le_principal_iff.mpr hS)]
  exact hMap ▸ h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- The original active quarter-field law fills the selected large boxes.
The coarse factor is chosen before the gain and all ordered limits. -/
theorem exists_eventually_selectedQuarterActiveCoarseFilling
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hTemp : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ δ D : ℝ} (hζ : ζ < 1) (hδ : 0 < δ)
    (hGap : θ ^ (3 / 2 : ℝ) + δ < 1) (hD : 0 ≤ D)
    (hExchange : EventuallyNativeCoarseExchange D v ρ T hρ) :
    ∃ coarseMin : ℕ, 0 < coarseMin ∧ ∀ coarseFactor ≥ coarseMin, ∀ {gain : ℝ}, gain ∈ Icc 0 1 →
      EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
        (WarmSelectedQuarterActiveCoarseFilling (4 * (coarseFactor : ℝ))
          (4 * ((coarseFactor * base : ℕ) : ℝ)) gain δ (θ ^ (3 / 2 : ℝ))) := by
  let F := volumeThenDilute (atTop : Filter ℕ) ρ
  let b₀ := θ ^ (3 / 2 : ℝ)
  let δ' := (δ + (1 - b₀)) / 2
  have hδ' : 0 < δ' := by dsimp only [δ', b₀]; linarith only [hδ, hGap]
  have hδlt : δ < δ' := by dsimp only [δ', b₀]; linarith only [hGap]
  have hGap' : b₀ + δ' < 1 := by dsimp only [δ', b₀]; linarith only [hGap]
  obtain ⟨Dcoarse, hDcoarse, hCoarse⟩ := exists_eventually_subcriticalCanonicalExchangeCoarseUpper
    v ρ T hρ hρ₀ hθ hTemp hD hExchange
  obtain ⟨β₀, hβ₀, hPhysical⟩ := exists_eventually_selectedQuarterPhysicalSupport v ρ T hρ hρ₀ hθ hTemp
  let rangeFactor : ℝ := max 1 (confinementRange v / v.scatteringLength)
  have hRangeFactor : 1 ≤ rangeFactor := le_max_left _ _
  have hRangePos : 0 < rangeFactor := zero_lt_one.trans_le hRangeFactor
  obtain ⟨kCap, hkCap, hFinite⟩ := exists_selectedInteractionLowerExchangeComparison
    (A := 2) (by norm_num) hRangeFactor
  let D' := 2752 * Dcoarse
  let B := 1134 * D' + 378 * 2
  let cCap := 28 * D' + 2
  let dCap := 108 * Real.pi * 2 * rangeFactor ^ 3
  let κ := rescaledKineticCoefficient
  have hκ := rescaledKineticCoefficient_pos
  have hD' : 0 ≤ D' := mul_nonneg (by norm_num) hDcoarse
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hcCap : 0 ≤ cCap := by dsimp only [cCap]; positivity
  have hdCap : 0 ≤ dCap := by dsimp only [dCap]; positivity
  obtain ⟨coarseMin, hMin⟩ := exists_nat_gt (max 1 (max (kCap * B / (δ' / 4) ^ 2) (B / (δ' / 4))))
  have hMinPos : 0 < coarseMin := Nat.cast_pos.mp ((zero_le_one.trans (le_max_left _ _)).trans_lt hMin)
  refine ⟨coarseMin, hMinPos, fun coarseFactor hFactor gain hGain ↦ ?_⟩
  let A := 4 * (coarseFactor : ℝ)
  let R := 4 * ((coarseFactor * base : ℕ) : ℝ)
  have hFactor' : 0 < coarseFactor := hMinPos.trans_le hFactor
  have hA : 1 ≤ A := by
    have h : (1 : ℝ) ≤ (coarseFactor : ℝ) := by exact_mod_cast hFactor'
    dsimp only [A]
    linarith only [h]
  have hR : 1 ≤ R := by
    have h : (1 : ℝ) ≤ ((coarseFactor * base : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hFactor' hBase
    dsimp only [R]
    linarith only [h]
  have hFactorLe : (coarseFactor : ℝ) ≤ A := by
    dsimp only [A]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)
  have hBoundCost : kCap * (B / A) < (δ' / 4) ^ 2 := by
    have h := (le_max_left (kCap * B / (δ' / 4) ^ 2) _).trans_lt
      ((le_max_right 1 _).trans_lt (hMin.trans_le (Nat.cast_le.mpr hFactor)))
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ (zero_lt_one.trans_le hA)).mpr
      (by have h' := (div_lt_iff₀ (sq_pos_of_pos (by positivity : 0 < δ' / 4))).mp (h.trans_le hFactorLe)
          simpa only [mul_comm] using h')
  have hBoundShell : B / A < δ' / 4 := by
    have h := (le_max_right (kCap * B / (δ' / 4) ^ 2) _).trans_lt
      ((le_max_right 1 _).trans_lt (hMin.trans_le (Nat.cast_le.mpr hFactor)))
    exact (div_lt_iff₀ (zero_lt_one.trans_le hA)).mpr
      (by have h' := (div_lt_iff₀ (by positivity : 0 < δ' / 4)).mp (h.trans_le hFactorLe)
          simpa only [mul_comm] using h')
  apply eventually_warmSelectedQuarterActiveCoarseFilling_of_testFilters
  intro nominal hNom I l _ index hIndex s
  let i₀ (i : I) := (index i).1
  let b (i : I) := scaledBox (hρ (i₀ i)) (index i).2
  let w (i : I) := v.densityDilation (hρ (i₀ i))
  let τ (i : I) := densityDilationTemperature (hρ (i₀ i)) (T (i₀ i))
  let u (i : I) := (w i).scatteringLength
  let K (i : I) := densityDilationHealingLength v (hρ (i₀ i))
  let μ (i : I) := 108 / κ * u i
  let β (i : I) := (τ i).val⁻¹ / κ
  let hβ (i : I) : 0 < β i := div_pos (inv_pos.mpr (τ i).property) hκ
  let thermal (i : I) := zetaThreeHalves * β i ^ (-(3 / 2 : ℝ))
  let slope (i : I) := κ * deriv (canonicalBulkFreeEnergy (w i) (τ i)) 1
  let H (i : I) := (s i).height
  let sites (i : I) := (s i).coarse.card
  let coarseCount (i : I) := (s i).count
  let excess (i : I) := κ * (s i).excess
  let shell (i : I) := B * ((sites i : ℝ) * (H i).val ^ 2 * K i) + D' * ((s i).excess / u i)
  have hIndex' := (tendsto_volumeThenDilute_fst atTop ρ).comp hIndex
  obtain ⟨hu, hK, hThermal', hRegime', hRange, hScale⟩ :=
    selectedFilling_filterRegime index v ρ T hρ hρ₀ hθ hTemp hIndex
  have hβEq (i : I) : β i = scaledInverseTemperature (ρ (i₀ i)) (T (i₀ i)) :=
    densityDilationTemperature_physicalInverse _ (hρ (i₀ i)) _
  have hRegime : (∃ βlim : ℝ, 0 < βlim ∧ Tendsto β l (𝓝 βlim)) ∨ Tendsto β l atTop := by
    rw [show β = (fun i ↦ scaledInverseTemperature (ρ (i₀ i)) (T (i₀ i))) from funext hβEq]
    exact hRegime'
  have hThermal : Tendsto thermal l (𝓝 b₀) := by
    simpa only [thermal, hβEq] using hThermal'
  have hPhys := hIndex.eventually hPhysical
  have hCoarseF : ∀ᶠ a in F,
      CanonicalExchangeCoarseUpper Dcoarse (scaledBox (hρ a.1) a.2) (v.densityDilation (hρ a.1))
        (densityDilationTemperature (hρ a.1) (T a.1)) (densityDilationHealingLength v (hρ a.1))
        (108 / κ * (v.densityDilation (hρ a.1)).scatteringLength) := (eventually_volumeThenDilute ρ).2 hCoarse
  have hCoarse' := hIndex.eventually hCoarseF
  obtain ⟨hExcess, hBudget⟩ := selectedQuarterFillingTest_excessLimit hBase hNom hζ hGain
    b w τ K μ slope hK s hPhys
  have hExcess' : Tendsto (fun i ↦ excess i / ((sites i : ℝ) * K i)) l (𝓝 0) := by
    simpa only [excess, sites, mul_div_assoc, mul_zero] using hExcess.const_mul κ
  have hHeight : ∀ᶠ i in l, K i ≤ (H i).val := by
    filter_upwards [hPhys] with i hi
    exact (by linarith only [hi.healing] : K i ≤ 4 * K i).trans (s i).coarseLo
  have hβLo : ∀ᶠ i in l, β₀ ≤ β i := hPhys.mono fun _ hi ↦ hi.beta
  obtain ⟨S, hS, trial, err, hErr, hTrialDensity, hTrialData⟩ :=
    exists_selectedQuarterAuxiliaryTrials_of_filter index v ρ T hρ hρ₀ hθ hTemp hIndex H hHeight hβ₀ hβLo
  let lS := comap (Subtype.val : S → I) l
  have hValS : Tendsto (Subtype.val : S → I) lS l := tendsto_comap
  let X (i : S) := SelectedLowerExchangeComparison (hβ i.val) (trial i) (sites i.val)
    (u i.val) (slope i.val) (excess i.val) (shell i.val) (coarseCount i.val) cCap kCap dCap
  have hSelecting : ∀ᶠ i : S in lS, Nonempty (X i) := by
    have hUSmall := hu.eventually_le_const (show 0 < 1 / (24 * rangeFactor) by positivity)
    filter_upwards [hValS.eventually hPhys, hValS.eventually hHeight, hValS.eventually hCoarse',
      hValS.eventually hBudget, hValS.eventually hUSmall,
      hTrialDensity.eventually_le_const (show (1 : ℝ) < 2 by norm_num)]
      with i hi hHi hCi hEi hUi hDi
    let a := i.val
    have hRange' : confinementRange (w a) ≤ rangeFactor * u a := by
      rw [hRange a]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (w a).scatteringLength_pos.le
    have hSmall : 3 * (rangeFactor * u a) ≤ K a / 8 := by
      have h := (le_div_iff₀ (show 0 < 24 * rangeFactor by positivity)).mp hUi
      linarith only [h, hi.healing, show u a * (24 * rangeFactor) = 24 * (rangeFactor * u a) by ring]
    obtain ⟨U, hExact, hRead⟩ := (s a).exists_originalInput hGain.1 hi.partition
    have hU₀ : 0 ≤ U.canonicalExchangeExcess (τ a) (μ a) := hExact.symm ▸ hEi.1
    have hU₁ : U.canonicalExchangeExcess (τ a) (μ a) ≤ (sites a : ℝ) * K a := hExact.symm ▸ hEi.2
    obtain ⟨hStat, hEnergy, _, _, hSq⟩ := hTrialData i
    have h := hFinite (w a) (τ a) hCi hDcoarse (zero_lt_one.trans_le hi.healing) hi.side
      (s a).p_pos (s a).coarse (s a).nonempty hHi hRange' (hScale a) hi.dilute_le_beta hSmall hi.chemical hi.support
      (s a).sector U hU₀ hU₁ (trial i) hStat hEnergy hSq hDi
    change Nonempty (SelectedLowerExchangeComparison (hβ a) (trial i) (sites a) (u a) (slope a)
      (κ * U.canonicalExchangeExcess (τ a) (μ a))
      (B * ((sites a : ℝ) * (H a).val ^ 2 * K a) + D' * (U.canonicalExchangeExcess (τ a) (μ a) / u a))
      (∫ X, (localNumber (exchangeCoarseMeshRegion (b a).side (s a).coarse) X : ℝ) ∂U.exchangePositionMeasure)
      cCap kCap dCap) at h
    rw [hExact, hRead] at h
    exact h
  let G : Set S := {i | Nonempty (X i)}
  have hG : G ∈ lS := hSelecting
  let lG := comap (Subtype.val : G → S) lS
  have hValG : Tendsto (Subtype.val : G → S) lG lS := tendsto_comap
  let g (z : G) : I := z.val.val
  have hg : Tendsto g lG l := hValS.comp hValG
  have hgρ : Tendsto (fun z : G ↦ ρ (i₀ (g z))) lG (𝓝 0) := (hρ₀.comp hIndex').comp hg
  have hUeq (i : I) : u i = ρ (i₀ i) ^ (1 / 3 : ℝ) * v.scatteringLength :=
    Interaction.scatteringLength_densityDilation v (hρ (i₀ i))
  have hRegimeG : (∃ βlim : ℝ, 0 < βlim ∧ Tendsto (β ∘ g) lG (𝓝 βlim)) ∨ Tendsto (β ∘ g) lG atTop := by
    rcases hRegime with ⟨βlim, hLim, hReg⟩ | hReg
    · exact Or.inl ⟨βlim, hLim, hReg.comp hg⟩
    · exact Or.inr (hReg.comp hg)
  have hSlope : Tendsto (fun i ↦ slope i / u i - 2 * (1 + thermal i)) l (𝓝 0) := by
    have h := (selectedQuarter_bulkSlopeLimit v ρ T hρ hρ₀ hθ hTemp).comp hIndex'
    refine h.congr (fun i ↦ ?_)
    change slope i / u i - 2 * (1 + zetaThreeHalves *
      scaledInverseTemperature (ρ (i₀ i)) (T (i₀ i)) ^ (-(3 / 2 : ℝ))) = _
    rw [← hβEq]
  have hThermalGood : ∀ᶠ i in l, thermal i + δ' ≤ 1 :=
    ((hThermal.add_const δ').eventually_lt_const hGap').mono fun _ hi ↦ hi.le
  have hFill := eventually_selectedLowerExchange_fills (l := lG) v
    (fun z ↦ ρ (i₀ (g z))) (fun z ↦ hρ (i₀ (g z))) hgρ
    (H ∘ g) (sites ∘ g) (K ∘ g) (β ∘ g) (fun z ↦ hβ (g z)) (hK.comp hg) hRegimeG
    (slope ∘ g) (excess ∘ g) (shell ∘ g) (coarseCount ∘ g) (err ∘ Subtype.val)
    hA hR hB (div_nonneg hD' hκ.le) hβ₀ hkCap hdCap hcCap (by norm_num : (0 : ℝ) ≤ 5) hδ'
    hBoundCost hBoundShell (fun z ↦ trial z.val)
  have hOutput (z : G) :
      SelectedLowerExchangeComparison (hβ (g z)) (trial z.val) (sites (g z))
        (ρ (i₀ (g z)) ^ (1 / 3 : ℝ) * v.scatteringLength) (slope (g z)) (excess (g z))
        (shell (g z)) (coarseCount (g z)) cCap kCap dCap := by
    rw [← hUeq]
    exact Classical.choice z.property
  have hScales : ∀ᶠ z in lG, 0 < sites (g z) ∧ β₀ ≤ β (g z) ∧
      A * K (g z) ≤ (H (g z)).val ∧ (H (g z)).val ≤ R * K (g z) ∧ u (g z) * K (g z) ^ 2 = 1 :=
    (hg.eventually hPhys).mono fun z hi ↦
      ⟨(s (g z)).nonempty.card_pos, hi.beta, (s (g z)).selectedLo, (s (g z)).coarseHi, hScale (g z)⟩
  have hBounds : ∀ᶠ z in lG, 0 ≤ excess (g z) ∧ slope (g z) ≤ 5 * u (g z) ∧
      shell (g z) ≤ B * ((sites (g z) : ℝ) * (H (g z)).val ^ 2 * K (g z)) +
        (D' / κ) * (excess (g z) / u (g z)) := by
    filter_upwards [hg.eventually hPhys, hg.eventually hBudget] with z hz hBudgetZ
    refine ⟨mul_nonneg hκ.le hBudgetZ.1, (le_abs_self _).trans hz.slope_bound, ?_⟩
    apply le_of_eq
    have he : D' * ((s (g z)).excess / u (g z)) =
        (D' / κ) * ((κ * (s (g z)).excess) / u (g z)) := by
      have hκ' : κ ≠ 0 := hκ.ne'
      field_simp [hκ']
    exact congrArg (_ + ·) he
  have hFree := Eventually.of_forall (f := lG) (fun z : G ↦ (hTrialData z.val).2.2.2.1)
  have hResult := hFill hOutput
    (by simpa only [← hUeq, Function.comp_apply] using hScales)
    (by simpa only [← hUeq, Function.comp_apply] using hBounds)
    (hg.eventually hThermalGood)
    (hExcess'.comp hg)
    (by
      have hh := hSlope.comp hg
      change Tendsto (fun z : G ↦ slope (g z) / u (g z) - 2 * (1 + thermal (g z))) lG (𝓝 0) at hh
      simpa only [← hUeq, Function.comp_apply] using hh)
    (hTrialDensity.comp hValG) (hErr.comp hValG)
    (by simpa only [← hUeq, Function.comp_apply] using hFree)
  have hFloor : ∀ᶠ i in l, b₀ + δ / 2 ≤ thermal i + δ' / 2 := by
    have h := (hThermal.add_const (δ' / 2)).eventually_const_lt
      (show b₀ + δ / 2 < b₀ + δ' / 2 by linarith only [hδlt])
    exact h.mono fun _ hx ↦ hx.le
  apply eventually_of_comap_selected hS
  apply eventually_of_comap_selected hG
  filter_upwards [hResult, hg.eventually hFloor] with z hz hF
  apply ((s (g z)).fills_iff _).mpr
  have hVolume : 0 ≤ (sites (g z) : ℝ) * (H (g z)).val ^ 3 :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (H (g z)).property.le _)
  exact (mul_le_mul_of_nonneg_right hF hVolume).trans hz

end
end BoseEinstein
