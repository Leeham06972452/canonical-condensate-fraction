import BoseEinstein.CanonicalHusimiLowFieldKinetic
import BoseEinstein.LocalEquilibriumEntropyDefect

/-! # Warm low-field second moment from the ideal-reference entropy defect -/

namespace BoseEinstein

open MeasureTheory Filter Function Set
open scoped ENNReal Topology
open private thermalBose_nonneg thermalBose_antitone from BoseEinstein.ThermalCovarianceLimit
open private idealModeGap_pos_of_mass from BoseEinstein.LocalEquilibriumEntropyDefect
open private SectorSpectralTrial.asFockTrial_modeExpectation_eq_sector
  from BoseEinstein.CanonicalHusimiLowFieldKinetic
open private SectorSpectralTrial.modeProbability_mul_count_summable
  from BoseEinstein.CanonicalSelectedHusimiHighCovariance

noncomputable section

private def highModeIndicator (L : SideLength) (r : ℝ) (k : Mode) : ℝ :=
  if r < momentumNorm L k then 1 else 0

private theorem idealHighOccupation_summable (L : SideLength) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    Summable (fun k ↦ boseOccupation (idealModeGap L β m k)) := by
  have hPos : 0 < 1 - Real.exp (-(β * m)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hβ hm)))
  refine ((summable_massiveIdealModeWeight L hβ m).div_const (1 - Real.exp (-(β * m)))).of_nonneg_of_le
    (fun k ↦ thermalBose_nonneg (idealModeGap_nonneg L hβ.le hm.le k)) (fun k ↦ ?_)
  have hG := idealModeGap_pos_of_mass L hβ hm k
  have hM : β * m ≤ idealModeGap L β m k := by
    unfold idealModeGap
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _))) hβ.le
  have hA (a : ℝ) (ha : 0 < a) : boseOccupation a = Real.exp (-a) / (1 - Real.exp (-a)) := by
    unfold boseOccupation
    rw [Real.exp_neg]
    have he : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
    field_simp [Real.exp_ne_zero, (show Real.exp a - 1 ≠ 0 by linarith)]
  rw [hA _ hG]
  exact div_le_div_of_nonneg_left (Real.exp_nonneg _) hPos
    (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hM)) _)

private theorem highModeDensity_le_boxDensity_add_defect {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) {β m r a : ℝ} (hβ : 0 < β) (hm : 0 < m) (hr : 0 < r)
    (ha : 0 < a) (ha₁ : a < 1) (hE : Summable s.weightedSectorEnergy) :
    s.modeExpectation (highModeIndicator L r) / L.val ^ 3 ≤
      massiveIdealBoxDensity L ((1-a) * β) m +
      s.idealEntropyDefect (idealModeGap L β m) / (L.val ^ 3 * r ^ 2) /
        (a * β * rescaledKineticCoefficient) := by
  let g := idealModeGap L β m
  let g₀ := idealModeGap L ((1-a) * β) m
  let A := a * β * rescaledKineticCoefficient
  let d := A * r ^ 2
  let δ (k : Mode) := d * highModeIndicator L r k
  let g₁ (k : Mode) := g k - δ k
  have hA : 0 < A := mul_pos (mul_pos ha hβ) rescaledKineticCoefficient_pos
  have hd : 0 < d := mul_pos hA (sq_pos_of_pos hr)
  have hβ' : 0 < (1-a) * β := mul_pos (sub_pos.mpr ha₁) hβ
  have hδ (k : Mode) : 0 ≤ δ k := by
    unfold δ highModeIndicator
    split <;> positivity
  have hδd (k : Mode) : δ k ≤ d := by
    unfold δ highModeIndicator
    split <;> simp [hd.le]
  have h₀₁ (k : Mode) : g₀ k ≤ g₁ k := by
    have hρ : δ k ≤ A * momentumNorm L k ^ 2 := by
      unfold δ highModeIndicator
      split
      · rename_i hk
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hk.le _) hA.le
      · rw [mul_zero]
        exact mul_nonneg hA.le (sq_nonneg _)
    have hm' : 0 ≤ a * β * m := mul_nonneg (mul_nonneg ha.le hβ.le) hm.le
    dsimp only [g₀, g₁, g, idealModeGap] at *
    unfold A at hρ
    linarith only [hρ, hm']
  have hG₀ (k : Mode) : 0 < g₀ k := idealModeGap_pos_of_mass L hβ' hm k
  have hG₁ (k : Mode) : 0 < g₁ k := (hG₀ k).trans_le (h₀₁ k)
  have h₁₂ (k : Mode) : g₁ k ≤ g k := sub_le_self _ (hδ k)
  have hS₀ : Summable (fun k ↦ Real.exp (-g₀ k)) := summable_massiveIdealModeWeight L hβ' m
  have hS₁ : Summable (fun k ↦ Real.exp (-g₁ k)) := hS₀.of_nonneg_of_le
    (fun _ ↦ Real.exp_nonneg _) (fun k ↦ Real.exp_le_exp.mpr (neg_le_neg (h₀₁ k)))
  have hS₂ : Summable (fun k ↦ Real.exp (-g k)) := hS₁.of_nonneg_of_le
    (fun _ ↦ Real.exp_nonneg _) (fun k ↦ Real.exp_le_exp.mpr (neg_le_neg (h₁₂ k)))
  have hLog := (summable_idealDispersionLogPartition hS₁).sub (summable_idealDispersionLogPartition hS₂)
  have hOcc := (idealHighOccupation_summable L hβ' hm).mul_left d
  have hDiff : idealDispersionLogPartition g₁ - idealDispersionLogPartition g ≤
      d * (massiveIdealBoxDensity L ((1-a) * β) m * L.val ^ 3) := by
    have hPoint (k : Mode) : idealLogWeight (g₁ k) - idealLogWeight (g k) ≤
        d * boseOccupation (g₀ k) := by
      refine ((idealLogWeight_gap_difference_bounds (hG₁ k) (h₁₂ k)).2.trans ?_)
      rw [show g k - g₁ k = δ k by dsimp only [g₁]; ring]
      exact (mul_le_mul_of_nonneg_right (hδd k) (thermalBose_nonneg (hG₁ k).le)).trans
        (mul_le_mul_of_nonneg_left (thermalBose_antitone (hG₀ k) (h₀₁ k)) hd.le)
    have h := hasSum_le hPoint hLog.hasSum hOcc.hasSum
    rw [(summable_idealDispersionLogPartition hS₁).tsum_sub (summable_idealDispersionLogPartition hS₂),
      tsum_mul_left] at h
    rwa [massiveIdealBoxDensity, div_mul_cancel₀ _ (pow_ne_zero _ L.property.ne')]
  have hGaff (k : Mode) : g k ≤ (β * rescaledKineticCoefficient) * momentumNorm L k ^ 2 + β * m := by
    unfold g idealModeGap
    linarith only [show β * (rescaledKineticCoefficient * momentumNorm L k ^ 2 + m) =
      (β * rescaledKineticCoefficient) * momentumNorm L k ^ 2 + β * m by ring]
  have hRemove := (s.expectedRemovedGap_le_defect ⟨β⁻¹, inv_pos.mpr hβ⟩ hE g δ hδ hG₁ hS₁ hGaff).2
  change s.modeExpectation δ ≤ s.idealEntropyDefect g + _ at hRemove
  rw [show s.modeExpectation δ = d * s.modeExpectation (highModeIndicator L r) from s.modeExpectation_const_mul _ _]
    at hRemove
  have hCount := hRemove.trans (add_le_add le_rfl hDiff)
  have h := div_le_div_of_nonneg_right hCount (mul_nonneg hd.le (pow_nonneg L.property.le 3))
  convert h using 1 <;>
    (dsimp only [d, A, g]; field_simp [L.property.ne', hr.ne', ha.ne', hβ.ne',
      rescaledKineticCoefficient_pos.ne'])
  ring

variable {b : Box} {v : Interaction}

private theorem lowModeCount_add_high (n : Occupation b.particles) (r : ℝ) :
    (∑ j ∈ weylLowModes b.side r, (n.counts j : ℝ)) +
      occupationGapEnergy (highModeIndicator b.side r) n.counts = b.particles := by
  classical
  let S := n.counts.support
  let T := weylLowModes b.side r
  change (∑ j ∈ T, (n.counts j : ℝ)) + ∑ j ∈ S, (n.counts j : ℝ) * highModeIndicator b.side r j = _
  have hT (j : Mode) : r < momentumNorm b.side j ↔ j ∉ T :=
    not_le.symm.trans ((mem_weylLowModes b.side r j).not.symm)
  have hEq (j : Mode) : (n.counts j : ℝ) * highModeIndicator b.side r j =
        if j ∉ T then (n.counts j : ℝ) else 0 := by
    unfold highModeIndicator
    by_cases hj : j ∈ T
    · have hn : ¬r < momentumNorm b.side j := fun h ↦ ((hT j).mp h) hj
      simp [hj, hn]
    · simp [hj, (hT j).mpr hj]
  simp_rw [hEq]
  rw [← Finset.sum_filter]
  have hLow : (∑ j ∈ T, (n.counts j : ℝ)) = ∑ j ∈ S.filter (· ∈ T), (n.counts j : ℝ) := by
    symm
    apply Finset.sum_subset (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    intro j hj hnot
    have hS : j ∉ S := fun hh ↦ hnot (Finset.mem_filter.mpr ⟨hh, hj⟩)
    rw [Finsupp.notMem_support_iff.mp hS, Nat.cast_zero]
  rw [hLow, Finset.sum_filter_add_sum_filter_not]
  exact_mod_cast n.total

/-- The low field loses at most the high-mode occupation density. -/
theorem SectorSpectralTrial.density_sub_husimiLowField_norm_sq_le_highModeDensity
    (s : SectorSpectralTrial b v) (hs : s.selectedHusimiWaveStationary) (r : ℝ) (T : Finset Mode) :
    b.density - (∫ z : ℂ, ‖z‖ ^ 2 ∂s.husimiLowFieldMeasure (weylLowModes b.side r) T) ≤
      s.asFockTrial.modeExpectation (highModeIndicator b.side r) / b.volume := by
  classical
  let S := weylLowModes b.side r
  let F (k : Occupation b.particles) := s.modeProbability k * ∑ j ∈ S, (k.counts j : ℝ)
  let H (k : Occupation b.particles) := s.modeProbability k * occupationGapEnergy (highModeIndicator b.side r) k.counts
  have hF : Summable F := by
    simp_rw [F, Finset.mul_sum]
    exact summable_sum fun j _ ↦ SectorSpectralTrial.modeProbability_mul_count_summable s j
  have hH : Summable H := by
    have hBound := s.modeProbability_hasSum.summable.mul_right (b.particles : ℝ)
    refine hBound.of_nonneg_of_le ?_ (fun k ↦ mul_le_mul_of_nonneg_left ?_ (s.modeProbability_nonneg k))
    · intro k
      exact mul_nonneg (s.modeProbability_nonneg k) (occupationGapEnergy_nonneg (fun j ↦ by
        unfold highModeIndicator
        split <;> norm_num) _)
    · have h := lowModeCount_add_high k r
      exact (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg (k.counts j))).trans_eq h
  have hSum := ((hF.hasSum.add hH.hasSum).congr_fun (fun k : Occupation b.particles ↦ by
    rw [show F k + H k = s.modeProbability k * (b.particles : ℝ) by
      dsimp only [F, H]
      rw [← mul_add, lowModeCount_add_high k r]]
    )).unique (by simpa only [one_mul] using s.modeProbability_hasSum.mul_right (b.particles : ℝ))
  have hDivide := congrArg (fun y : ℝ ↦ y / b.volume) hSum
  rw [add_div] at hDivide
  change (b.particles : ℝ) / b.volume - (∫ z : ℂ, ‖z‖ ^ 2 ∂s.husimiLowFieldMeasure S T) ≤ _
  rw [s.integral_husimiLowField_norm_sq_eq hs, SectorSpectralTrial.asFockTrial_modeExpectation_eq_sector, add_div]
  linarith only [hDivide, div_nonneg (Nat.cast_nonneg (α := ℝ) S.card) b.volume_pos.le]

private theorem massiveIdealBoxDensity_le_warm_pressure (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) :
    massiveIdealBoxDensity L β m ≤
      zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) + (52 * (L.val ^ 3 * m)⁻¹) / β := by
  obtain ⟨C, _, hBulk⟩ := exists_massiveIdealContinuumDensity_mass_bound
  have hMass : massiveIdealContinuumDensity β m ≤ zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) :=
    sub_nonneg.mp (hBulk hβ hm).1
  refine (massiveIdealBoxDensity_bounds L hβ hm).2.trans (add_le_add hMass ?_)
  refine (mul_le_mul_of_nonneg_left (boseOccupation_le_inv_gap (mul_pos hβ hm))
    (div_nonneg (by norm_num) (pow_nonneg L.property.le _))).trans_eq ?_
  field_simp [L.property.ne', hβ.ne', hm.ne']

/-- The normalized entropy defect bounds the thermal occupation outside
the low block by the continuum ideal density. The low Husimi second
moment therefore eventually exceeds every strict lower approximation to
the excess density. -/
theorem eventually_lt_husimiLowField_norm_sq_of_warm_entropy
    {ι : Type*} {l : Filter ι} {b : ι → Box} {v : ι → Interaction}
    (s : ∀ i, SectorSpectralTrial (b i) (v i))
    (hStat : ∀ᶠ i in l, (s i).selectedHusimiWaveStationary)
    {β m r : ι → ℝ} {βlim ρ : ℝ} (hβlim : 0 < βlim) (hβ : Tendsto β l (𝓝 βlim))
    (hm : ∀ i, 0 < m i) (hr : ∀ i, 0 < r i)
    (hρ : Tendsto (fun i ↦ (b i).density) l (𝓝 ρ))
    (hMassVolume : Tendsto (fun i ↦ ((b i).volume * m i)⁻¹) l (𝓝 0))
    (hDef : Tendsto (fun i ↦ (ENNReal.ofReal ((s i).asFockTrial.idealEntropyDefect
      (idealModeGap (b i).side (β i) (m i)))).toReal / ((b i).volume * r i ^ 2)) l (𝓝 0))
    (T : ι → Finset Mode) {d : ℝ} (hd : d < ρ - zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ))) :
    ∀ᶠ i in l, d < ∫ z : ℂ, ‖z‖ ^ 2 ∂(s i).husimiLowFieldMeasure (weylLowModes (b i).side (r i)) (T i) := by
  let H (a : ℝ) := ρ - zetaThreeHalves * ((1-a) * βlim) ^ (-(3 / 2 : ℝ))
  have hH : Tendsto H (𝓝 0) (𝓝 (ρ - zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)))) := by
    have hT (a : ℝ) : Tendsto (fun a' : ℝ ↦ (1-a') * βlim) (𝓝 a) (𝓝 ((1-a) * βlim)) :=
      (continuous_const.sub continuous_id).mul continuous_const |>.continuousAt.tendsto
    have hR := (Real.continuousAt_rpow_const ((1-(0 : ℝ)) * βlim) (-(3 / 2 : ℝ))
      (Or.inl (by simpa only [sub_zero, one_mul] using hβlim.ne'))).tendsto.comp (hT 0)
    simpa only [H, sub_zero, one_mul, Function.comp_apply] using tendsto_const_nhds.sub (hR.const_mul zetaThreeHalves)
  have hA : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), d < H a :=
    ((tendsto_order.1 hH).1 d hd).filter_mono nhdsWithin_le_nhds
  have ha₀ : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  have ha₁ : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), a < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 from one_pos)).filter_mono nhdsWithin_le_nhds
  obtain ⟨a, ha, ha1, hDa⟩ := (ha₀.and (ha₁.and hA)).exists
  let β' (i : ι) := (1-a) * β i
  let A (i : ι) := a * β i * rescaledKineticCoefficient
  let D (i : ι) := (ENNReal.ofReal ((s i).asFockTrial.idealEntropyDefect
    (idealModeGap (b i).side (β i) (m i)))).toReal / ((b i).volume * r i ^ 2)
  let Θ (i : ι) := zetaThreeHalves * (β' i) ^ (-(3 / 2 : ℝ))
  let E (i : ι) := (52 * ((b i).volume * m i)⁻¹) / β' i
  have hβ'lim : 0 < (1-a) * βlim := mul_pos (sub_pos.mpr ha1) hβlim
  have hβ' : Tendsto β' l (𝓝 ((1-a) * βlim)) := hβ.const_mul (1-a)
  have hΘ : Tendsto Θ l (𝓝 (zetaThreeHalves * ((1-a) * βlim) ^ (-(3 / 2 : ℝ)))) :=
    ((Real.continuousAt_rpow_const _ _ (Or.inl hβ'lim.ne')).tendsto.comp hβ').const_mul _
  have hE : Tendsto E l (𝓝 0) := by
    simpa only [E, Pi.div_def, mul_zero, zero_div] using (hMassVolume.const_mul 52).div hβ' hβ'lim.ne'
  have hA' : Tendsto A l (𝓝 (a * βlim * rescaledKineticCoefficient)) :=
    (hβ.const_mul a).mul_const _
  have hAD : Tendsto (fun i ↦ D i / A i) l (𝓝 0) := by
    simpa only [Pi.div_def, zero_div] using (show Tendsto D l (𝓝 0) from hDef).div hA'
      (mul_pos (mul_pos ha hβlim) rescaledKineticCoefficient_pos).ne'
  have hTotal : Tendsto (fun i ↦ (b i).density - (Θ i + E i + D i / A i)) l (𝓝 (H a)) := by
    simpa only [H, add_zero] using hρ.sub ((hΘ.add hE).add hAD)
  filter_upwards [hStat, (tendsto_order.1 hβ).1 0 hβlim, (tendsto_order.1 hTotal).1 d hDa]
    with i hiStat hiβ hiTotal
  have hiβ' : 0 < β' i := mul_pos (sub_pos.mpr ha1) hiβ
  have hiA : 0 < A i := mul_pos (mul_pos ha hiβ) rescaledKineticCoefficient_pos
  have hiIdeal := massiveIdealBoxDensity_le_warm_pressure (b i).side hiβ' (hm i)
  have hiReference := highModeDensity_le_boxDensity_add_defect (s i).asFockTrial hiβ (hm i) (hr i) ha ha1
    (s i).asFockTrial_weightedSectorEnergy_summable
  have hU : (s i).asFockTrial.idealEntropyDefect (idealModeGap (b i).side (β i) (m i)) /
        ((b i).volume * r i ^ 2) / A i ≤ D i / A i := by
    refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_
      (mul_nonneg (b i).volume_pos.le (sq_nonneg _))) hiA.le
    rw [ENNReal.toReal_ofReal']
    exact le_max_left _ _
  have hiCnt : (s i).asFockTrial.modeExpectation (highModeIndicator (b i).side (r i)) / (b i).volume ≤
      Θ i + E i + D i / A i := hiReference.trans (add_le_add hiIdeal hU)
  have hiLow := (s i).density_sub_husimiLowField_norm_sq_le_highModeDensity hiStat (r i) (T i)
  change d < (b i).density - (Θ i + E i + D i / A i) at hiTotal
  linarith only [hiLow, hiCnt, hiTotal]

/-- The warm second-moment lower bound in the vanishing-error form used
by the canonical phase-radius identification. -/
theorem exists_husimiLowField_norm_sq_lower_error_of_warm_entropy
    {ι : Type*} {l : Filter ι} {b : ι → Box} {v : ι → Interaction}
    (s : ∀ i, SectorSpectralTrial (b i) (v i))
    (hStat : ∀ᶠ i in l, (s i).selectedHusimiWaveStationary)
    {β m r : ι → ℝ} {βlim ρ : ℝ} (hβlim : 0 < βlim) (hβ : Tendsto β l (𝓝 βlim))
    (hm : ∀ i, 0 < m i) (hr : ∀ i, 0 < r i)
    (hρ : Tendsto (fun i ↦ (b i).density) l (𝓝 ρ))
    (hMassVolume : Tendsto (fun i ↦ ((b i).volume * m i)⁻¹) l (𝓝 0))
    (hDef : Tendsto (fun i ↦ (ENNReal.ofReal ((s i).asFockTrial.idealEntropyDefect
      (idealModeGap (b i).side (β i) (m i)))).toReal / ((b i).volume * r i ^ 2)) l (𝓝 0))
    (T : ι → Finset Mode) :
    let d := ρ - zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ))
    ∃ ε : ι → ℝ, Tendsto ε l (𝓝 0) ∧
      ∀ᶠ i in l, d - ε i ≤ ∫ z : ℂ, ‖z‖ ^ 2 ∂(s i).husimiLowFieldMeasure (weylLowModes (b i).side (r i)) (T i) := by
  intro d
  let F (i : ι) := ∫ z : ℂ, ‖z‖ ^ 2 ∂(s i).husimiLowFieldMeasure (weylLowModes (b i).side (r i)) (T i)
  let ε (i : ι) := max (d - F i) 0
  refine ⟨ε, tendsto_order.mpr ⟨?_, ?_⟩, ?_⟩
  · exact fun x hx ↦ Eventually.of_forall fun i ↦ hx.trans_le (le_max_right _ _)
  · intro x hx
    have hF := eventually_lt_husimiLowField_norm_sq_of_warm_entropy s hStat hβlim hβ hm hr
      hρ hMassVolume hDef T (show d - x < d by linarith)
    filter_upwards [hF] with i hi
    change d - x < F i at hi
    exact max_lt (by linarith) hx
  · exact Eventually.of_forall fun i ↦ by
      have h := le_max_left (d - F i) 0
      change d - ε i ≤ F i
      linarith

/-- The trial mass `u^(5/4)` has negligible zero-mode density on boxes
at least as large as the healing length. -/
theorem tendsto_inv_massVolume_of_healingLength {ι : Type*} {l : Filter ι}
    (L : ι → SideLength) {u : ι → ℝ} (hu : ∀ i, 0 < u i) (hu₀ : Tendsto u l (𝓝 0))
    (hL : ∀ᶠ i in l, (u i) ^ (-(1 / 2 : ℝ)) ≤ (L i).val) :
    Tendsto (fun i ↦ ((L i).val ^ 3 * (u i) ^ (5 / 4 : ℝ))⁻¹) l (𝓝 0) := by
  have hPow : Tendsto (fun i ↦ (u i) ^ (1 / 4 : ℝ)) l (𝓝 0) := by
    rw [← Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)]
    exact (Real.continuousAt_rpow_const 0 (1 / 4 : ℝ) (Or.inr (by norm_num))).tendsto.comp hu₀
  refine squeeze_zero' (Eventually.of_forall fun i ↦ inv_nonneg.mpr (mul_nonneg
    (pow_nonneg (L i).property.le _) (Real.rpow_nonneg (hu i).le _))) ?_ hPow
  filter_upwards [hL] with i hi
  have hPowL := pow_le_pow_left₀ (Real.rpow_nonneg (hu i).le _) hi 3
  have hProduct : (u i) ^ (-(1 / 4 : ℝ)) ≤ (L i).val ^ 3 * (u i) ^ (5 / 4 : ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hPowL (Real.rpow_nonneg (hu i).le _))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hu i).le, ← Real.rpow_add (hu i)]
    norm_num
  simpa only [Real.rpow_neg (hu i).le, inv_inv] using inv_anti₀ (Real.rpow_pos_of_pos (hu i) _) hProduct

end
end BoseEinstein
