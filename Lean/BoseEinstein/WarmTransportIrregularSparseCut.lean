import BoseEinstein.WarmCompactIrregularCoverHeat
import BoseEinstein.WarmTransportJointHalfTails
import BoseEinstein.WarmSparsePhysicalCutPressure

/-! The actual joint warm irregular-visitor tail from shifted sparse cut occupation. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical Topology

open private coldNativeUpperDegreeCharge from BoseEinstein.ColdNativeUpperSitePressure
open private tendsto_goodSiteOscillationTime_zero from BoseEinstein.CanonicalMarkedIrregularityLimit

noncomputable section

set_option maxHeartbeats 2500000 in
/-- The physical warm irregular-visitor test has any prescribed joint base
throughout a compact temperature band and a bounded mesh-width band. -/
theorem eventually_warmTransportJointIrregularTail_of_shiftedCut
    {tMin tMax Rmax cut gain massDensity : ℝ} (hMin : 0 < tMin) (hBand : tMin ≤ tMax)
    (hRmax : 1 ≤ Rmax) (hCut : 0 < cut) (hMass : 0 ≤ massDensity)
    {p : ℝ≥0∞} (hp : 0 < p) (hp₁ : p ≤ 1) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ (b : Box) (v : Interaction) (T : Temperature),
      let t := T.val⁻¹ / 4
      let s := T.val⁻¹ / 2
      tMin ≤ t → t ≤ tMax → 16 * s ≤ b.side.val ^ 2 →
      0 < interactionPartitionFunction b v T →
      (∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) v T) →
      ∀ {m : ℕ}, 0 < m → let R := torusMeshWidth b.side m
      1 ≤ R → R ≤ Rmax → ∀ (S : Finset (Child m)) [Nonempty S] {μ : ℝ}, μ ≤ 1 →
      WarmRoundedWitnessSparseCutBound gain massDensity cut b v T μ S →
      ∀ α : Icc (0 : ℝ) 1, canonicalMarkedLoopMeasure b v T α
        {ω | ∀ i ∈ S, WarmTransportHalfRegularFail b T R u (torusMeshCenter b.side i) ω.1} ≤ p ^ S.card := by
  let Y := 1 + Real.log 2
  obtain ⟨η, hη, hBase⟩ := exists_coldNativeIrregularTilt Y p hp hp₁
  obtain ⟨c, q, hc, hq, hqLimit, hBridge⟩ :=
    exists_bridgeEndpointKernel_warmExtendedIrregularScore_le_coverHeat hMin hBand hη.le
  obtain ⟨H, hH, hHeat⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let sMax := tMax + tMax
  let sMin := tMin + tMin
  have hSMax : 0 < sMax := add_pos (hMin.trans_le hBand) (hMin.trans_le hBand)
  have hSMin : 0 < sMin := add_pos hMin hMin
  let K := Real.exp (201 + 1 / (4 * ((c / 2) / sMax)))
  let M := H / (Real.sqrt (16 * sMin)) ^ 3
  let a := min 1 ((2 * sMin) / Rmax ^ 2)
  let J := 2 * M * K * (6 * Rmax) ^ 3 + 4 * Real.exp 1 * K * massDensity * Rmax ^ 3
  have hK : 0 < K := Real.exp_pos _
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hRmax₀ : 0 < Rmax := zero_lt_one.trans_le hRmax
  have ha : 0 < a := lt_min zero_lt_one (div_pos (by positivity) (by positivity))
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let θ := min (1 / 2 : ℝ) (min (cut * a / (2 * K)) (1 / (J + 1)))
  have hθ : 0 < θ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hθHalf : θ ≤ 1 / 2 := min_le_left _ _
  have hθCut : 2 * θ * K ≤ cut * a := by
    have h := (min_le_right (1 / 2 : ℝ) _).trans (min_le_left (cut * a / (2 * K)) (1 / (J + 1)))
    have h' := (le_div_iff₀ (by positivity : 0 < 2 * K)).mp h
    calc
      _ = θ * (2 * K) := by ring
      _ ≤ _ := h'
  have hθJ : θ * J ≤ 1 := by
    have h := (min_le_right (1 / 2 : ℝ) _).trans (min_le_right (cut * a / (2 * K)) (1 / (J + 1)))
    have h' := (le_div_iff₀ (by positivity : 0 < J + 1)).mp h
    nlinarith only [h', hθ]
  have hChargeLimit : Tendsto (fun u ↦ Real.exp sMax * (q u).toReal) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hqLimit.const_mul (Real.exp sMax)
  have hChargeSmall := hChargeLimit.eventually_lt_const (half_pos hθ)
  have hTime (j : Bool) : ∀ᶠ u : ℝ in 𝓝[>] 0, goodSiteOscillationTime u j < tMin / 2 :=
    (tendsto_goodSiteOscillationTime_zero j).eventually_lt_const (half_pos hMin)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hChargeSmall, hTime false, hTime true] with
    u hu huCharge huTime₀ huTime₁
  intro b v T t s htMin htMax hSide hZ hBath m hm R hWidth hUpper S hS μ hμ hCutLaw α
  have hS' : S.Nonempty := ⟨(Classical.choice hS).val, (Classical.choice hS).property⟩
  have hs : 0 < s := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hEq : t + t = s := by dsimp only [s, t]; ring
  have hsMin : sMin ≤ s := hEq ▸ add_le_add htMin htMin
  have hsMax : s ≤ sMax := hEq ▸ add_le_add htMax htMax
  have hR₀ : 0 < R := zero_lt_one.trans_le hWidth
  have hβ : 2 * sMin ≤ T.val⁻¹ := by
    change sMin ≤ T.val⁻¹ / 2 at hsMin
    linarith only [hsMin]
  have hMinCut : a ≤ min 1 (T.val⁻¹ / R ^ 2) := by
    apply min_le_min le_rfl
    calc
      2 * sMin / Rmax ^ 2 ≤ 2 * sMin / R ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hR₀.le hUpper 2)
      _ ≤ _ := div_le_div_of_nonneg_right hβ (by positivity)
  have hLocal (j : ℕ) (hj : j ≤ b.particles) :=
    hCutLaw.2 j hj (2 * θ * K) ⟨by positivity, hθCut.trans (mul_le_mul_of_nonneg_left hMinCut hCut.le)⟩
  have hHBound (x y : Torus b.side) : freeTorusHeatKernel b.side (8 * s + 8 * s) x y ≤ ENNReal.ofReal M := by
    rw [show 8 * s + 8 * s = 16 * s by ring]
    refine (hHeat b.side (by positivity : 0 < 16 * s) hSide x y).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_of_le_one_right (div_nonneg hH (by positivity))
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans ?_
    exact div_le_div_of_nonneg_left hH (by positivity)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith)) 3)
  have hBudget :
      let A := K * ((S.card : ℝ) * (6 * R) ^ 3)
      θ * M * A + 2 * (θ * M) * (θ * A) +
        2 * Real.exp 1 * (2 * θ * K) * (massDensity * ((S.card : ℝ) * R ^ 3)) ≤ (S.card : ℝ) * 1 := by
    intro A
    have hPow : R ^ 3 ≤ Rmax ^ 3 := pow_le_pow_left₀ hR₀.le hUpper _
    have hPow' : (6 * R) ^ 3 ≤ (6 * Rmax) ^ 3 := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hUpper (by norm_num)) _
    have hA : A ≤ K * ((S.card : ℝ) * (6 * Rmax) ^ 3) := by
      dsimp only [A]
      gcongr
    have hRing : θ * M * A + 2 * (θ * M) * (θ * A) ≤ 2 * (θ * M * A) := by
      nlinarith only [mul_le_mul_of_nonneg_right hθHalf (show 0 ≤ 2 * (θ * M * A) by dsimp only [A]; positivity)]
    have hPress :
        2 * Real.exp 1 * (2 * θ * K) * (massDensity * ((S.card : ℝ) * R ^ 3)) ≤
          2 * Real.exp 1 * (2 * θ * K) * (massDensity * ((S.card : ℝ) * Rmax ^ 3)) := by
      gcongr
    calc
      _ ≤ 2 * (θ * M * (K * ((S.card : ℝ) * (6 * Rmax) ^ 3))) +
          2 * Real.exp 1 * (2 * θ * K) * (massDensity * ((S.card : ℝ) * Rmax ^ 3)) :=
        add_le_add (hRing.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA (by positivity)) (by norm_num))) hPress
      _ = (S.card : ℝ) * (θ * J) := by dsimp only [J]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hθJ (by positivity)
  have hScale : s ≤ sMax * R ^ 2 := hsMax.trans (le_mul_of_one_le_right hSMax.le (one_le_pow₀ hWidth))
  let ψ := fun x ↦ Real.exp (-c * coldCoverDistance b.side (201 * R)
    (fun i : S ↦ torusMeshCenter b.side i.val) x ^ 2 / s)
  have hψ : Measurable ψ :=
    (((continuous_coldCoverDistance b.side _ _).measurable.pow_const 2).const_mul _ |>.div_const _).exp
  have hCharge := coldNativeUpperDegreeCharge hs.le hμ hsMax (hq u) huCharge.le
  have hDegree := coldNativeUpperSiteDegreeBounds_of_shiftedCut b v T S hs
    (half_lt_self (inv_pos.mpr T.property)) (by positivity : 0 < 8 * s)
    hc hSMax hs hR₀ hScale 201 μ (q u) hθ.le hθHalf hM hCharge hHBound hZ hBath hLocal hBudget
  have hSide' : 2 * (t + t) ≤ b.side.val ^ 2 := by rw [hEq]; linarith only [hs, hSide]
  have hTimeU (j : Bool) : 2 * goodSiteOscillationTime u j ≤ t := by
    cases j
    · linarith only [huTime₀, htMin]
    · linarith only [huTime₁, htMin]
  let E := coldNativeExtendedIrregular b.side s u
  have hE : MeasurableSet E := (isOpen_coldNativeExtendedIrregular b.side s u).measurableSet
  have hMajor (e : LabelledEndpoints (b.withParticles 1)) :
      bridgeEndpointKernel (b.withParticles 1) s
        (fun ω ↦ ENNReal.ofReal (Real.exp (coldNativeUpperSiteScore b S R η E ω) - 1)) e ≤
          q u * coldSingletonLocalizedHeatTest b (8 * s) ψ e := by
    have h := hBridge b htMin htMax hSide' hm hWidth S hu hTimeU e
    dsimp only at h
    rwa [hEq] at h
  have hMoment := warmTransportHalfScoreMoment_le_of_kernel b v T α S hS' R hη.le hE (8 * s)
    hψ (q u) 1 hMajor hDegree
  exact measure_joint_warmTransportHalfRegularFail_le b v T α S hS' R u hη.le hE
    (goodSiteExactProjectedIrregular_subset_coldNativeExtendedIrregular b.side hs.le hu) hBase hMoment

/-- Shifted cut occupation on every balanced rounded witness gives the joint
warm irregular-visitor test in the physical order of limits. -/
theorem eventually_roundedWarmJointIrregular_of_sparseCut
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) (ζ : ℝ) {gain mass cut : ℝ}
    (hMass : 0 ≤ mass) (hCut : 0 < cut) {p : ℝ≥0∞} (hp : 0 < p) (hp₁ : p ≤ 1)
    {coarseMultiplier : ℝ}
    (hSparse : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ μ _ S ↦ WarmRoundedWitnessSparseCutBound gain mass cut b w τ μ S) coarseMultiplier) :
    EventuallyColdRoundedWitnesses v ρ T hρ base ζ (fun b w τ _ _ m S ↦
      ∀ α : Icc (0 : ℝ) 1, canonicalMarkedLoopMeasure b w τ α
        {ω | ∀ i ∈ S, WarmTransportHalfRegularFail b τ (torusMeshWidth b.side m)
          w.scatteringLength (torusMeshCenter b.side i) ω.1} ≤ p ^ S.card) coarseMultiplier := by
  let τ (i : ℕ) := densityDilationTemperature (hρ i) (T i)
  let w (i : ℕ) := v.densityDilation (hρ i)
  let u (i : ℕ) := (w i).scatteringLength
  let μ (i : ℕ) := 108 / rescaledKineticCoefficient * u i
  let t₀ := (idealTemperature 1 * θ)⁻¹ / 4
  let tMin := t₀ / 2
  let tMax := 2 * t₀
  have ht₀ : 0 < t₀ := by dsimp only [t₀]; positivity [idealTemperature_pos (by norm_num : 0 < (1 : ℝ))]
  have hMin : 0 < tMin := half_pos ht₀
  have hMin' : tMin < t₀ := half_lt_self ht₀
  have hMax' : t₀ < tMax := by dsimp only [tMax]; linarith only [ht₀]
  have hMax : 0 < tMax := ht₀.trans hMax'
  have hT := (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).1.div_const 4
  have hu₀ : Tendsto u atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [u, w, Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const v.scatteringLength
  have hu : Tendsto u atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hu₀, Eventually.of_forall fun i ↦ (w i).scatteringLength_pos⟩
  have hμ : Tendsto μ atTop (𝓝 0) := by
    simpa only [μ, mul_zero] using hu₀.const_mul (108 / rescaledKineticCoefficient)
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  let Rmax (nominal : ℝ) := (base : ℝ) * nominal
  have hRmax (nominal : ℝ) (h : 1 ≤ nominal) : 1 ≤ Rmax nominal :=
    h.trans (le_mul_of_one_le_left (by linarith only [h]) (by exact_mod_cast hBase))
  unfold EventuallyColdRoundedWitnesses at hSparse ⊢
  filter_upwards [hSparse, eventually_ge_atTop (1 : ℝ)] with nominal hnSparse hNominal
  have hTail := eventually_warmTransportJointIrregularTail_of_shiftedCut (gain := gain)
    hMin (hMin'.le.trans hMax'.le) (hRmax nominal hNominal) hCut hMass hp hp₁
  filter_upwards [hnSparse, hu.eventually hTail, hμ.eventually_lt_const zero_lt_one,
    hT.eventually_const_lt hMin', hT.eventually_lt_const hMax', hPart] with
      i hiSparse hiTail hiμ hiMin hiMax hiPart
  have hSides := (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  let size := 16 * (tMax + tMax)
  have hSize : 0 ≤ size := by dsimp only [size]; positivity
  filter_upwards [hiSparse, hiPart, hSides.eventually_ge_atTop (Real.sqrt size)] with
    box hbSparse hbPart hbSide
  intro b W temp K mesh m R n L V hV hValid
  let S := subperiodWitnessSites V hValid
  have hS : S.Nonempty := by
    apply Finset.card_pos.mp
    rw [show S.card = V.card from card_subperiodWitnessSites V hValid]
    exact Finset.card_pos.mpr hV.1
  let : Nonempty S := hS.coe_sort
  have hs : temp.val⁻¹ / 2 ≤ tMax + tMax := by
    have h : temp.val⁻¹ / 4 ≤ tMax := hiMax.le
    linarith only [h]
  have hSize' : size ≤ b.side.val ^ 2 := by
    rw [← Real.sq_sqrt hSize]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hbSide 2
  have hSide : 16 * (temp.val⁻¹ / 2) ≤ b.side.val ^ 2 :=
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 16)).trans hSize'
  have hm : 0 < m := mesh.siteCount_pos hBase
  have hRound : R ∈ Ico nominal (Rmax nominal) := by
    change torusMeshWidth b.side mesh.siteCount ∈ Ico nominal (Rmax nominal)
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem
  have hZ : 0 < interactionPartitionFunction b W temp := (hbPart 0 (Nat.zero_le _)).2.1
  have hBath (j : ℕ) (hj : j ≤ b.particles) : 0 < interactionPartitionFunction (b.withParticles j) W temp := by
    have h := (hbPart (b.particles - j) (Nat.sub_le _ _)).1
    rwa [Nat.sub_sub_self hj] at h
  exact hiTail b W temp hiMin.le hiMax.le hSide hZ hBath hm (hNominal.trans hRound.1)
    hRound.2.le S hiμ.le (hbSparse mesh V hV hValid)

end
end BoseEinstein


