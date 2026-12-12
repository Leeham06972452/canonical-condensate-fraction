import BoseEinstein.ColdNativeBoundedNegativePressure
import BoseEinstein.ColdNativeBoundedShortageGraph
import BoseEinstein.ColdNativeUpperSitePressure

/-! The native bounded-repulsion shortage tail in the ordered cold limit. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness OAI.HardSphere
open scoped ENNReal Classical Topology

open private coldCutSectorFugacityRatio_removed_eq from BoseEinstein.ColdNativePhysicalPositiveCut

noncomputable section

set_option maxHeartbeats 1400000 in
/-- An active quarter-cell density and the shifted sparse-cut estimates
control the actual bounded-repulsion shortage at the chosen witness sites. -/
theorem exists_eventually_boundedColdWitness_shortage_le_of_shiftedCuts :
    ∃ C : ℝ, 0 < C ∧ ∀ {quotaDensity : ℝ}, 0 < quotaDensity →
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ (b : Box) (w : BoundedRepulsion) (T : Temperature) {m : ℕ}, 0 < m →
      ∀ (V : Finset GoodSiteWitness.Position) (hValid : ∀ w' ∈ V, ∀ j, w' j < m)
        (regularity clearance : ℝ) (anchorCap visitorCap : ℕ) {ε μ density : ℝ}, 0 < ε →
      let S := subperiodWitnessSites V hValid
      let center := fun i : S ↦ torusMeshCenter b.side i.val
      let radius := torusMeshWidth b.side m
      let r := t * radius ^ 2
      let l := T.val⁻¹ / 2 - r
      let γ := ε * density / 64
      let quota := quotaDensity * radius ^ 3
      1 ≤ radius → (hr : 0 < r) → 0 < l → r * μ ≤ 1 →
      T.val * ((b.particles : ℝ) / b.side.val ^ 3) * radius ^ 2 ≤ 4 * γ →
      3 * quotaDensity ≤ γ / (2 * (ε + C)) → 2 * Real.log 2 ≤ quota →
      (∀ j ≤ b.particles, canonicalFreeEnergy b (.bounded w) T - μ * ((b.particles : ℝ) - j) ≤
        canonicalFreeEnergy (b.withParticles j) (.bounded w) T) →
      sparseProbeQuarterActiveDensity b (.bounded w) T S ε μ density →
      (∀ k ≤ b.particles,
        let B := b.withParticles (b.particles - k)
        ENNReal.ofReal (canonicalShiftedRemovalActivity b (.bounded w) T μ k) *
          (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * t ^ 2 * D) * cutFieldSum B
            (sparseTorusEnvelopeReal b.side radius center) X)) ∂canonicalCutLaw B (.bounded w) T) ≤
              ENNReal.ofReal (Real.exp (quotaDensity / 4 * ((S.card : ℝ) * radius ^ 3)))) →
      canonicalSubperiodLiftedMeasure b (.bounded w) T l hr
        {p | ∀ w' ∈ V, subperiodFineSiteTest (m := m)
          (canonicalSubperiodSiteShortageFailure b r radius regularity clearance anchorCap visitorCap quota) p w'} ≤
        ENNReal.ofReal (3 * Real.exp (-quota)) ^ V.card := by
  obtain ⟨C, hC, hNegative⟩ := exists_canonicalBoundedColdTrimmedLaplace_of_staticPressure
  refine ⟨C, hC, ?_⟩
  intro quotaDensity hQuota
  obtain ⟨D, hD, hDiameter⟩ := exists_eventually_boundedColdPrefixDiameterMoment_le_sparseCuts hQuota
  refine ⟨D, hD, ?_⟩
  filter_upwards [hDiameter] with t ht
  intro b w T m hm V hValid regularity clearance anchorCap visitorCap ε μ density hε
    S center radius r l γ quota hRadius hr hl hSlope hThermal hReserve hLog hSupport hActive hCut
  let v := Interaction.bounded w
  let law := canonicalSubperiodLiftedMeasure b v T l hr
  have hZ : 0 < interactionPartitionFunction b v T := boundedPartitionFunction_pos b w T
  have hClock : l + r = T.val⁻¹ / 2 := sub_add_cancel _ _
  have hrβ : r < T.val⁻¹ / 2 := sub_pos.mp hl
  let _ : IsProbabilityMeasure law := isProbabilityMeasure_canonicalSubperiodLiftedMeasure b v T hl hr hClock hZ
  by_cases hV : V.Nonempty
  · have hCard : S.card = V.card := card_subperiodWitnessSites V hValid
    let _ : Nonempty S := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (hCard.symm ▸ Finset.card_pos.mpr hV)
      exact ⟨⟨i, hi⟩⟩
    let P (j : ℕ) : Prop :=
      let B := b.withParticles j
      ENNReal.ofReal (coldCutSectorFugacityRatio b v T μ j) *
        (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * t ^ 2 * D) * cutFieldSum B
          (sparseTorusEnvelopeReal b.side radius center) X)) ∂canonicalCutLaw B v T) ≤
            ENNReal.ofReal (Real.exp (quotaDensity / 4 * ((S.card : ℝ) * radius ^ 3)))
    have hCut' (j : ℕ) (hj : j ≤ b.particles) : P j := by
      have hk : b.particles - j ≤ b.particles := Nat.sub_le _ _
      have h : P (b.particles - (b.particles - j)) := by
        unfold P
        rw [coldCutSectorFugacityRatio_removed_eq b v T μ hk]
        exact hCut (b.particles - j) hk
      exact Nat.sub_sub_self hj ▸ h
    have hMoment := ht b w T hm S μ hRadius hr hrβ hSlope hLog hCut'
    have hBarrier := sparseProbeQuarter_pressureBarrier b v T hZ hm S hε.le μ density
      (fun j ↦ hSupport j.val (Nat.le_of_lt_succ j.isLt)) hActive
    obtain ⟨η, hηm, hη, hSuppη, hLaplace⟩ := hNegative b w T hm S hε hThermal hBarrier
    refine measure_canonicalSubperiodWitness_shortage_le_of_coldPrefix b v T hl hr hClock hZ hrβ
      hm V hValid regularity clearance quota anchorCap visitorCap le_rfl ?_ ?_
    · refine ⟨η, hηm, hη, hSuppη, hLaplace.trans (Real.exp_le_exp.mpr ?_)⟩
      rw [hCard]
      change -(V.card : ℝ) * (γ / (2 * (ε + C)) * radius ^ 3) ≤ -(3 * ((V.card : ℝ) * quota))
      have h := mul_le_mul_of_nonneg_right hReserve (pow_nonneg (zero_le_one.trans hRadius) 3)
      dsimp only [quota]
      linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg V.card : 0 ≤ (V.card : ℝ))]
    · have hId : quotaDensity * ((S.card : ℝ) * radius ^ 3) = (V.card : ℝ) * quota := by
        rw [hCard]; dsimp only [quota]; ring
      rwa [hId] at hMoment
  · rw [Finset.not_nonempty_iff_eq_empty.mp hV, Finset.card_empty, pow_zero]
    exact prob_le_one

set_option maxHeartbeats 2500000 in
/-- On the actual rounded cold mesh, the bounded-repulsion shortage field
follows from the two physical sparse field estimates. Positive shifted cut
moments come from the ordered cut theorem on the same balanced witness. -/
theorem exists_eventually_boundedColdWitness_shortage_le_of_sparsePressure
    (w : BoundedRepulsion) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 0 < base) (ζ : ℝ) {gain massDensity ε density : ℝ}
    (hGain : 0 < gain) (hε : 0 < ε) (hDensity : 0 < density)
    {p : ℝ≥0∞} (hp : 0 < p) (hp₁ : p ≤ 1) :
    ∃ quotaDensity > (0 : ℝ), ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let v := Interaction.bounded w
      let b := scaledBox (hρ i) box
      let f := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let K := densityDilationHealingLength v (hρ i)
      let μ := 108 / rescaledKineticCoefficient * f.scatteringLength
      ∀ mesh : RoundedCondensateMesh (base : ℝ) (4 * K) nominal b.side.val,
        let m := mesh.siteCount
        let R := torusMeshWidth b.side m
        let r := t * R ^ 2
        let l := τ.val⁻¹ / 2 - r
        let u := f.scatteringLength
        let n := base ^ mesh.coarseLevel
        let L := base ^ mesh.fineLevel
        let quota := quotaDensity * R ^ 3
        ∀ (hr : 0 < r) (anchorCap visitorCap : ℕ)
          (V : Finset GoodSiteWitness.Position), BalancedPeriodicSites n L (4 * K / R) ζ V →
          ∀ (hValid : ∀ x ∈ V, ∀ j, x j < m),
          let S := subperiodWitnessSites V hValid
          coldNativeUpperSparsePressureBound b f τ S gain μ massDensity →
          sparseProbeQuarterActiveDensity b f τ S ε μ density →
          canonicalSubperiodLiftedMeasure b f τ l hr
            {x | ∀ z ∈ V, subperiodFineSiteTest (m := m)
              (canonicalSubperiodSiteShortageFailure b r R u (u ^ (1 / 16 : ℝ)) anchorCap visitorCap quota) x z} ≤
            p ^ V.card := by
  let v := Interaction.bounded w
  let F (i : ℕ) := v.densityDilation (hρ i)
  let temp (i : ℕ) := densityDilationTemperature (hρ i) (T i)
  let K' (i : ℕ) := densityDilationHealingLength v (hρ i)
  let μ' (i : ℕ) := 108 / rescaledKineticCoefficient * (F i).scatteringLength
  let w' (i : ℕ) := w.canonicalDilation (densityDilationScale (hρ i))
    (canonicalKineticDilationAmplitude (densityDilationScale (hρ i)))
  obtain ⟨C, hC, hTail⟩ := exists_eventually_boundedColdWitness_shortage_le_of_shiftedCuts
  let γ := ε * density / 64
  let q := γ / (6 * (ε + C))
  have hγ : 0 < γ := div_pos (mul_pos hε hDensity) (by norm_num)
  have hq : 0 < q := div_pos hγ (mul_pos (by norm_num) (add_pos hε hC))
  have hReserve : 3 * q ≤ γ / (2 * (ε + C)) := by
    apply le_of_eq
    dsimp only [q]
    field_simp [(add_pos hε hC).ne']
    norm_num
  obtain ⟨D, hD, hTime⟩ := hTail hq
  obtain ⟨cut, hCut, hCutOrdered⟩ := exists_eventually_canonicalColdSparseCut_of_pressure v ρ T hρ hρ₀ hCold
    (A := 54) (by norm_num) ζ hGain
  let charge (t : ℝ) := 2 * t ^ 2 * D
  have hId : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hCharge : Tendsto charge (𝓝[>] 0) (𝓝 0) := by
    simpa only [charge, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_mul] using
      ((hId.pow 2).const_mul 2).mul_const D
  have hExp : Tendsto (fun t ↦ 2 * Real.exp 1 * charge t * massDensity) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hCharge.const_mul (2 * Real.exp 1)).mul_const massDensity
  have hK := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  have hβ : Tendsto (fun i ↦ (temp i).val⁻¹) atTop atTop :=
    tendsto_nativeInverseTemperature_atTop_of_reducedTemperature_zero ρ T hρ hCold
  have hTemp : Tendsto (fun i ↦ (temp i).val) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inv_inv] using tendsto_inv_atTop_zero.comp hβ
  have hFree := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀ le_rfl zero_lt_one hCold
  have hu : Tendsto (fun i ↦ (F i).scatteringLength) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [F, Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const v.scatteringLength
  have hμ : Tendsto μ' atTop (𝓝 0) := by
    simpa only [μ', mul_zero] using hu.const_mul (108 / rescaledKineticCoefficient)
  have hQuotaRate : Tendsto (fun nominal : ℝ ↦ q * nominal ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).const_mul_atTop hq
  have hpFin : p ≠ ∞ := ne_of_lt (hp₁.trans_lt ENNReal.one_lt_top)
  have hpReal : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpFin
  have hBaseRate : Tendsto (fun nominal : ℝ ↦ 3 * Real.exp (-(q * nominal ^ 3))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hQuotaRate).const_mul 3
  refine ⟨q, hq, ?_⟩
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hTime,
    hCharge.eventually_lt_const hCut, hExp.eventually_lt_const (by positivity : 0 < q / 4)]
    with t ht htTail htCut htExp
  filter_upwards [eventually_ge_atTop (1 : ℝ), hQuotaRate.eventually_ge_atTop (2 * Real.log 2),
    hBaseRate.eventually_lt_const hpReal] with nominal hNom hNomLog hNomBase
  let RMax := (base : ℝ) * nominal
  let rMax := t * RMax ^ 2
  have ht₀ : 0 < t := ht
  have hRMax : 0 < RMax := mul_pos (Nat.cast_pos.mpr hBase) (zero_lt_one.trans_le hNom)
  have hRate : Tendsto (fun i ↦ rMax * μ' i) atTop (𝓝 0) := by simpa only [mul_zero] using hμ.const_mul rMax
  have hTempRate : Tendsto (fun i ↦ (temp i).val * 2 * RMax ^ 2) atTop (𝓝 0) := by
    simpa only [zero_mul] using (hTemp.mul_const 2).mul_const (RMax ^ 2)
  filter_upwards [hFree, hCutOrdered, hRate.eventually_lt_const zero_lt_one,
    hTempRate.eventually_lt_const (by positivity : 0 < 4 * γ),
    hβ.eventually_gt_atTop (max (2 * rMax) (RMax ^ 2)), hK.eventually_ge_atTop ((Real.pi / 2) * RMax)]
    with i hiSupport hiCut hiSlope hiThermal hiβ hiK
  have hBoxDensity := ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_lt_const
    (by norm_num : (1 : ℝ) < 2)
  have hSide := (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  filter_upwards [hiSupport, hiCut, hBoxDensity, hSide.eventually_gt_atTop (4 * K' i)]
    with box hbSupport hbCut hbDensity hbSide
  intro v' b f τ K μ mesh m R r l u n L quota hr anchorCap visitorCap V hV hValid S hPressure hActive
  have hm : 0 < m := mesh.siteCount_pos hBase
  have hMesh : m = n * L := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hRound : R ∈ Ico nominal RMax := by
    change torusMeshWidth b.side mesh.siteCount ∈ Ico nominal RMax
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem
  have hR : 1 ≤ R := hNom.trans hRound.1
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hRMaxSq : R ^ 2 ≤ RMax ^ 2 := pow_le_pow_left₀ hR₀.le hRound.2.le 2
  have hrMax : r ≤ rMax := mul_le_mul_of_nonneg_left hRMaxSq ht₀.le
  have hl : 0 < l := by
    change 0 < (temp i).val⁻¹ / 2 - r
    linarith only [((le_max_left (2 * rMax) (RMax ^ 2)).trans_lt hiβ), hrMax]
  have hSlope : r * μ ≤ 1 := (mul_le_mul_of_nonneg_right hrMax (by
    dsimp only [μ, μ']; positivity [rescaledKineticCoefficient_pos, (F i).scatteringLength_pos])).trans hiSlope.le
  have hThermal : τ.val * ((b.particles : ℝ) / b.side.val ^ 3) * R ^ 2 ≤ 4 * γ := calc
    _ ≤ τ.val * 2 * R ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show b.density ≤ 2 from hbDensity.le)
        τ.property.le) (sq_nonneg _)
    _ ≤ τ.val * 2 * RMax ^ 2 := mul_le_mul_of_nonneg_left hRMaxSq (mul_nonneg τ.property.le (by norm_num))
    _ ≤ _ := hiThermal.le
  have hSupport (j : ℕ) (hj : j ≤ b.particles) :
      canonicalFreeEnergy b f τ - μ * ((b.particles : ℝ) - j) ≤ canonicalFreeEnergy (b.withParticles j) f τ := by
    have h := hbSupport (b.particles - j) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj, Nat.cast_sub hj] at h
  have hLog : 2 * Real.log 2 ≤ quota := hNomLog.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hNom) hRound.1 3) hq.le)
  have hTarget : ENNReal.ofReal (3 * Real.exp (-quota)) ≤ p := by
    rw [← ENNReal.ofReal_toReal hpFin]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)).trans hNomBase.le)
    exact neg_le_neg (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hNom) hRound.1 3) hq.le)
  refine le_trans ?_ (pow_le_pow_left' hTarget _)
  refine htTail b (w' i) τ hm V hValid u (u ^ (1 / 16 : ℝ)) anchorCap visitorCap hε
    hR hr hl hSlope hThermal hReserve hLog hSupport hActive ?_
  intro k hk
  let z (j : S) := torusMeshCenter b.side j.val
  have hS : 0 < Fintype.card S := by
    rw [Fintype.card_coe, card_subperiodWitnessSites]
    exact Finset.card_pos.mpr hV.1
  let e := (Fintype.equivFin S).symm
  have hGrowth := sparseTorusGrowth_subperiodWitnessSites b.side hm hMesh V hV hValid
  have hGrowthFin := (sparseTorusGrowth_reindex b.side z e R (K' i) 54 ζ).2 hGrowth
  have hWide : (Real.pi / 2) * R ≤ K :=
    (mul_le_mul_of_nonneg_left hRound.2.le (by positivity : 0 ≤ Real.pi / 2)).trans hiK
  have hColdR : R ^ 2 ≤ τ.val⁻¹ := hRMaxSq.trans ((le_max_right _ _).trans hiβ.le)
  have hSmall : charge t ≤ cut * min 1 (τ.val⁻¹ / R ^ 2) := by
    rw [min_eq_left ((le_div_iff₀ (sq_pos_of_pos hR₀)).mpr (by simpa only [one_mul] using hColdR)), mul_one]
    exact htCut.le
  have hPFin : τ.val * Real.log (staticFieldMaxSectorRatio b f τ
      (fun x ↦ (gain / ((Real.pi / 2) * R) ^ 2) * sparseTorusEnvelopeReal b.side ((Real.pi / 2) * R) (z ∘ e) x)
      1 μ) ≤ gain / ((Real.pi / 2) * R) ^ 2 * (massDensity * ((S.card : ℝ) * R ^ 3)) := by
    rw [sparseTorusEnvelopeReal_reindex b.side _ z e]
    exact hPressure
  have hCutVal := hbCut hS (z ∘ e) hR₀ hWide hbSide hGrowthFin (by dsimp only [charge]; positivity) hSmall hPFin k hk
  rw [sparseTorusEnvelopeReal_reindex b.side R z e] at hCutVal
  let scale := (S.card : ℝ) * R ^ 3
  have hExponent : 2 * Real.exp 1 * charge t * (massDensity * scale) ≤ q / 4 * scale := calc
    _ = (2 * Real.exp 1 * charge t * massDensity) * scale := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right htExp.le (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hR₀.le _))
  exact hCutVal.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hExponent))

end
end BoseEinstein
