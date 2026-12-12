import BoseEinstein.WarmTransportTerminalCubeOverlap
import BoseEinstein.WarmTransportEndpointRoundedProfile
import BoseEinstein.WarmTransportRoundedObservedDensity
import BoseEinstein.WarmTransportRoundedRetainedMean
import BoseEinstein.WarmTransportRoundedCanonicalDiameter
import BoseEinstein.WarmTransportRoundedSiteFailure
import BoseEinstein.BelowCriticalPhysicalPathReduction

/-! Closing the rounded warm rectangle from variation of the exact physical deletion laws. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Topology

open private roundedWarmCandidateMarkRate_pos roundedWarmCandidateMarkRate_le_one
  from BoseEinstein.WarmTransportRoundedCandidateMean
open private roundedWarmSelectionCap roundedWarmSelectionProbability_pos
  from BoseEinstein.WarmTransportRoundedRetainedMean

noncomputable section

/-- On a given rounded mesh, compare the two exact deletion laws for every
pair of terminal cubes in distinct sites of one admissible subdivision. -/
def RoundedWarmTerminalDeletionVariationAt
    (b : Box) (v : Interaction) (T : Temperature) (β : ℝ) (base : ℕ)
    (L nominal t₀ η limit error : ℝ) : Prop :=
  ∀ mesh : RoundedCondensateMesh (base : ℝ) L nominal b.side.val,
    let r := torusMeshWidth b.side mesh.siteCount
    let k := ⌊t₀ * r ^ 2 / β⌋₊
    let u := v.scatteringLength
    let cap := ⌊r ^ 10⌋₊
    let q := roundedWarmSelectionProbability base nominal limit
    let α := roundedWarmCandidateMarkRate η k
    let w := t₀ ^ (1 / 4 : ℝ)
    ∃ n > 0,
      let a := torusTerminalCubeWidth b.side mesh.siteCount n w
      (t₀ ^ 2 * r / 4) ^ 3 ≤ a ^ 3 ∧ 2 * a ≤ t₀ ^ 2 * r ∧
      let P := fun (i : Fin 3 → Fin mesh.siteCount) (j : Fin 3 → Fin n) ↦
        warmTransportTerminalDeletionLaw b T k v r u (u ^ (1 / 16 : ℝ)) cap cap α q
          (torusMeshCell b.side i) (torusTerminalCube b.side i w j) 1
      ∀ i j, i ≠ j → ∀ x y, ∀ [IsFiniteMeasure (P i x)] [IsFiniteMeasure (P j y)],
        ((P i x).toSignedMeasure - (P j y).toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal error

private theorem warmTerminal_coefficient_le {a ζ : ℝ} (ha : a ≤ 1) (hζ : 0 < ζ) :
    a - ζ ≤ ((a - ζ / 4) - (ζ / 2) / 2) / (1 + ζ / 4) := by
  apply (le_div_iff₀ (by positivity : 0 < 1 + ζ / 4)).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) hζ.le, sq_nonneg ζ, hζ]

/-- The exact retained mass converges for any admissible marking and
selection rates within the stated tolerance. -/
private theorem exists_eventually_roundedWarmRetainedMean_atRates
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hbase : 1 < base) {ε η limit : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hMark : 4 * η ≤ ε / 5) (hLimit : 0 < limit) (hSelect : 6 * limit * (1 + ε / 10) ≤ ε / 5) :
    ∃ tMax > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) tMax,
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
        let b := scaledBox (hρ i) box
        let v := v.densityDilation (hρ i)
        let τ := densityDilationTemperature (hρ i) (T i)
        let β := scaledInverseTemperature (ρ i) (T i)
        ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal b.side.val),
          let r := torusMeshWidth b.side mesh.siteCount
          let w := t₀ ^ (1 / 4 : ℝ)
          let k := ⌊t₀ * r ^ 2 / β⌋₊
          let u := v.scatteringLength
          let cap := ⌊r ^ 10⌋₊
          ∀ {n : ℕ}, 0 < n →
            let a := torusTerminalCubeWidth b.side mesh.siteCount n w
            (t₀ ^ 2 * r / 4) ^ 3 ≤ a ^ 3 → 2 * a ≤ t₀ ^ 2 * r →
            ∀ (site : Fin 3 → Fin mesh.siteCount) (cell : Fin 3 → Fin n),
              let U := torusTerminalCube b.side site w cell
              |(wholePeriodCanonicalTerminalDeletion b τ k v r u (u ^ (1 / 16 : ℝ)) cap cap
                  (roundedWarmCandidateMarkRate η k) (roundedWarmSelectionProbability base nominal limit)
                  (torusMeshCell b.side site) U univ).toReal / (volume : Measure (Torus b.side)).real U -
                idealFraction 1 τ| ≤ ε := by
  obtain ⟨retMax,hRetMax,hR⟩ := exists_eventually_roundedWarmRetainedMeanBound v ρ T hρ hρ₀ hθ hθ₁ hWarm hbase
  obtain ⟨c,C,hc,_,hD⟩ := exists_eventually_roundedWarmDiameterCost v ρ T hρ hρ₀ hθ hθ₁ hWarm hbase
  have hDecay : Tendsto (fun x : ℝ ↦ C * Real.exp (-x)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  obtain ⟨x₀,hX₀⟩ := eventually_atTop.mp (hDecay.eventually_le_const (by positivity : 0 < ε / 5))
  let X := max 1 x₀
  have hX : 0 < X := zero_lt_one.trans_le (le_max_left _ _)
  let trimMax := (1 / 8 : ℝ) ^ 4
  refine ⟨min retMax (min trimMax ((c / X) ^ 2)), lt_min hRetMax (lt_min (by positivity) (by positivity)),?_⟩
  intro t₀ ht₀
  obtain ⟨htR,htTrim,htX⟩ := by simpa only [lt_min_iff] using ht₀.2
  have hw : t₀ ^ (1 / 4 : ℝ) < 1 / 2 := by
    have h := Real.rpow_lt_rpow ht₀.1.le htTrim (by norm_num : 0 < (1 / 4 : ℝ))
    dsimp only [trimMax] at h
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)] at h
    norm_num at h
    linarith only [h]
  have hTail : C * Real.exp (-c / Real.sqrt t₀) ≤ ε / 5 := by
    have hs := (Real.sqrt_le_left (div_nonneg hc.le hX.le)).mpr htX.le
    have hx : x₀ ≤ c / Real.sqrt t₀ := (show x₀ ≤ X from le_max_right 1 x₀).trans
      ((le_div_iff₀ (Real.sqrt_pos.mpr ht₀.1)).mpr (by
        simpa only [mul_comm X] using (le_div_iff₀ hX).mp hs))
    simpa only [neg_div] using hX₀ _ hx
  have hS := eventually_roundedWarmCanonicalSiteFailure v ρ T hρ hρ₀ hθ hθ₁ hWarm hbase
    (by positivity : 0 < ε / 5)
  filter_upwards [hR t₀ ⟨ht₀.1,htR⟩ hη hη₁ (by positivity : 0 < ε / 10) hLimit,hD ht₀.1,hS]
    with nominal hR hD hS
  filter_upwards [hR,hD,hS] with i hR hD hS
  filter_upwards [hR,hD,hS] with box hR hD hS
  let b := scaledBox (hρ i) box
  let V := v.densityDilation (hρ i)
  let τ := densityDilationTemperature (hρ i) (T i)
  intro b' V' τ' β L mesh r w k u cap n hn a haLo haHi site cell U
  have hm := mesh.siteCount_pos (zero_lt_one.trans hbase)
  have hU := measurableSet_torusTerminalCube b.side site w cell
  have hVol : 0 < (volume : Measure (Torus b.side)).real U := by
    change 0 < (volume : Measure (Torus b.side)).real (torusTerminalCube b.side site w cell)
    have hwPos := torusTerminalCubeWidth_pos b.side hm hn hw
    rw [Measure.real_def, volume_torusTerminalCube b.side hm hn site cell (Real.rpow_nonneg ht₀.1.le _) hw.le,
      ENNReal.toReal_ofReal (pow_nonneg hwPos.le _)]
    exact pow_pos hwPos _
  have hDia := (hD L mesh hU hVol).trans hTail
  have hSite := hS L mesh site k
  have hSite₀ : 0 ≤ warmTransportCanonicalSiteFailure b V τ k r u (u ^ (1 / 16 : ℝ)) cap cap
      (torusMeshCenter b.side site) := ENNReal.toReal_nonneg
  have hTarget := idealFraction_le_one zero_le_one τ
  have hSiteCost := (mul_le_of_le_one_left hSite₀ hTarget).trans hSite
  let q := roundedWarmSelectionProbability base nominal limit
  have hq : 0 ≤ q := (roundedWarmSelectionProbability_pos base nominal hLimit).le
  have hTotal₀ : 0 ≤ idealFraction 1 τ + ε / 10 :=
    add_nonneg (idealFraction_nonneg 1 τ) (by positivity)
  have hQ : 6 * q * (idealFraction 1 τ + ε / 10) ≤ ε / 5 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : 0 ≤ (6 : ℝ)))
      (add_le_add_left hTarget _) hTotal₀ (mul_nonneg (by norm_num) hLimit.le)).trans hSelect
  have h := hR L mesh hn haLo haHi site cell
  linarith only [h, hDia, hSiteCost, hQ, hMark]

set_option maxHeartbeats 2500000 in
/-- At positive limiting reduced temperature, the rounded Gaussian
flatness, supported crossed means, and exact retained masses supply the
warm endpoint reduction from total variation of the physical deletion laws. -/
theorem belowCriticalWarmRectangleBounds_of_roundedTerminalDeletionVariation
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hbase : 1 < base) (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hVariation : ∀ {massTolerance error : ℝ}, 0 < massTolerance → 0 < error →
      ∃ η ∈ Ioc (0 : ℝ) 1, ∃ limit > (0 : ℝ),
        4 * η ≤ massTolerance / 5 ∧ 6 * limit * (1 + massTolerance / 10) ≤ massTolerance / 5 ∧
        ∃ tMax > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) tMax,
          ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
            RoundedWarmTerminalDeletionVariationAt (scaledBox (hρ i) box) (v.densityDilation (hρ i))
              (densityDilationTemperature (hρ i) (T i)) (scaledInverseTemperature (ρ i) (T i))
              base (L i) nominal t₀ η limit error) :
    BelowCriticalWarmRectangleBounds v ρ T hρ := by
  refine ⟨base, L, hbase, hL, ?_⟩
  intro ζ hζ
  have hSmallζ : 0 < ζ / 4 := by positivity
  obtain ⟨flatMax, hFlatMax, hFlat⟩ :=
    exists_eventually_roundedWarmTerminalProfile v ρ T hρ hρ₀ hθ hWarm hbase hSmallζ
  obtain ⟨η,hη,limit,hLimit,hMark,hSelect,tvMax,hTVMax,hTV⟩ :=
    hVariation hSmallζ (half_pos hζ)
  obtain ⟨massMax,hMassMax,hMass⟩ :=
    exists_eventually_roundedWarmRetainedMean_atRates v ρ T hρ hρ₀ hθ hθ₁ hWarm hbase
      hSmallζ hη.1 hη.2 hMark hLimit hSelect
  obtain ⟨meanMax,hMeanMax,hMean⟩ :=
    exists_eventually_roundedWarmWholePeriodSupportedMean_of_nominalBudget v ρ T hρ hρ₀ hθ hWarm hbase
  let trim := min ζ (1 / 8)
  have hTrim₀ : 0 < trim := lt_min hζ (by norm_num)
  let t₀ := min flatMax (min massMax (min meanMax (min tvMax (trim ^ 4)))) / 2
  have ht : 0 < t₀ := half_pos
    (lt_min hFlatMax (lt_min hMassMax (lt_min hMeanMax (lt_min hTVMax (pow_pos hTrim₀ _)))))
  have htBounds : t₀ < flatMax ∧ t₀ < massMax ∧ t₀ < meanMax ∧ t₀ < tvMax ∧ t₀ < trim ^ 4 := by
    have h : t₀ < 2 * t₀ := by linarith only [ht]
    have hMul : 2 * t₀ = min flatMax (min massMax (min meanMax (min tvMax (trim ^ 4)))) := by
      dsimp only [t₀]
      ring
    simpa only [hMul, lt_min_iff] using h
  let w := t₀ ^ (1 / 4 : ℝ)
  have hw : w < trim := by
    have h := Real.rpow_lt_rpow ht.le htBounds.2.2.2.2 (by norm_num : 0 < (1 / 4 : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTrim₀.le] at h
    norm_num at h
    exact h
  have hw₀ : 0 ≤ w := Real.rpow_nonneg ht.le _
  have hwHalf : w < 1 / 2 := (hw.trans_le (min_le_right _ _)).trans (by norm_num)
  let edgeError (nominal : ℝ) :=
    (roundedWarmSelectionProbability base nominal limit) ^ (4 * (roundedWarmSelectionCap base nominal + 1))
  have hEdge (nominal : ℝ) : 0 < edgeError nominal :=
    pow_pos (roundedWarmSelectionProbability_pos base nominal hLimit) _
  have hP := hFlat t₀ ⟨ht,htBounds.1⟩
  have hM := hMass t₀ ⟨ht,htBounds.2.1⟩
  have hF := hMean t₀ ⟨ht,htBounds.2.2.1⟩ edgeError fun nominal _ ↦ hEdge nominal
  have hV := hTV t₀ ⟨ht,htBounds.2.2.2.1⟩
  have hZ := (eventually_volumeThenDilute ρ).1
    (eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρ₀)
  have hRange := eventually_confinementRange_densityDilation_le v ρ hρ hρ₀
  have hDilute : ∀ᶠ i in atTop, (v.densityDilation (hρ i)).scatteringLength ≤ 1 := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    have hU : Tendsto (fun i ↦ (v.densityDilation (hρ i)).scatteringLength) atTop (𝓝 0) := by
      simpa only [Interaction.scatteringLength_densityDilation, zero_mul, Function.comp_apply] using
        h.mul_const v.scatteringLength
    exact hU.eventually_le_const one_pos
  have hN : ∀ᶠ nominal : ℝ in atTop, 1 ≤ nominal := eventually_ge_atTop 1
  have hAll : ∀ᶠ nominal : ℝ in atTop, 0 < nominal ∧
      ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
        ∀ mesh : RoundedCondensateMesh (base : ℝ) (L i) nominal (scaledBox (hρ i) box).side.val,
          ∃ n > 0, TerminalCubeKernelLowerBound (scaledBox (hρ i) box) (v.densityDilation (hρ i))
            (densityDilationTemperature (hρ i) (T i)) mesh.siteCount n w
            (idealFraction 1 (densityDilationTemperature (hρ i) (T i)) - ζ) := by
    filter_upwards [hP,hM,hF,hV,hN] with nominal hP hM hF hV hN
    refine ⟨one_pos.trans_le hN,?_⟩
    filter_upwards [hP,hM,hF,hV,hZ,hRange,hDilute] with i hP hM hF hV hZ hRange hDilute
    filter_upwards [hP,hM,hF,hV,hZ] with box hP hM hF hV hZ
    let b := scaledBox (hρ i) box
    let V := v.densityDilation (hρ i)
    let τ := densityDilationTemperature (hρ i) (T i)
    let β := scaledInverseTemperature (ρ i) (T i)
    intro mesh
    let r := torusMeshWidth b.side mesh.siteCount
    let k := ⌊t₀ * r ^ 2 / β⌋₊
    let u := V.scatteringLength
    let cap := ⌊r ^ 10⌋₊
    let q := roundedWarmSelectionProbability base nominal limit
    let α := roundedWarmCandidateMarkRate η k
    let target := idealFraction 1 τ
    have hb : 0 < base := zero_lt_one.trans hbase
    have hm := mesh.siteCount_pos hb
    have hrBand : r ∈ Ico nominal ((base : ℝ) * nominal) := by
      change torusMeshWidth b.side mesh.siteCount ∈ _
      rw [mesh.torusMeshWidth_siteCount hb]
      exact mesh.fineSide_mem
    have hr := hN.trans hrBand.1
    have hRange' : confinementRange V ≤ r := by
      have hu : u ^ (4 / 5 : ℝ) ≤ 1 := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow (Interaction.scatteringLength_pos V).le
          hDilute (by norm_num : 0 ≤ (4 / 5 : ℝ))
      exact hRange.trans (hu.trans hr)
    obtain ⟨hq,hqHalf,hEdge',hScale,hSelect⟩ :=
      roundedWarmSelectionScales base nominal limit r hLimit (zero_le_one.trans hr) hrBand.2.le
    have hα : 0 < α := roundedWarmCandidateMarkRate_pos hη.1 k
    obtain ⟨n,hn,haLo,haHi,hTVn⟩ := hV mesh
    have hProfile := (hP (L i) mesh).2 hn haLo haHi
    have hRetained := hM (L i) mesh hn haLo haHi
    let P := fun (j : Fin 3 → Fin mesh.siteCount) (x : Fin 3 → Fin n) ↦
      warmTransportTerminalDeletionLaw b τ k V r u (u ^ (1 / 16 : ℝ)) cap cap α q
        (torusMeshCell b.side j) (torusTerminalCube b.side j w x) 1
    have hRet (j : Fin 3 → Fin mesh.siteCount) (x : Fin 3 → Fin n) :
        target - ζ / 4 ≤ (P j x).real univ := by
      dsimp only [P]
      rw [warmTransportTerminalDeletionLaw_real_univ_eq_tagged_div_volume b τ k V r u cap cap α q
        (measurableSet_torusMeshCell b.side j) (measurableSet_torusTerminalCube b.side j w x)]
      exact sub_le_comm.mp (by simpa only [neg_sub] using (neg_le_abs _).trans (hRetained j x))
    refine ⟨n, hn, ?_⟩
    intro j ℓ hDistinct x y
    have hCoefficient := warmTerminal_coefficient_le (idealFraction_le_one zero_le_one τ) hζ
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hCoefficient) le_rfl).trans ?_
    refine canonicalTerminalCubeRectangle_ge_of_warmTerminalDeletionVariation b τ k V r u cap cap
      hm hn j ℓ x y hw₀ hwHalf (D := 1 + ζ / 4) (by positivity) hProfile hα ?_ hZ hq hqHalf
      (zero_le_one.trans hr) hRange' hEdge' hScale hSelect (hF (L i) mesh) (half_pos hζ).le
      (hRet j x) (hRet ℓ y) ?_
    · exact roundedWarmCandidateMarkRate_le_one hη.2 k
    · have hFinite (j : Fin 3 → Fin mesh.siteCount) (x : Fin 3 → Fin n) :
          IsFiniteMeasure (P j x) :=
        isFiniteMeasure_warmTransportTerminalDeletionLaw_of_nonempty b τ k V r u
          (u ^ (1 / 16 : ℝ)) cap cap hα hZ hq (hqHalf.trans (by norm_num))
          (torusMeshCell b.side j) (torusTerminalCube b.side j w x) (measurableSet_torusMeshCell b.side j)
          (uniformInsertedRoot_torusTerminalCube_ne_zero b.side hm hn j x hw₀ hwHalf) one_pos
      let _ := hFinite j x
      let _ := hFinite ℓ y
      exact hTVn j ℓ hDistinct x y
  obtain ⟨nominal,hNominal,hBound⟩ := hAll.exists
  exact ⟨w,⟨hw₀,hw.le⟩,nominal,hNominal,hBound⟩

end
end BoseEinstein
