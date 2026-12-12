import BoseEinstein.WarmTransportCanonicalCandidateMean
import BoseEinstein.OpenArmWholePeriodCanonicalRoundedWarmMean

/-! Expected warm terminal candidate masses on the actual rounded mesh. -/

namespace BoseEinstein

open Filter MeasureTheory Set MarkedSegment
open scoped Topology ENNReal

noncomputable section

/-- Marking intensity for the actual odd whole-period window. -/
def roundedWarmCandidateMarkRate (η : ℝ) (k : ℕ) : ℝ := η / (halfPieces k : ℝ)

private theorem roundedWarmCandidateMarkRate_pos {η : ℝ} (hη : 0 < η) (k : ℕ) :
    0 < roundedWarmCandidateMarkRate η k := div_pos hη (by unfold halfPieces; positivity)

private theorem roundedWarmCandidateMarkRate_le_one {η : ℝ} (hη : η ≤ 1) (k : ℕ) :
    roundedWarmCandidateMarkRate η k ≤ 1 := by
  have hP : (1 : ℝ) ≤ halfPieces k := by unfold halfPieces; norm_num
  unfold roundedWarmCandidateMarkRate
  exact (div_le_one (zero_lt_one.trans_le hP)).mpr (hη.trans hP)

private theorem exists_eventually_roundedWarmCandidateVariance {t₀ βMin η δ : ℝ}
    (ht₀ : 0 < t₀) (hβMin : 0 < βMin) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ rMin ≥ (1 : ℝ), ∀ {r β V density : ℝ}, rMin ≤ r → βMin ≤ β →
      (t₀ ^ 2 * r / 4) ^ 3 ≤ V → density ≤ 2 →
      Real.sqrt (density / (roundedWarmCandidateMarkRate η ⌊t₀ * r ^ 2 / β⌋₊ * V)) ≤ δ := by
  let c := 2 * t₀ / βMin + 1
  let v₀ := (t₀ ^ 2 / 4) ^ 3
  have hc : 0 < c := by dsimp only [c]; positivity
  have hv : 0 < v₀ := by dsimp only [v₀]; positivity
  refine ⟨max 1 (2 * c / (η * v₀ * δ ^ 2)), le_max_left _ _, ?_⟩
  intro r β V density hr hβ hV hDensity
  have hr₁ : 1 ≤ r := (le_max_left _ _).trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  let k := ⌊t₀ * r ^ 2 / β⌋₊
  let P := (halfPieces k : ℝ)
  have hβ₀ := hβMin.trans_le hβ
  have hP₀ : 0 < P := by dsimp only [P, halfPieces]; positivity
  have hV₀ : v₀ * r ^ 3 ≤ V := by
    convert hV using 1
    dsimp only [v₀]
    ring
  have hVPos := (mul_pos hv (pow_pos hr₀ 3)).trans_le hV₀
  have hR2 : 1 ≤ r ^ 2 := one_le_pow₀ hr₁
  have hK : (k : ℝ) ≤ t₀ * r ^ 2 / βMin :=
    (Nat.floor_le (by positivity : 0 ≤ t₀ * r ^ 2 / β)).trans
      (div_le_div_of_nonneg_left (by positivity) hβMin hβ)
  have hP : P ≤ c * r ^ 2 := by
    have hCast : P = 2 * (k : ℝ) + 1 := by simp [P, halfPieces]
    rw [hCast, show c * r ^ 2 = 2 * (t₀ * r ^ 2 / βMin) + r ^ 2 by dsimp only [c]; ring]
    linarith only [hK, hR2]
  have hRV := (div_le_iff₀ (by positivity : 0 < η * v₀ * δ ^ 2)).mp ((le_max_right _ _).trans hr)
  have hScale : 2 * P ≤ δ ^ 2 * η * V := by
    calc
      2 * P ≤ 2 * (c * r ^ 2) := mul_le_mul_of_nonneg_left hP (by norm_num)
      _ = (2 * c) * r ^ 2 := by ring
      _ ≤ r * (η * v₀ * δ ^ 2) * r ^ 2 := mul_le_mul_of_nonneg_right hRV (sq_nonneg _)
      _ = (δ ^ 2 * η) * (v₀ * r ^ 3) := by ring
      _ ≤ δ ^ 2 * η * V := mul_le_mul_of_nonneg_left hV₀ (by positivity)
  apply (Real.sqrt_le_left hδ.le).mpr
  change density / (η / P * V) ≤ δ ^ 2
  apply (div_le_iff₀ (mul_pos (div_pos hη hP₀) hVPos)).mpr
  rw [show δ ^ 2 * (η / P * V) = (δ ^ 2 * η * V) / P by ring]
  apply (le_div_iff₀ hP₀).mpr
  exact (mul_le_mul_of_nonneg_right hDensity hP₀.le).trans hScale

/-- Rounded warm expected candidate mass after accounting for the bulk
population and marking errors. Diameter and site failure are kept in their
exact canonical probability units. -/
def RoundedWarmCandidateMeanReductionAt (b : Box) (v : Interaction) (τ : Temperature)
    (β : ℝ) (base : ℕ) (nominal t₀ η δ : ℝ) : Prop :=
  ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal b.side.val),
    let r := torusMeshWidth b.side mesh.siteCount
    let w := t₀ ^ (1 / 4 : ℝ)
    let k := ⌊t₀ * r ^ 2 / β⌋₊
    let R := w * r / 2
    let u := v.scatteringLength
    let clearance := u ^ (1 / 16 : ℝ)
    let cap := ⌊r ^ 10⌋₊
    let α := roundedWarmCandidateMarkRate η k
    let target := idealFraction 1 τ
    ∀ {n : ℕ}, 0 < n →
      let a := torusTerminalCubeWidth b.side mesh.siteCount n w
      (t₀ ^ 2 * r / 4) ^ 3 ≤ a ^ 3 → 2 * a ≤ t₀ ^ 2 * r →
      ∀ (site : Fin 3 → Fin mesh.siteCount) (cell : Fin 3 → Fin n),
        let U := torusTerminalCube b.side site w cell
        target - (2 * δ + 4 * η) - warmTransportCanonicalTerminalDiameterCost b v τ k U R -
          target * warmTransportCanonicalSiteFailure b v τ k r u clearance cap cap (torusMeshCenter b.side site)
        ≤ (wholePeriodCanonicalCandidateTerminalMass b τ k v r u clearance cap cap α
            (torusMeshCell b.side site) U).toReal / (volume : Measure (Torus b.side)).real U

set_option maxHeartbeats 1800000 in
/-- The physical order of limits controls the actual particle count and
marking variance uniformly over every terminal cube of each rounded mesh. -/
theorem eventually_roundedWarmCandidateMeanReduction
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hbase : 1 < base) {t₀ η δ : ℝ} (ht₀ : 0 < t₀)
    (hTrim : t₀ ^ (1 / 4 : ℝ) < 1 / 8) (hη : 0 < η) (hη₁ : η ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
      RoundedWarmCandidateMeanReductionAt (scaledBox (hρ i) b) (v.densityDilation (hρ i))
        (densityDilationTemperature (hρ i) (T i)) (scaledInverseTemperature (ρ i) (T i)) base nominal t₀ η δ := by
  let β₀ := (4 * Real.pi) / (idealTemperature 1 * θ)
  let βMin := β₀ / 2
  let W (i : ℕ) := v.densityDilation (hρ i)
  let τ (i : ℕ) := densityDilationTemperature (hρ i) (T i)
  let β (i : ℕ) := scaledInverseTemperature (ρ i) (T i)
  let u (i : ℕ) := (W i).scatteringLength
  have hβ₀ : 0 < β₀ := div_pos (by positivity) (mul_pos (idealTemperature_pos one_pos) hθ)
  have hβMin : 0 < βMin := by dsimp only [βMin]; positivity
  have hβSmall : βMin < β₀ := by dsimp only [βMin]; linarith only [hβ₀]
  have hTemp : Tendsto β atTop (𝓝 β₀) :=
    (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).2
  have huLim : Tendsto u atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [u, W, Interaction.scatteringLength_densityDilation, zero_mul, Function.comp_apply] using
      h.mul_const v.scatteringLength
  have hPopulation := eventually_canonicalWarmLongPopulationDeviation_all_roundedMeshes v ρ T
    hρ hρ₀ hθ hθ₁ hWarm hbase ht₀ hTrim hδ
  obtain ⟨rMin, hrMin, hVariance⟩ := exists_eventually_roundedWarmCandidateVariance ht₀ hβMin hη hδ
  have hPartitions := (eventually_volumeThenDilute ρ).1
    (eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρ₀)
  have hBase : 0 < base := zero_lt_one.trans hbase
  filter_upwards [hPopulation, eventually_ge_atTop rMin] with nominal hPop hNominal
  filter_upwards [hPop, hTemp.eventually_const_lt hβSmall, huLim.eventually_lt_const one_pos, hPartitions]
    with i hP hβ hu hZ
  have hDensity : ∀ᶠ b in thermodynamic (ρ i), (scaledBox (hρ i) b).density < (2 : ℝ) :=
    ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_lt_const (by norm_num)
  have hSide : ∀ᶠ b in thermodynamic (ρ i), 3 ≤ (scaledBox (hρ i) b).side.val :=
    tendsto_atTop.1 ((tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))) 3
  filter_upwards [hP, hZ, hDensity, hSide] with box hPop hPartition hρBound hL
  let b := scaledBox (hρ i) box
  intro L mesh r w k R reg clearance cap α target n hn a hVolLo ha site cell U
  let V := (volume : Measure (Torus b.side)).real U
  have hm := mesh.siteCount_pos hBase
  have hrLo : rMin ≤ r := by
    change rMin ≤ torusMeshWidth b.side mesh.siteCount
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact hNominal.trans mesh.fineSide_mem.1
  have hr₁ := hrMin.trans hrLo
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have hw₀ : 0 < w := Real.rpow_pos_of_pos ht₀ _
  have hwHalf : w < 1 / 2 := hTrim.trans (by norm_num)
  have hRPos : 0 < R := div_pos (mul_pos hw₀ hr) (by norm_num)
  have hR : R < w * r := by
    change w * r / 2 < w * r
    linarith only [mul_pos hw₀ hr]
  have hPair : 2 * R ≤ r := by
    change 2 * (w * r / 2) ≤ r
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact mul_le_of_le_one_left hr.le (hwHalf.le.trans (by norm_num))
  have hRr : R ≤ r := by linarith only [hPair, hRPos]
  have hSideR : R < b.side.val / 2 := by
    have hWidth : r ≤ b.side.val := by
      change b.side.val / (mesh.siteCount : ℝ) ≤ b.side.val
      exact div_le_self b.side.property.le (Nat.one_le_cast.2 hm)
    have hSmall : w * r < r := mul_lt_of_lt_one_left hr (hwHalf.trans (by norm_num))
    change w * r / 2 < b.side.val / 2
    exact div_lt_div_of_pos_right (hSmall.trans_le hWidth) (by norm_num)
  have hReg : ∀ j, goodSiteOscillationCutoff reg j < b.side.val / 2 := by
    have hPow {s : ℝ} (hs : 0 ≤ s) : reg ^ s ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (Interaction.scatteringLength_pos _).le hu.le hs
    intro j
    cases j
    · change reg ^ (1 / 16 : ℝ) / 10 < b.side.val / 2
      linarith only [hPow (s := 1 / 16) (by norm_num), hL]
    · change reg ^ (4 / 5 : ℝ) < b.side.val / 2
      linarith only [hPow (s := 4 / 5) (by norm_num), hL]
  have hClear : clearance ≤ r := by
    have hClear₁ : clearance ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow
        (Interaction.scatteringLength_pos (W i)).le hu.le (by norm_num : 0 ≤ (1 / 16 : ℝ))
    exact hClear₁.trans hr₁
  have hVolume : V = a ^ 3 := by
    change (volume : Measure (Torus b.side)).real (torusTerminalCube b.side site w cell) = a ^ 3
    rw [Measure.real_def, volume_torusTerminalCube b.side hm hn site cell hw₀.le hwHalf.le,
      ENNReal.toReal_ofReal (pow_nonneg (torusTerminalCubeWidth_pos b.side hm hn hwHalf).le _)]
  have hVolumeLo : (t₀ ^ 2 * r / 4) ^ 3 ≤ V := hVolLo.trans hVolume.symm.le
  have hV : 0 < V := (by positivity : 0 < (t₀ ^ 2 * r / 4) ^ 3).trans_le hVolumeLo
  have hα := roundedWarmCandidateMarkRate_pos hη k
  let mark : Icc (0 : ℝ) 1 := ⟨α, hα.le, roundedWarmCandidateMarkRate_le_one hη₁ k⟩
  have hVar := hVariance hrLo hβ.le hVolumeLo hρBound.le
  have hMark : 2 * (halfPieces k : ℝ) * α * b.density ≤ 4 * η := by
    have hP₀ : (halfPieces k : ℝ) ≠ 0 := (by unfold halfPieces; positivity : 0 < (halfPieces k : ℝ)).ne'
    rw [show 2 * (halfPieces k : ℝ) * α = 2 * η by
      dsimp only [α, roundedWarmCandidateMarkRate]
      field_simp]
    simpa only [show 2 * η * 2 = 4 * η by ring] using
      mul_le_mul_of_nonneg_left hρBound.le (by positivity : 0 ≤ 2 * η)
  have hCount := hPop L mesh hn hVolLo ha site cell
  have hMean := wholePeriodCanonicalCandidateTerminalMass_div_volume_ge b (W i) (τ i) k hPartition
    hm hn site cell reg clearance cap cap hw₀.le hwHalf.le hRPos.le hSideR hR hRr hPair hClear hReg mark hα target hV
  change canonicalTerminalLongCountDeviation b (W i) (τ i) U (halfPieces k) target < δ at hCount
  change Real.sqrt (b.density / (α * V)) ≤ δ at hVar
  change target - (canonicalTerminalLongCountDeviation b (W i) (τ i) U (halfPieces k) target +
      Real.sqrt (b.density / (α * V)) + 2 * (halfPieces k : ℝ) * α * b.density) -
    warmTransportCanonicalTerminalDiameterCost b (W i) (τ i) k U R -
    target * warmTransportCanonicalSiteFailure b (W i) (τ i) k r reg clearance cap cap (torusMeshCenter b.side site) ≤ _ at hMean
  linarith only [hCount, hMean, hVar, hMark]

end
end BoseEinstein
