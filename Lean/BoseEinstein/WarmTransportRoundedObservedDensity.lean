import BoseEinstein.WarmTransportObservedDensity
import BoseEinstein.WarmTransportRoundedRetainedMean

/-! # Observed terminal density on the rounded warm hierarchy -/

namespace BoseEinstein

open Filter MeasureTheory Set MarkedSegment OAI.HardSphere
open scoped ENNReal Topology Classical

open private roundedWarmCandidateMarkRate_pos roundedWarmCandidateMarkRate_le_one
  exists_eventually_roundedWarmCandidateVariance from BoseEinstein.WarmTransportRoundedCandidateMean
open private roundedWarmSelectionCap roundedWarmSelectionProbability_pos from BoseEinstein.WarmTransportRoundedRetainedMean

noncomputable section

/-- The same nominal selection probability and supported-mean error
work for every mesh in the rounded width interval. -/
theorem roundedWarmSelectionScales (base : ℕ) (nominal limit r : ℝ) (hLimit : 0 < limit)
    (hr : 0 ≤ r) (hR : r ≤ (base : ℝ) * nominal) :
    let q := roundedWarmSelectionProbability base nominal limit
    let error := q ^ (4 * (roundedWarmSelectionCap base nominal + 1))
    let cap := ⌊r ^ 10⌋₊
    0 < q ∧ q ≤ 1 / 2 ∧ 0 < error ∧ error ≤ q ^ (4 * (cap + 1)) ∧
      2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3 := by
  intro q error cap
  have hq : 0 < q := roundedWarmSelectionProbability_pos base nominal hLimit
  let capMax := roundedWarmSelectionCap base nominal
  have hCap : cap ≤ capMax := Nat.floor_mono (pow_le_pow_left₀ hr hR 10)
  have hQCap : q ≤ (1 / 3) / (2 * (2 : ℝ) ^ (2 * capMax)) := min_le_right _ _
  have hqHalf : q ≤ 1 / 2 := by
    refine hQCap.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    have h : 1 ≤ (2 : ℝ) ^ (2 * capMax) := one_le_pow₀ (by norm_num)
    linarith only [h]
  have hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3 := by
    have hPow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.mul_le_mul_left 2 hCap)
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (2 : ℝ) ^ (2 * capMax))).mp hQCap
    rw [mul_comm] at h
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by norm_num)) hq.le).trans h
  exact ⟨hq, hqHalf, pow_pos hq _, pow_le_pow_of_le_one hq.le (hqHalf.trans (by norm_num))
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ hCap)), hSmall⟩

/-- The terminal (L^1) estimate is under the actual selected physical
probability, with the same marking and selection scales for all cells. -/
def RoundedWarmObservedDensityBoundAt (b : Box) (v : Interaction) (τ : Temperature)
    (β : ℝ) (base : ℕ) (nominal t₀ η limit : ℝ)
    (loss : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal b.side.val),
    let r := torusMeshWidth b.side mesh.siteCount
    let w := t₀ ^ (1 / 4 : ℝ)
    let k := ⌊t₀ * r ^ 2 / β⌋₊
    let u := v.scatteringLength
    let clearance := u ^ (1 / 16 : ℝ)
    let cap := ⌊r ^ 10⌋₊
    let α := roundedWarmCandidateMarkRate η k
    let q := roundedWarmSelectionProbability base nominal limit
    let target := idealFraction 1 τ
    let law := warmTransportClosedEnvironmentMeasure b τ k v r u clearance cap cap α q
    IsProbabilityMeasure law ∧
      ∀ {n : ℕ}, 0 < n →
        let a := torusTerminalCubeWidth b.side mesh.siteCount n w
        (t₀ ^ 2 * r / 4) ^ 3 ≤ a ^ 3 → 2 * a ≤ t₀ ^ 2 * r →
        ∀ (site : Fin 3 → Fin mesh.siteCount) (cell : Fin 3 → Fin n),
          let U := torusTerminalCube b.side site w cell
          let observed := warmTransportEnvironmentObservedTerminalCount b τ k r (torusMeshCell b.side site) U
          let siteFail := warmTransportCanonicalSiteFailure b v τ k r u clearance cap cap (torusMeshCenter b.side site)
          let diameter := warmTransportCanonicalTerminalDiameterCost b v τ k U (w * r / 2)
          (∫ z, |(observed z).toReal / (α * (volume : Measure (Torus b.side)).real U) - target| ∂law) ≤
            loss q target siteFail diameter

set_option maxHeartbeats 2600000 in
/-- The physical population, retention, and nominal edge budgets give
the observed (L^1) estimate on all actual terminal cubes. -/
theorem exists_eventually_roundedWarmObservedDensityBound
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hbase : 1 < base) :
    ∃ tMax > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) tMax, ∀ {η δ limit : ℝ},
      0 < η → η ≤ 1 → 0 < δ → 0 < limit →
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
        RoundedWarmObservedDensityBoundAt (scaledBox (hρ i) b) (v.densityDilation (hρ i))
          (densityDilationTemperature (hρ i) (T i)) (scaledInverseTemperature (ρ i) (T i))
          base nominal t₀ η limit
          (fun q target siteFail diameter ↦ 6 * δ + 12 * η + diameter + target * siteFail + 6 * q * (target + δ)) := by
  obtain ⟨spread, hSpread, hSupport⟩ :=
    exists_eventually_roundedWarmWholePeriodSupportedMean_of_nominalBudget v ρ T hρ hρ₀ hθ hWarm hbase
  obtain ⟨retainMax, hRetainMax, hRetained⟩ :=
    exists_eventually_roundedWarmRetainedMeanBound v ρ T hρ hρ₀ hθ hθ₁ hWarm hbase
  let tMax := min spread (min retainMax ((1 / 8 : ℝ) ^ 4))
  refine ⟨tMax, lt_min hSpread (lt_min hRetainMax (by positivity)), ?_⟩
  intro t₀ ht₀ η δ limit hη hη₁ hδ hLimit
  have htSpread : t₀ ∈ Ioo (0 : ℝ) spread := ⟨ht₀.1, (lt_min_iff.mp ht₀.2).1⟩
  have htRetain : t₀ ∈ Ioo (0 : ℝ) retainMax := ⟨ht₀.1, (lt_min_iff.mp (lt_min_iff.mp ht₀.2).2).1⟩
  have htSmall : t₀ < (1 / 8 : ℝ) ^ 4 := (lt_min_iff.mp (lt_min_iff.mp ht₀.2).2).2
  have hTrim : t₀ ^ (1 / 4 : ℝ) < 1 / 8 := by
    have h := Real.rpow_lt_rpow ht₀.1.le htSmall (by norm_num : 0 < (1 / 4 : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)] at h
    norm_num at h
    exact h
  let error (nominal : ℝ) :=
    (roundedWarmSelectionProbability base nominal limit) ^ (4 * (roundedWarmSelectionCap base nominal + 1))
  have hError (nominal : ℝ) : 0 < error nominal :=
    pow_pos (roundedWarmSelectionProbability_pos base nominal hLimit) _
  have hMean := hSupport t₀ htSpread error fun nominal _ ↦ hError nominal
  have hRet := hRetained t₀ htRetain hη hη₁ hδ hLimit
  have hPop := eventually_canonicalWarmLongPopulationDeviation_all_roundedMeshes v ρ T hρ hρ₀ hθ hθ₁ hWarm
    hbase ht₀.1 hTrim hδ
  have hPart := (eventually_volumeThenDilute ρ).1
    (eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρ₀)
  have hRange := eventually_confinementRange_densityDilation_le v ρ hρ hρ₀
  let W (i : ℕ) := v.densityDilation (hρ i)
  let τ (i : ℕ) := densityDilationTemperature (hρ i) (T i)
  let β (i : ℕ) := scaledInverseTemperature (ρ i) (T i)
  let β₀ := (4 * Real.pi) / (idealTemperature 1 * θ)
  let βMin := β₀ / 2
  have hβ₀ : 0 < β₀ := div_pos (by positivity) (mul_pos (idealTemperature_pos one_pos) hθ)
  have hβMin : 0 < βMin := half_pos hβ₀
  have hβLimit : Tendsto β atTop (𝓝 β₀) :=
    (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).2
  have huLimit : Tendsto (fun i ↦ (W i).scatteringLength) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [W, Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const v.scatteringLength
  obtain ⟨rMin, hrMin, hVariance⟩ := exists_eventually_roundedWarmCandidateVariance ht₀.1 hβMin hη hδ
  have hb : 0 < base := zero_lt_one.trans hbase
  filter_upwards [hMean, hRet, hPop, eventually_ge_atTop rMin] with nominal hMean hRet hPop hNominal
  filter_upwards [hMean, hRet, hPop, hPart, hRange, hβLimit.eventually_const_lt (half_lt_self hβ₀),
    huLimit.eventually_lt_const one_pos] with i hMean hRet hPop hPart hRange hβ hu
  have hDensity : ∀ᶠ b in thermodynamic (ρ i), (scaledBox (hρ i) b).density ≤ (2 : ℝ) :=
    ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_le_const (by norm_num)
  filter_upwards [hMean, hRet, hPop, hPart, hDensity] with box hMean hRet hPop hPart hDensity
  let B := scaledBox (hρ i) box
  intro L mesh r w k u clearance cap α q target law
  have hrBand : r ∈ Ico nominal ((base : ℝ) * nominal) := by
    change torusMeshWidth B.side mesh.siteCount ∈ _
    rw [mesh.torusMeshWidth_siteCount hb]
    exact mesh.fineSide_mem
  have hrLo : rMin ≤ r := hNominal.trans hrBand.1
  have hr₁ := hrMin.trans hrLo
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  obtain ⟨hq, hqHalf, hε, hScale, hSmall⟩ :=
    roundedWarmSelectionScales base nominal limit r hLimit hr.le hrBand.2.le
  have hRng : confinementRange (W i) ≤ r := by
    have hReg : u ^ (4 / 5 : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (Interaction.scatteringLength_pos (W i)).le
        hu.le (by norm_num : 0 ≤ (4 / 5 : ℝ))
    exact hRange.trans (hReg.trans hr₁)
  have hα := roundedWarmCandidateMarkRate_pos hη k
  have hα₁ := roundedWarmCandidateMarkRate_le_one hη₁ k
  let mark : Icc (0 : ℝ) 1 := ⟨α, hα.le, hα₁⟩
  have hDiag := fun x ↦ hMean L mesh x x
  refine ⟨isProbabilityMeasure_warmTransportClosedEnvironmentMeasure B (τ i) k (W i) r u clearance cap cap
    hPart hRng hr.le hα.le hα₁ hε hq hqHalf hScale hSmall hDiag, ?_⟩
  intro n hn a haLo haHi site cell U obs siteFail diameter
  let V := (volume : Measure (Torus B.side)).real U
  have hm := mesh.siteCount_pos hb
  have hw₀ : 0 ≤ w := (Real.rpow_pos_of_pos ht₀.1 _).le
  have hwHalf : w < 1 / 2 := hTrim.trans (by norm_num)
  have hVolume : V = a ^ 3 := by
    change (volume : Measure (Torus B.side)).real (torusTerminalCube B.side site w cell) = a ^ 3
    rw [Measure.real_def, volume_torusTerminalCube B.side hm hn site cell hw₀ hwHalf.le,
      ENNReal.toReal_ofReal (pow_nonneg (torusTerminalCubeWidth_pos B.side hm hn hwHalf).le _)]
  have hVLo : (t₀ ^ 2 * r / 4) ^ 3 ≤ V := haLo.trans hVolume.symm.le
  have hV : 0 < V := pow_pos (div_pos (mul_pos (sq_pos_of_pos ht₀.1) hr) (by norm_num)) 3 |>.trans_le hVLo
  have hVar := hVariance hrLo hβ.le hVLo hDensity
  have hMark : 2 * (halfPieces k : ℝ) * α * B.density ≤ 4 * η := by
    have hP₀ : (halfPieces k : ℝ) ≠ 0 := (by unfold halfPieces; positivity : 0 < (halfPieces k : ℝ)).ne'
    rw [show 2 * (halfPieces k : ℝ) * α = 2 * η by dsimp only [α, roundedWarmCandidateMarkRate]; field_simp]
    simpa only [show 2 * η * 2 = 4 * η by ring] using mul_le_mul_of_nonneg_left hDensity (by positivity : 0 ≤ 2 * η)
  have hHome := measurableSet_torusMeshCell B.side site
  have hU := measurableSet_torusTerminalCube B.side site w cell
  have hEligible := integral_abs_canonicalTerminalEligibleDensity_sub_le B (W i) (τ i) hPart hU hV
    (show halfPieces k ≤ halfPieces k from le_rfl) mark hα target
  have hPop' := hPop L mesh hn haLo haHi site cell
  change canonicalTerminalLongCountDeviation B (W i) (τ i) U (halfPieces k) target < δ at hPop'
  change Real.sqrt (B.density / (α * V)) ≤ δ at hVar
  change _ ≤ canonicalTerminalLongCountDeviation B (W i) (τ i) U (halfPieces k) target +
    Real.sqrt (B.density / (α * V)) + 2 * (halfPieces k : ℝ) * α * B.density at hEligible
  have hRet' := hRet L mesh hn haLo haHi site cell
  let D := 2 * δ + 4 * η + diameter + target * siteFail + 6 * q * (target + δ)
  have hDeficit : target - D ≤
      (wholePeriodCanonicalTerminalDeletion B (τ i) k (W i) r u clearance cap cap α q
        (torusMeshCell B.side site) U univ).toReal / V := by
    apply (sub_le_comm).1
    simpa only [neg_sub] using (neg_le_abs _).trans hRet'
  have hL1 := integral_abs_warmTransportObservedDensity_sub_le B (τ i) k (W i) r u clearance cap cap
    hPart mark hα hHome hU hRng hr.le hε hq hqHalf hScale hSmall hDiag hV
    (eligibleError := 2 * δ + 4 * η) (by linarith only [hEligible, hPop', hVar, hMark]) hDeficit
  exact hL1.trans (by dsimp only [D]; linarith)

end
end BoseEinstein
