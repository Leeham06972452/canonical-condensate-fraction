import BoseEinstein.WarmTransportRetainedMean
import BoseEinstein.WarmTransportRoundedCandidateMean
import BoseEinstein.WarmTransportNominalSupportedMean

/-! The rounded warm retained mean with its physical selection loss. -/

namespace BoseEinstein

open MeasureTheory Set Filter MarkedSegment OAI.HardSphere
open scoped Classical ENNReal Topology

open private roundedWarmCandidateMarkRate_pos roundedWarmCandidateMarkRate_le_one
  from BoseEinstein.WarmTransportRoundedCandidateMean

noncomputable section

private def roundedWarmSelectionCap (base : ℕ) (nominal : ℝ) : ℕ :=
  ⌊((base : ℝ) * nominal) ^ 10⌋₊

/-- Use one auxiliary selection probability for every rounded mesh with the
same nominal width. The user-chosen upper budget can be arbitrarily small. -/
def roundedWarmSelectionProbability (base : ℕ) (nominal limit : ℝ) : ℝ :=
  min limit ((1 / 3) / (2 * (2 : ℝ) ^ (2 * roundedWarmSelectionCap base nominal)))

private theorem roundedWarmSelectionProbability_pos (base : ℕ) (nominal : ℝ)
    {limit : ℝ} (hLimit : 0 < limit) : 0 < roundedWarmSelectionProbability base nominal limit :=
  lt_min hLimit (by positivity)

/-- Quantitative retained mean on every admissible terminal cube of each
rounded mesh, with exact diameter and failed-site costs. -/
def RoundedWarmRetainedMeanBoundAt (b : Box) (v : Interaction) (τ : Temperature)
    (β : ℝ) (base : ℕ) (nominal t₀ η δ limit : ℝ) : Prop :=
  ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal b.side.val),
    let r := torusMeshWidth b.side mesh.siteCount
    let w := t₀ ^ (1 / 4 : ℝ)
    let k := ⌊t₀ * r ^ 2 / β⌋₊
    let R := w * r / 2
    let u := v.scatteringLength
    let clearance := u ^ (1 / 16 : ℝ)
    let cap := ⌊r ^ 10⌋₊
    let α := roundedWarmCandidateMarkRate η k
    let q := roundedWarmSelectionProbability base nominal limit
    let target := idealFraction 1 τ
    ∀ {n : ℕ}, 0 < n →
      let a := torusTerminalCubeWidth b.side mesh.siteCount n w
      (t₀ ^ 2 * r / 4) ^ 3 ≤ a ^ 3 → 2 * a ≤ t₀ ^ 2 * r →
      ∀ (site : Fin 3 → Fin mesh.siteCount) (cell : Fin 3 → Fin n),
        let U := torusTerminalCube b.side site w cell
        |(wholePeriodCanonicalTerminalDeletion b τ k v r u clearance cap cap α q
            (torusMeshCell b.side site) U univ).toReal / (volume : Measure (Torus b.side)).real U - target| ≤
          2 * δ + 4 * η + warmTransportCanonicalTerminalDiameterCost b v τ k U R +
            target * warmTransportCanonicalSiteFailure b v τ k r u clearance cap cap (torusMeshCenter b.side site) +
            6 * q * (target + δ)

set_option maxHeartbeats 2400000 in
/-- The physical warm retained mean has the canonical population and marking
budget and the exact selection loss, uniformly under the original rounded
ordering in nominal width, dilution, and thermodynamic volume. -/
theorem exists_eventually_roundedWarmRetainedMeanBound
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hbase : 1 < base) :
    ∃ tMax > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) tMax, ∀ {η δ limit : ℝ},
      0 < η → η ≤ 1 → 0 < δ → 0 < limit →
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
        RoundedWarmRetainedMeanBoundAt (scaledBox (hρ i) b) (v.densityDilation (hρ i))
          (densityDilationTemperature (hρ i) (T i)) (scaledInverseTemperature (ρ i) (T i))
          base nominal t₀ η δ limit := by
  obtain ⟨spread, hSpread, hSupport⟩ :=
    exists_eventually_roundedWarmWholePeriodSupportedMean_of_nominalBudget v ρ T hρ hρ₀ hθ hWarm hbase
  refine ⟨min spread ((1 / 8 : ℝ) ^ 4), lt_min hSpread (by positivity), ?_⟩
  intro t₀ ht₀ η δ limit hη hη₁ hδ hLimit
  have htSupport : t₀ ∈ Ioo (0 : ℝ) spread := ⟨ht₀.1, (lt_min_iff.mp ht₀.2).1⟩
  have htSmall : t₀ < (1 / 8 : ℝ) ^ 4 := (lt_min_iff.mp ht₀.2).2
  have hTrim : t₀ ^ (1 / 4 : ℝ) < 1 / 8 := by
    have h := Real.rpow_lt_rpow ht₀.1.le htSmall (by norm_num : 0 < (1 / 4 : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)] at h
    norm_num at h
    exact h
  let ε (nominal : ℝ) := (roundedWarmSelectionProbability base nominal limit) ^ (4 * (roundedWarmSelectionCap base nominal + 1))
  have hε (nominal : ℝ) : 0 < ε nominal := pow_pos (roundedWarmSelectionProbability_pos base nominal hLimit) _
  have hMean := hSupport t₀ htSupport ε fun nominal _ ↦ hε nominal
  have hPop := eventually_canonicalWarmLongPopulationDeviation_all_roundedMeshes v ρ T
    hρ hρ₀ hθ hθ₁ hWarm hbase ht₀.1 hTrim hδ
  have hLower := eventually_roundedWarmCandidateMeanReduction v ρ T
    hρ hρ₀ hθ hθ₁ hWarm hbase ht₀.1 hTrim hη hη₁ hδ
  have hPartitions := (eventually_volumeThenDilute ρ).1
    (eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρ₀)
  have hDilute := eventually_confinementRange_densityDilation_le v ρ hρ hρ₀
  have huLimit : Tendsto (fun i ↦ (v.densityDilation (hρ i)).scatteringLength) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [Interaction.scatteringLength_densityDilation, zero_mul, Function.comp_apply] using
      h.mul_const v.scatteringLength
  have hb : 0 < base := zero_lt_one.trans hbase
  filter_upwards [hMean, hPop, hLower, eventually_ge_atTop (1 : ℝ)] with nominal hMean hPop hLower hNominal
  filter_upwards [hMean, hPop, hLower, hPartitions, hDilute, huLimit.eventually_lt_const one_pos]
    with i hMean hPop hLower hPart hRange hu
  filter_upwards [hMean, hPop, hLower, hPart] with box hMean hPop hLower hPart
  let b := scaledBox (hρ i) box
  let W := v.densityDilation (hρ i)
  let τ := densityDilationTemperature (hρ i) (T i)
  intro L mesh r w k R reg clearance cap α q target n hn a ha₀ ha₁ site cell U
  let V := (volume : Measure (Torus b.side)).real U
  let center := torusMeshCenter b.side site
  let D := warmTransportCanonicalTerminalDiameterCost b W τ k U R
  let S := warmTransportCanonicalSiteFailure b W τ k r reg clearance cap cap center
  let cost := 2 * δ + 4 * η + D + target * S
  have hrLo : nominal ≤ r := by
    change nominal ≤ torusMeshWidth b.side mesh.siteCount
    rw [mesh.torusMeshWidth_siteCount hb]
    exact mesh.fineSide_mem.1
  have hr : 0 < r := zero_lt_one.trans_le (hNominal.trans hrLo)
  have hRng : confinementRange W ≤ r := by
    have hReg : reg ^ (4 / 5 : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow
        (Interaction.scatteringLength_pos W).le hu.le (by norm_num : 0 ≤ (4 / 5 : ℝ))
    exact hRange.trans (hReg.trans (hNominal.trans hrLo))
  have hq : 0 < q := roundedWarmSelectionProbability_pos base nominal hLimit
  let capMax := roundedWarmSelectionCap base nominal
  have hCap : cap ≤ capMax := by
    have hrHi : r ≤ (base : ℝ) * nominal := by
      change torusMeshWidth b.side mesh.siteCount ≤ _
      rw [mesh.torusMeshWidth_siteCount hb]
      exact mesh.fineSide_mem.2.le
    exact Nat.floor_mono (pow_le_pow_left₀ hr.le hrHi 10)
  have hQCap : q ≤ (1 / 3) / (2 * (2 : ℝ) ^ (2 * capMax)) := min_le_right _ _
  have hTwo (a : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ a := one_le_pow₀ (by norm_num)
  have hqHalf : q ≤ 1 / 2 := by
    refine hQCap.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    have h := hTwo (2 * capMax)
    linarith only [h]
  have hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3 := by
    have hExp : 2 * cap ≤ 2 * capMax := Nat.mul_le_mul_left _ hCap
    have hPow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hExp
    have hCap' := (le_div_iff₀ (by positivity : 0 < 2 * (2 : ℝ) ^ (2 * capMax))).mp hQCap
    rw [mul_comm] at hCap'
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by norm_num)) hq.le).trans hCap'
  have hScale : ε nominal ≤ q ^ (4 * (cap + 1)) :=
    pow_le_pow_of_le_one hq.le (hqHalf.trans (by norm_num)) (Nat.mul_le_mul_left _ (Nat.succ_le_succ hCap))
  have hm := mesh.siteCount_pos hb
  have hw₀ : 0 ≤ w := (Real.rpow_pos_of_pos ht₀.1 _).le
  have hwHalf : w < 1 / 2 := hTrim.trans (by norm_num)
  have hV : 0 < V := by
    change 0 < (volume : Measure (Torus b.side)).real (torusTerminalCube b.side site w cell)
    rw [Measure.real_def, volume_torusTerminalCube b.side hm hn site cell hw₀ hwHalf.le,
      ENNReal.toReal_ofReal (pow_nonneg (torusTerminalCubeWidth_pos b.side hm hn hwHalf).le _)]
    exact pow_pos (torusTerminalCubeWidth_pos b.side hm hn hwHalf) _
  have hα : 0 < α := roundedWarmCandidateMarkRate_pos hη k
  have hα₁ : α ≤ 1 := roundedWarmCandidateMarkRate_le_one hη₁ k
  have hHome := measurableSet_torusMeshCell b.side site
  have hU := measurableSet_torusTerminalCube b.side site w cell
  have hPop := hPop L mesh hn ha₀ ha₁ site cell
  have hCandidateUpper := wholePeriodCanonicalCandidateTerminalMass_div_volume_le b τ k W r reg clearance cap cap
    hPart hα hα₁ (torusMeshCell b.side site) U hHome hU hV target
  have hCandidateLower := hLower L mesh hn ha₀ ha₁ site cell
  have hSelected := abs_wholePeriodCanonicalTerminalDeletion_div_volume_sub_le b τ k W r reg clearance cap cap
    hPart hα hα₁ (torusMeshCell b.side site) U hHome hU hRng hr.le (hε nominal) hq hqHalf hScale hSmall
    (fun x ↦ hMean L mesh x x) target cost δ hV (by linarith only [hCandidateLower])
      (hCandidateUpper.trans (add_le_add_right hPop.le target))
  have hD₀ : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ div_nonneg ENNReal.toReal_nonneg hV.le
  have hS₀ : 0 ≤ S := ENNReal.toReal_nonneg
  have ht : 0 ≤ target := idealFraction_nonneg 1 τ
  have hCost : δ ≤ cost + 6 * q * (target + δ) := by
    dsimp only [cost]
    nlinarith only [hδ, hη, hD₀, mul_nonneg ht hS₀, show 0 ≤ 6 * q * (target + δ) by positivity]
  exact hSelected.trans (max_eq_right hCost).le

end
end BoseEinstein
