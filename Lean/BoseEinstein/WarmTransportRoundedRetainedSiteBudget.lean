import BoseEinstein.WarmTransportRoundedRetainedMean
import BoseEinstein.WarmTransportRoundedDiameterCost

/-! The rounded warm retained mean with only the site failure budget left. -/

namespace BoseEinstein

open Filter MeasureTheory Set MarkedSegment
open scoped ENNReal Topology Classical

noncomputable section

/-- Every terminal cube in the rounded mesh has the required retained
mean precision up to the probability of failed local tests. -/
def RoundedWarmRetainedSiteBudgetAt (b : Box) (v : Interaction) (τ : Temperature)
    (β : ℝ) (base : ℕ) (nominal t₀ η limit tolerance : ℝ) : Prop :=
  ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal b.side.val),
    let r := torusMeshWidth b.side mesh.siteCount
    let w := t₀ ^ (1 / 4 : ℝ)
    let k := ⌊t₀ * r ^ 2 / β⌋₊
    let u := v.scatteringLength
    let clearance := u ^ (1 / 16 : ℝ)
    let cap := ⌊r ^ 10⌋₊
    let α := roundedWarmCandidateMarkRate η k
    let q := roundedWarmSelectionProbability base nominal limit
    ∀ {n : ℕ}, 0 < n →
      let a := torusTerminalCubeWidth b.side mesh.siteCount n w
      (t₀ ^ 2 * r / 4) ^ 3 ≤ a ^ 3 → 2 * a ≤ t₀ ^ 2 * r →
      ∀ (site : Fin 3 → Fin mesh.siteCount) (cell : Fin 3 → Fin n),
        let U := torusTerminalCube b.side site w cell
        |(wholePeriodCanonicalTerminalDeletion b τ k v r u clearance cap cap α q
            (torusMeshCell b.side site) U univ).toReal / (volume : Measure (Torus b.side)).real U -
          idealFraction 1 τ| ≤
          tolerance + warmTransportCanonicalSiteFailure b v τ k r u clearance cap cap (torusMeshCenter b.side site)

set_option maxHeartbeats 1300000 in
/-- Choosing the physical mark, trim and selection scales makes the
population, diameter and selection contributions smaller than any
prescribed positive budget. -/
theorem exists_eventually_roundedWarmRetainedSiteBudget_of_diameter
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hbase : 1 < base)
    (hDiameter : ∃ (c C : ℝ), 0 < c ∧ 0 ≤ C ∧ ∀ {t₀ : ℝ}, 0 < t₀ →
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
        RoundedWarmDiameterCostAt (scaledBox (hρ i) b) (v.densityDilation (hρ i))
          (densityDilationTemperature (hρ i) (T i)) (scaledInverseTemperature (ρ i) (T i))
          base nominal t₀ (C * Real.exp (-c / Real.sqrt t₀))) {tolerance : ℝ} (hTolerance : 0 < tolerance) :
    ∃ η > (0 : ℝ), ∃ limit > (0 : ℝ), ∃ tMax > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) tMax,
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
        RoundedWarmRetainedSiteBudgetAt (scaledBox (hρ i) b) (v.densityDilation (hρ i))
          (densityDilationTemperature (hρ i) (T i)) (scaledInverseTemperature (ρ i) (T i))
          base nominal t₀ η limit tolerance := by
  obtain ⟨trimMax, hTrimMax, hRetained⟩ := exists_eventually_roundedWarmRetainedMeanBound
    v ρ T hρ hρ₀ hθ hθ₁ hWarm hbase
  obtain ⟨c, C, hc, _, hDiam⟩ := hDiameter
  let η := min (1 / 2 : ℝ) (tolerance / 16)
  let δ := tolerance / 8
  let limit := tolerance / (24 * (1 + δ))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hLimit : 0 < limit := by dsimp only [limit]; positivity
  have hTail : Tendsto (fun x : ℝ ↦ C * Real.exp (-x)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  obtain ⟨x₀, hTail⟩ := eventually_atTop.1 (hTail.eventually_lt_const (by positivity : 0 < tolerance / 4))
  let X := max 1 x₀
  have hX : 0 < X := zero_lt_one.trans_le (le_max_left _ _)
  let tMax := min trimMax (min ((1 / 8 : ℝ) ^ 4) ((c / X) ^ 2))
  refine ⟨η, hη, limit, hLimit, tMax, lt_min hTrimMax (lt_min (by positivity) (by positivity)), ?_⟩
  intro t₀ ht₀
  have htRetained : t₀ ∈ Ioo (0 : ℝ) trimMax := ⟨ht₀.1, (lt_min_iff.mp ht₀.2).1⟩
  have htTiny : t₀ < (c / X) ^ 2 := (lt_min_iff.mp (lt_min_iff.mp ht₀.2).2).2
  have htTrim : t₀ < (1 / 8 : ℝ) ^ 4 := (lt_min_iff.mp (lt_min_iff.mp ht₀.2).2).1
  have hTrim : t₀ ^ (1 / 4 : ℝ) < 1 / 8 := by
    have h := Real.rpow_lt_rpow ht₀.1.le htTrim (by norm_num : 0 < (1 / 4 : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)] at h
    norm_num at h
    exact h
  have η₁ : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hRoot : 0 < Real.sqrt t₀ := Real.sqrt_pos.mpr ht₀.1
  have hRootUpper : Real.sqrt t₀ ≤ c / X := (Real.sqrt_le_left (div_nonneg hc.le hX.le)).mpr htTiny.le
  have hLarge : x₀ ≤ c / Real.sqrt t₀ := (le_max_right _ _).trans
    ((le_div_iff₀ hRoot).mpr (by
      have h := (le_div_iff₀ hX).mp hRootUpper
      rwa [mul_comm]))
  have hDF := hDiam ht₀.1
  filter_upwards [hRetained t₀ htRetained hη η₁ hδ hLimit, hDF] with nominal hR hD
  filter_upwards [hR, hD] with i hR hD
  filter_upwards [hR, hD] with box hR hD
  let b := scaledBox (hρ i) box
  let W := v.densityDilation (hρ i)
  let τ := densityDilationTemperature (hρ i) (T i)
  intro L mesh r w k reg clearance cap α q n hn a ha₀ ha₁ site cell U
  let target := idealFraction 1 τ
  have ht : 0 ≤ target := idealFraction_nonneg 1 τ
  have ht₁ : target ≤ 1 := idealFraction_le_one zero_le_one τ
  have hS₀ : 0 ≤ warmTransportCanonicalSiteFailure b W τ k r reg clearance cap cap (torusMeshCenter b.side site) :=
    ENNReal.toReal_nonneg
  have hU := measurableSet_torusTerminalCube b.side site w cell
  have hm := mesh.siteCount_pos (zero_lt_one.trans hbase)
  have hw₀ : 0 ≤ w := (Real.rpow_pos_of_pos ht₀.1 _).le
  have hwHalf : w < 1 / 2 := hTrim.trans (by norm_num)
  have hVol : 0 < (volume : Measure (Torus b.side)).real U := by
    change 0 < (volume : Measure (Torus b.side)).real (torusTerminalCube b.side site w cell)
    rw [Measure.real_def, volume_torusTerminalCube b.side hm hn site cell hw₀ hwHalf.le,
      ENNReal.toReal_ofReal (pow_nonneg (torusTerminalCubeWidth_pos b.side hm hn hwHalf).le _)]
    exact pow_pos (torusTerminalCubeWidth_pos b.side hm hn hwHalf) _
  have hTail' : C * Real.exp (-c / Real.sqrt t₀) ≤ tolerance / 4 := by
    simpa only [neg_div] using (hTail _ hLarge).le
  have hDiamSmall := (hD L mesh hU hVol).trans hTail'
  have hR := hR L mesh hn ha₀ ha₁ site cell
  have hSiteTerm := mul_le_of_le_one_left hS₀ ht₁
  have hq : 0 ≤ q := (lt_min hLimit (by positivity) :
    0 < roundedWarmSelectionProbability base nominal limit).le
  have hqLimit : q ≤ limit := min_le_left _ _
  have hqTerm : 6 * q * (target + δ) ≤ tolerance / 4 := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hqLimit (by norm_num : 0 ≤ (6 : ℝ)))
      (add_le_add_left ht₁ δ) (add_nonneg ht hδ.le) (by positivity)
    refine h.trans_eq ?_
    dsimp only [limit]
    field_simp; ring
  have hηSmall : η ≤ tolerance / 16 := min_le_right _ _
  have hδEq : 2 * δ = tolerance / 4 := by dsimp only [δ]; ring
  linarith only [hR, hDiamSmall, hSiteTerm, hqTerm, hηSmall, hδEq]

end
end BoseEinstein
