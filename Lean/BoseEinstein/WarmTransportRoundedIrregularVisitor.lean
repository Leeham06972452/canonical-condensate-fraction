import BoseEinstein.WarmTransportFreeIrregularVisitorBound
import BoseEinstein.WarmTransportRoundedCandidateMean

/-! Ordered one-site visiting irregularity under first factorial control. -/

namespace BoseEinstein

open MeasureTheory Filter Set GoodSiteRouting
open OAI.HardSphere
open scoped ENNReal Classical Topology

noncomputable section

/-- Visiting irregularity is small uniformly over the sites of the
physical rounded warm mesh. -/
def RoundedWarmIrregularVisitorAt (b : Box) (v : Interaction) (τ : Temperature)
    (base : ℕ) (nominal budget : ℝ) : Prop :=
  ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal b.side.val),
    ∀ site : Child mesh.siteCount,
      let r := torusMeshWidth b.side mesh.siteCount
      (canonicalLoopMeasure b v τ).real {p |
        WarmTransportHalfRegularFail b τ r v.scatteringLength (torusMeshCenter b.side site) p} ≤ budget

set_option maxHeartbeats 1600000 in
/-- A polynomial coefficient in the degree-one canonical half-path
domination suffices for the ordered visiting-irregular site estimate.
The free Wiener loss absorbs every fixed power of the dilution scale. -/
theorem eventually_roundedWarmIrregularVisitor_of_factorial
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hbase : 1 < base) {ε : ℝ} (hε : 0 < ε)
    (hDom : ∃ (C : ℝ) (p : ℝ), 0 ≤ C ∧
      ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
        let b := scaledBox (hρ i) box
        let w := v.densityDilation (hρ i)
        let τ := densityDilationTemperature (hρ i) (T i)
        canonicalHalfFactorialPathMeasure b w τ 1 ≤
          ENNReal.ofReal (C * w.scatteringLength ^ (-p)) •
            freePathLaw 1 b.side (τ.val⁻¹ / 2)) :
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
      RoundedWarmIrregularVisitorAt (scaledBox (hρ i) b) (v.densityDilation (hρ i))
        (densityDilationTemperature (hρ i) (T i)) base nominal ε := by
  obtain ⟨C, p, hC, hDom⟩ := hDom
  let τ (i : ℕ) := densityDilationTemperature (hρ i) (T i)
  let W (i : ℕ) := v.densityDilation (hρ i)
  let u (i : ℕ) := (W i).scatteringLength
  let t (i : ℕ) := (τ i).val⁻¹ / 2
  let tMax := (idealTemperature 1 * θ)⁻¹
  have htMax : 0 < tMax := inv_pos.mpr (mul_pos (idealTemperature_pos one_pos) hθ)
  have ht : Tendsto t atTop (𝓝 (tMax / 2)) :=
    (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).1.div_const 2
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [u, W, Interaction.scatteringLength_densityDilation, zero_mul, Function.comp_apply] using
      h.mul_const v.scatteringLength
  have huPos (i : ℕ) : 0 < u i := Interaction.scatteringLength_pos (W i)
  have huRight : Tendsto u atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall huPos⟩
  obtain ⟨K, hK, hFree⟩ := exists_eventually_freePathLaw_warmTransportIrregularVisitorEvent_le htMax (p + 1)
  have hBase : 0 < base := zero_lt_one.trans hbase
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with nominal hNom
  let RMax := (base : ℝ) * nominal
  let A := 2 * C * (K * (200 * RMax + 3) ^ 3)
  have hRMax : 0 ≤ RMax := by dsimp only [RMax]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hSmall : ∀ᶠ i in atTop, A * u i < ε := by
    have h : Tendsto (fun i ↦ A * u i) atTop (𝓝 0) := by simpa only [mul_zero] using hu.const_mul A
    exact h.eventually_lt_const hε
  have hTime := ht.eventually_lt_const (show tMax / 2 < tMax by linarith only [htMax])
  filter_upwards [hDom, hTime, huRight.eventually hFree, hSmall]
    with i hDom htMax' hFree hSmall
  have hSide := tendsto_atTop.1 ((tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))) 1
  filter_upwards [hDom, hSide] with box hDom hSide
  let b := scaledBox (hρ i) box
  intro L mesh site r
  have hr : r ∈ Ico nominal RMax := by
    change torusMeshWidth b.side mesh.siteCount ∈ Ico nominal RMax
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem
  have hr₁ := hNom.trans hr.1
  have hr₀ : 0 ≤ r := zero_le_one.trans hr₁
  have hm := mesh.siteCount_pos hBase
  have ht₀ : 0 < t i := div_pos (inv_pos.mpr (τ i).property) (by norm_num)
  have hW := hFree ht₀ htMax'.le b.side hSide hm hr₁ site
  let x := torusMeshCenter b.side site
  let M₀ : ℝ≥0∞ := ENNReal.ofReal (C * (u i) ^ (-p))
  let S₀ := K * (200 * r + 3) ^ 3 * (u i) ^ (p + 1)
  have hM₀ : 0 ≤ C * (u i) ^ (-p) := mul_nonneg hC (Real.rpow_nonneg (huPos i).le _)
  have hS₀ : 0 ≤ S₀ := by
    dsimp only [S₀]
    exact mul_nonneg (mul_nonneg hK (by positivity)) (Real.rpow_nonneg (huPos i).le _)
  have hK' := canonicalLoopMeasure_warmTransportHalfRegularFail_le_of_factorial b (W i) (τ i) r (u i) x M₀ hDom
  have hP := hK'.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hW))
  have hFin : 2 * (M₀ * ENNReal.ofReal S₀) ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hReal := ENNReal.toReal_mono hFin hP
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hM₀,
    ENNReal.toReal_ofReal hS₀] at hReal
  change (canonicalLoopMeasure b (W i) (τ i)).real {p | WarmTransportHalfRegularFail b (τ i) r (u i) x p} ≤ ε
  refine hReal.trans ?_
  have hPow : (u i) ^ (-p) * (u i) ^ (p + 1) = u i := by
    rw [← Real.rpow_add (huPos i), neg_add_cancel_left, Real.rpow_one]
  have hTerm : 2 * (C * (u i) ^ (-p) * S₀) = 2 * C * (K * (200 * r + 3) ^ 3) * u i := by
    change 2 * (C * (u i) ^ (-p) * (K * (200 * r + 3) ^ 3 * (u i) ^ (p + 1))) = _
    rw [show 2 * (C * (u i) ^ (-p) * (K * (200 * r + 3) ^ 3 * (u i) ^ (p + 1))) =
      2 * C * (K * (200 * r + 3) ^ 3) * ((u i) ^ (-p) * (u i) ^ (p + 1)) by ring, hPow]
  rw [hTerm]
  have hR : (200 * r + 3) ^ 3 ≤ (200 * RMax + 3) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hr.2]) 3
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hK) (by positivity)) (huPos i).le).trans hSmall.le

end
end BoseEinstein
