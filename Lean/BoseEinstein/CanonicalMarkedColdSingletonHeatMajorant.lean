import BoseEinstein.CanonicalMarkedColdEndpointMajorant
import BoseEinstein.CanonicalMarkedColdHeatTraceClass

/-! # Physical singleton arcs tested with the localized Gaussian majorant -/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The localized heat kernel evaluated at the two physical singleton endpoints. -/
def coldSingletonLocalizedHeatTest (b : Box) (h : ℝ) (ψ : Torus b.side → ℝ)
    (p : LabelledEndpoints (b.withParticles 1)) : ℝ≥0∞ :=
  ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ (p.1 0) (p.2 0))

theorem measurable_coldSingletonLocalizedHeatTest (b : Box) (h : ℝ) {ψ : Torus b.side → ℝ}
    (hψ : Measurable ψ) : Measurable (coldSingletonLocalizedHeatTest b h ψ) := by
  let f : LabelledEndpoints (b.withParticles 1) → Torus b.side := (fun p ↦ p.1 0)
  let g : LabelledEndpoints (b.withParticles 1) → Torus b.side := (fun p ↦ p.2 0)
  have hf : Measurable f := (measurable_pi_apply 0).comp measurable_fst
  have hg : Measurable g := (measurable_pi_apply 0).comp measurable_snd
  have hLeft := (Real.continuous_sqrt.measurable.comp hψ).comp hf
  have hRight := (Real.continuous_sqrt.measurable.comp hψ).comp hg
  have hHeat := (measurable_freeTorusHeatKernel b.side (h + h)).ennreal_toReal.comp (hf.prodMk hg)
  exact ((hLeft.mul hHeat).mul hRight).ennreal_ofReal

/-- Integration against the actual removed-arc kernel commutes with the
nonnegative continuous Gram expansion of the endpoint majorant. -/
theorem lintegral_coldRemovedArcKernel_mul_localizedHeatTest_eq_feature
    (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a}) (s rest : ℝ) {h : ℝ} (hh : 0 < h)
    {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) :
    (∫⁻ p, canonicalColdRemovedArcKernel b m 1 a s rest p * coldSingletonLocalizedHeatTest b h ψ p
      ∂EndpointVolume (b.withParticles 1)) =
      ∫⁻ z : Torus b.side, ∫⁻ p, canonicalColdRemovedArcKernel b m 1 a s rest p *
        ENNReal.ofReal (coldLocalizedHeatFeature b.side h ψ (p.1 0) z *
          coldLocalizedHeatFeature b.side h ψ (p.2 0) z) ∂EndpointVolume (b.withParticles 1) := by
  let X := LabelledEndpoints (b.withParticles 1)
  let Y := Torus b.side
  let μ := EndpointVolume (b.withParticles 1)
  let ν : Measure Y := volume
  let K := canonicalColdRemovedArcKernel b m 1 a s rest
  let F (p : X) (z : Y) := coldLocalizedHeatFeature b.side h ψ (p.1 0) z *
    coldLocalizedHeatFeature b.side h ψ (p.2 0) z
  have hG : Measurable (fun q : Y × Y ↦ coldLocalizedHeatFeature b.side h ψ q.1 q.2) :=
    ((Real.continuous_sqrt.measurable.comp hψ).comp measurable_fst).mul
      (measurable_freeTorusHeatKernel b.side h).ennreal_toReal
  have hLeft : Measurable (fun q : X × Y ↦ (q.1.1 0, q.2)) :=
    ((measurable_pi_apply 0).comp measurable_fst.fst).prodMk measurable_snd
  have hRight : Measurable (fun q : X × Y ↦ (q.1.2 0, q.2)) :=
    ((measurable_pi_apply 0).comp measurable_fst.snd).prodMk measurable_snd
  have hF : Measurable (fun q : X × Y ↦ F q.1 q.2) :=
    (hG.comp hLeft).mul (hG.comp hRight)
  have hF₀ (p : X) (z : Y) : 0 ≤ F p z := by
    dsimp only [F, coldLocalizedHeatFeature]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)
      (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)
  have hRow (p : X) :
      coldSingletonLocalizedHeatTest b h ψ p = ∫⁻ z, ENNReal.ofReal (F p z) ∂ν := by
    unfold coldSingletonLocalizedHeatTest
    rw [coldLocalizedHeatKernel_eq_integral_feature_mul b.side hh ψ]
    exact ofReal_integral_eq_lintegral_ofReal
      (integrable_coldLocalizedHeatFeature_mul b.side hh ψ (p.1 0) (p.2 0))
      (Eventually.of_forall (hF₀ p))
  let W (q : X × Y) := K q.1 * ENNReal.ofReal (F q.1 q.2)
  have hW : Measurable W :=
    ((measurable_canonicalColdRemovedArcKernel b m 1 a s rest).comp measurable_fst).mul hF.ennreal_ofReal
  calc
    _ = ∫⁻ p, ∫⁻ z, W (p, z) ∂ν ∂μ := by
      apply lintegral_congr
      intro p
      rw [hRow]
      have hm : Measurable (fun z : Y ↦ ENNReal.ofReal (F p z)) :=
        (hF.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
      exact (lintegral_const_mul (K p) hm).symm
    _ = ∫⁻ q, W q ∂μ.prod ν := (lintegral_prod _ hW.aemeasurable).symm
    _ = _ := lintegral_prod_symm' _ hW

set_option maxHeartbeats 1300000 in
/-- A physical bridge majorized by a scaled localized heat kernel gives
an upper bound by the integrated singleton Gram tests. The factor for
the single labelled selection and the actual partition function remain
explicit. -/
theorem lintegral_canonicalMarkedColdSingletonWeight_le_localizedHeatFeature
    (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature) (α : Icc (0 : ℝ) 1)
    (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹ / 2)
    {w : ConfigurationPath 1 b.side → ℝ≥0∞} (hw : Measurable w) (q : ℝ≥0∞)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ)
    (hU : ∀ p, bridgeEndpointKernel (b.withParticles 1) s w p ≤ q * coldSingletonLocalizedHeatTest b h ψ p) :
    let B := b.withParticles (m + 1)
    let z₀ := (ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T))⁻¹
    (∫⁻ p, ∑ J ∈ (Finset.univ : Finset (Fin B.particles)).powersetCard 1,
        ∏ i ∈ J, w (MarkedSegment.singleSegment (canonicalMarkedColdArm B T s hs hShort false p) i)
      ∂canonicalMarkedLoopMeasure B (.hardSphere a) T α) ≤
      q * (((m + 1 : ℕ) : ℝ≥0∞) * z₀) *
        ∫⁻ z : Torus b.side, ∫⁻ p, canonicalColdRemovedArcKernel b m 1 a s (T.val⁻¹ - s) p *
          ENNReal.ofReal (coldLocalizedHeatFeature b.side h ψ (p.1 0) z *
            coldLocalizedHeatFeature b.side h ψ (p.2 0) z) ∂EndpointVolume (b.withParticles 1) := by
  intro B z₀
  let K := canonicalColdRemovedArcKernel b m 1 a s (T.val⁻¹ - s)
  let V := coldSingletonLocalizedHeatTest b h ψ
  have hK := measurable_canonicalColdRemovedArcKernel b m 1 a s (T.val⁻¹ - s)
  have hV := measurable_coldSingletonLocalizedHeatTest b h hψ
  have h := lintegral_canonicalMarkedColdUnorderedWeight_le_endpointMajorant b m 1 a T α s hs hShort hw
    (fun p ↦ q * V p) hU
  dsimp only at h
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, Nat.descFactorial_one, Fin.prod_univ_one] at h
  refine h.trans_eq ?_
  rw [← lintegral_coldRemovedArcKernel_mul_localizedHeatTest_eq_feature b m a s (T.val⁻¹ - s) hh hψ]
  have hP (p : LabelledEndpoints (b.withParticles 1)) :
      K p * (q * V (coldSingletonEndpoint (b.withParticles 1) p 0)) = q * (K p * V p) := by
    rw [show V (coldSingletonEndpoint (b.withParticles 1) p 0) = V p from rfl, mul_left_comm]
  change (((m + 1 : ℕ) : ℝ≥0∞) * z₀) * (∫⁻ p, K p * (q * V (coldSingletonEndpoint
    (b.withParticles 1) p 0)) ∂EndpointVolume (b.withParticles 1)) =
    q * (((m + 1 : ℕ) : ℝ≥0∞) * z₀) * (∫⁻ p, K p * V p ∂EndpointVolume (b.withParticles 1))
  simp_rw [hP]
  have hKV : Measurable (fun p ↦ K p * V p) := hK.mul hV
  rw [lintegral_const_mul _ hKV]
  ac_rfl

end
end BoseEinstein
