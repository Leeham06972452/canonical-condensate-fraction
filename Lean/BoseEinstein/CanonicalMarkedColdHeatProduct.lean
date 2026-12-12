import BoseEinstein.CanonicalMarkedColdSingletonHeatMajorant
import BoseEinstein.MarkedLastAnnihilation

/-! # Positive heat Gram tests for the physical unordered short arcs -/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private theorem lintegral_configuration_prod (b : Box) (k : ℕ) :
    ∀ (f : Fin k → Torus b.side → ℝ≥0∞), (∀ i, Measurable (f i)) →
      (∫⁻ z : Configuration (b.withParticles k), ∏ i, f i (z i)) = ∏ i, ∫⁻ x, f i x := by
  induction k with
  | zero =>
    intro f hf
    simp only [Fin.prod_univ_zero, lintegral_const, configuration_volume_univ, Box.withParticles, pow_zero,
      ENNReal.ofReal_one, one_mul]
  | succ k ih =>
    intro f hf
    let X := Configuration (b.withParticles k)
    let μ := (volume : Measure (Torus b.side))
    let ν := (volume : Measure X)
    let g (z : X) := ∏ i : Fin k, f i.castSucc (z i)
    let F (p : Torus b.side × X) := f (Fin.last k) p.1 * g p.2
    let E (z : Configuration (b.withParticles (k + 1))) := (z (Fin.last k), Fin.init z)
    have hE : MeasurePreserving E volume (μ.prod ν) := measurePreserving_markedLast_split b k
    have hg : Measurable g := Finset.measurable_fun_prod _ fun i _ ↦
      (hf i.castSucc).comp (measurable_pi_apply i)
    have hF : Measurable F := ((hf (Fin.last k)).comp measurable_fst).mul (hg.comp measurable_snd)
    calc
      _ = ∫⁻ z, F (E z) := by
        apply lintegral_congr
        intro z
        rw [Fin.prod_univ_castSucc]
        exact mul_comm _ _
      _ = ∫⁻ p, F p ∂μ.prod ν := hE.lintegral_comp hF
      _ = (∫⁻ z, g z ∂ν) * ∫⁻ x, f (Fin.last k) x ∂μ := by
        rw [lintegral_prod _ hF.aemeasurable]
        have hSlice (x : Torus b.side) : (∫⁻ z, F (x, z) ∂ν) =
            f (Fin.last k) x * (∫⁻ z, g z ∂ν) := by
          simpa only [F] using lintegral_const_mul (μ := ν) (f (Fin.last k) x) hg
        simp_rw [hSlice]
        rw [lintegral_mul_const _ (hf (Fin.last k)), mul_comm]
      _ = _ := by rw [ih _ (fun i ↦ hf i.castSucc), Fin.prod_univ_castSucc]

/-- The product of physical heat majorants is the integral of the
rank-one Gram test with one independent spectator coordinate per label. -/
theorem lintegral_coldRemovedArcKernel_mul_localizedHeatProduct_eq_feature
    (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a}) (s rest : ℝ) {h : ℝ} (hh : 0 < h)
    {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) :
    (∫⁻ p, canonicalColdRemovedArcKernel b m k a s rest p *
      (∏ i, coldSingletonLocalizedHeatTest b h ψ (coldSingletonEndpoint (b.withParticles k) p i))
      ∂EndpointVolume (b.withParticles k)) =
      ∫⁻ z : Configuration (b.withParticles k), ∫⁻ p, canonicalColdRemovedArcKernel b m k a s rest p *
        (∏ i, ENNReal.ofReal (coldLocalizedHeatFeature b.side h ψ (p.1 i) (z i) *
          coldLocalizedHeatFeature b.side h ψ (p.2 i) (z i))) ∂EndpointVolume (b.withParticles k) := by
  let X := LabelledEndpoints (b.withParticles k)
  let Y := Configuration (b.withParticles k)
  let μ := EndpointVolume (b.withParticles k)
  let ν : Measure Y := volume
  let K := canonicalColdRemovedArcKernel b m k a s rest
  let F (p : X) (i : Fin k) (z : Torus b.side) : ℝ≥0∞ :=
    ENNReal.ofReal (coldLocalizedHeatFeature b.side h ψ (p.1 i) z *
      coldLocalizedHeatFeature b.side h ψ (p.2 i) z)
  have hG : Measurable (fun q : Torus b.side × Torus b.side ↦ coldLocalizedHeatFeature b.side h ψ q.1 q.2) :=
    ((Real.continuous_sqrt.measurable.comp hψ).comp measurable_fst).mul
      (measurable_freeTorusHeatKernel b.side h).ennreal_toReal
  have hF (i : Fin k) : Measurable (fun q : X × Torus b.side ↦ F q.1 i q.2) := by
    have hLeft : Measurable (fun q : X × Torus b.side ↦ (q.1.1 i, q.2)) :=
      ((measurable_pi_apply i).comp measurable_fst.fst).prodMk measurable_snd
    have hRight : Measurable (fun q : X × Torus b.side ↦ (q.1.2 i, q.2)) :=
      ((measurable_pi_apply i).comp measurable_fst.snd).prodMk measurable_snd
    exact ((hG.comp hLeft).mul (hG.comp hRight)).ennreal_ofReal
  have hF₀ (p : X) (i : Fin k) (z : Torus b.side) :
      0 ≤ coldLocalizedHeatFeature b.side h ψ (p.1 i) z * coldLocalizedHeatFeature b.side h ψ (p.2 i) z := by
    unfold coldLocalizedHeatFeature
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)
      (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)
  have hRow (p : X) (i : Fin k) :
      coldSingletonLocalizedHeatTest b h ψ (coldSingletonEndpoint (b.withParticles k) p i) = ∫⁻ z, F p i z := by
    change ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ (p.1 i) (p.2 i)) = _
    rw [coldLocalizedHeatKernel_eq_integral_feature_mul b.side hh ψ]
    exact ofReal_integral_eq_lintegral_ofReal
      (integrable_coldLocalizedHeatFeature_mul b.side hh ψ (p.1 i) (p.2 i))
      (Eventually.of_forall (hF₀ p i))
  let W (q : X × Y) := K q.1 * ∏ i, F q.1 i (q.2 i)
  have hK := measurable_canonicalColdRemovedArcKernel b m k a s rest
  have hW : Measurable W := (hK.comp measurable_fst).mul
    (Finset.measurable_fun_prod _ fun i _ ↦
      (hF i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  calc
    _ = ∫⁻ p, ∫⁻ z, W (p, z) ∂ν ∂μ := by
      apply lintegral_congr
      intro p
      simp_rw [hRow]
      have hp (i : Fin k) : Measurable (F p i) := (hF i).comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_configuration_prod b k (F p) hp]
      exact (lintegral_const_mul (K p) (Finset.measurable_fun_prod _ fun i _ ↦
        (hp i).comp (measurable_pi_apply i))).symm
    _ = ∫⁻ q, W q ∂μ.prod ν := (lintegral_prod _ hW.aemeasurable).symm
    _ = _ := lintegral_prod_symm' _ hW

/-- A scaled localized heat majorant bounds the physical selected-arc
coefficient by its Gram endpoint integral, with the factorial and the
canonical normalization retained also when the selected set is empty. -/
theorem lintegral_canonicalMarkedColdUnorderedWeight_le_localizedHeatFeature
    (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature) (α : Icc (0 : ℝ) 1)
    (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹ / 2)
    {w : ConfigurationPath 1 b.side → ℝ≥0∞} (hw : Measurable w) (q : ℝ≥0∞)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ)
    (hU : ∀ p, bridgeEndpointKernel (b.withParticles 1) s w p ≤ q * coldSingletonLocalizedHeatTest b h ψ p) :
    let B := b.withParticles (m + k)
    let z₀ := (ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T))⁻¹
    (∫⁻ p, ∑ J ∈ (Finset.univ : Finset (Fin B.particles)).powersetCard k,
        ∏ i ∈ J, w (MarkedSegment.singleSegment (canonicalMarkedColdArm B T s hs hShort false p) i)
      ∂canonicalMarkedLoopMeasure B (.hardSphere a) T α) ≤
      (k.factorial : ℝ≥0∞)⁻¹ * (q ^ k * ((B.particles.descFactorial k : ℝ≥0∞) * z₀)) *
        ∫⁻ z : Configuration (b.withParticles k), ∫⁻ p, canonicalColdRemovedArcKernel b m k a s (T.val⁻¹ - s) p *
          (∏ i, ENNReal.ofReal (coldLocalizedHeatFeature b.side h ψ (p.1 i) (z i) *
            coldLocalizedHeatFeature b.side h ψ (p.2 i) (z i))) ∂EndpointVolume (b.withParticles k) := by
  intro B z₀
  let K := canonicalColdRemovedArcKernel b m k a s (T.val⁻¹ - s)
  let V (p : LabelledEndpoints (b.withParticles k)) (i : Fin k) :=
    coldSingletonLocalizedHeatTest b h ψ (coldSingletonEndpoint (b.withParticles k) p i)
  have hV (i : Fin k) : Measurable (fun p ↦ V p i) :=
    (measurable_coldSingletonLocalizedHeatTest b h hψ).comp
      ((measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply i).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply i).comp measurable_snd))
  have hBound := lintegral_canonicalMarkedColdUnorderedWeight_le_endpointMajorant b m k a T α s hs hShort hw
    (fun p ↦ q * coldSingletonLocalizedHeatTest b h ψ p) hU
  dsimp only at hBound
  refine hBound.trans_eq ?_
  rw [← lintegral_coldRemovedArcKernel_mul_localizedHeatProduct_eq_feature b m k a s (T.val⁻¹ - s) hh hψ]
  have hProduct (p : LabelledEndpoints (b.withParticles k)) :
      K p * (∏ i, q * V p i) = q ^ k * (K p * ∏ i, V p i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_left_comm]
  change (k.factorial : ℝ≥0∞)⁻¹ * (((B.particles.descFactorial k : ℝ≥0∞) * z₀) *
    ∫⁻ p, K p * (∏ i, q * V p i) ∂EndpointVolume (b.withParticles k)) = _
  simp_rw [hProduct]
  have hKV : Measurable (fun p ↦ K p * ∏ i, V p i) :=
    (measurable_canonicalColdRemovedArcKernel b m k a s (T.val⁻¹ - s)).mul
      (Finset.measurable_fun_prod _ fun i _ ↦ hV i)
  rw [lintegral_const_mul _ hKV]
  rw [show (∫⁻ p, K p * (∏ i, V p i) ∂EndpointVolume (b.withParticles k)) =
      ∫⁻ p, (∏ i, V p i) * K p ∂EndpointVolume (b.withParticles k) from
    lintegral_congr fun _ ↦ mul_comm _ _]
  ac_rfl

end
end BoseEinstein
