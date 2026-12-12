import BoseEinstein.CanonicalColdShiftedSpectralInterpolation

/-! # The shifted cold strip bound for the physical heat-column kernel -/

namespace BoseEinstein

open Filter MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private exists_freeTorusHeatKernel_fixedSide_bound from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss
open private measurable_coldHeatFeature from BoseEinstein.CanonicalMarkedColdHeatTraceClass
open private lintegral_coldRemovedArcKernel_realRankOneProduct from BoseEinstein.CanonicalMarkedColdHeatAffine

noncomputable section

set_option maxHeartbeats 5000000 in
/-- Integrate the affine interpolation with the same shifted bath scalar
for every heat column of a fixed degree. -/
theorem exists_lintegral_coldLocalizedHeatProduct_le_shiftedAffine
    (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (hA : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hB : 0 < interactionPartitionFunction (b.withParticles (m + k)) (.hardSphere a) T)
    {χ : ℝ} (hχ : 0 < χ) :
    let B := b.withParticles (m + k)
    let K := canonicalColdRemovedArcKernel b m k a s (T.val⁻¹ - s)
    let Z := interactionPartitionFunction B (.hardSphere a) T
    ∃ g : Torus b.side → ColdTorusL2 b.side,
      (∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ)) ∧
      ENNReal.ofReal (χ ^ (s / T.val⁻¹)) * (((B.particles.descFactorial k : ℝ≥0∞) * (ENNReal.ofReal Z)⁻¹) *
        ∫⁻ p, K p * (∏ i, coldSingletonLocalizedHeatTest b h ψ (coldSingletonEndpoint (b.withParticles k) p i))
          ∂EndpointVolume (b.withParticles k)) ≤
      ∫⁻ z : Configuration (b.withParticles k),
        ENNReal.ofReal (coldSmearedProductShiftedAffineMoment b m k a T s χ (fun i ↦ g (z i))) := by
  intro B K Z
  let X := LabelledEndpoints (b.withParticles k)
  let Y := Configuration (b.withParticles k)
  let μ := EndpointVolume (b.withParticles k)
  let ν := (volume : Measure Y)
  let n := ((m + k).descFactorial k : ℝ≥0∞)
  let z₀ := (ENNReal.ofReal Z)⁻¹
  let d := ENNReal.ofReal (χ ^ (s / T.val⁻¹))
  let F (z x : Torus b.side) := coldLocalizedHeatFeature b.side h ψ x z
  let Fc (z x : Torus b.side) := (F z x : ℂ)
  have hF : Measurable (Function.uncurry F) :=
    (measurable_coldHeatFeature b.side h hψ).comp (measurable_snd.prodMk measurable_fst)
  have hF' (z : Torus b.side) : Measurable (F z) := hF.comp (measurable_const.prodMk measurable_id)
  have hFc (z : Torus b.side) : Measurable (Fc z) := Complex.continuous_ofReal.measurable.comp (hF' z)
  have hF₀ (z x : Torus b.side) : 0 ≤ F z x := mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  obtain ⟨C, hC, hHeat⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side hh
  have hM (z x : Torus b.side) : F z x ≤ C.toReal := by
    have hSqrt : Real.sqrt (ψ x) ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hψB x)
    exact (mul_le_of_le_one_left ENNReal.toReal_nonneg hSqrt).trans (ENNReal.toReal_mono hC (hHeat x z))
  have hNorm (z x : Torus b.side) : ‖Fc z x‖ ≤ C.toReal := by
    change ‖(F z x : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (hF₀ z x)]
    exact hM z x
  have hLp (z : Torus b.side) : MemLp (Fc z) 2 volume :=
    MemLp.of_bound (hFc z).aestronglyMeasurable C.toReal (Eventually.of_forall (hNorm z))
  let g (z : Torus b.side) := (hLp z).toLp (Fc z)
  have hg (z : Torus b.side) : g z =ᵐ[volume] Fc z := (hLp z).coeFn_toLp
  refine ⟨g, hg, ?_⟩
  let W (p : Y × X) := K p.2 * ∏ i, ENNReal.ofReal (F (p.1 i) (p.2.1 i) * F (p.1 i) (p.2.2 i))
  have hL (i : Fin k) : Measurable (fun p : Y × X ↦ (p.1 i, p.2.1 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd.fst)
  have hR (i : Fin k) : Measurable (fun p : Y × X ↦ (p.1 i, p.2.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd.snd)
  have hW : Measurable W :=
    ((measurable_canonicalColdRemovedArcKernel b m k a s _).comp measurable_snd).mul
      (Finset.measurable_fun_prod _ fun i _ ↦ ((hF.comp (hL i)).mul (hF.comp (hR i))).ennreal_ofReal)
  have hSection (z : Y) : (d * (n * z₀)) * (∫⁻ p, W (z, p) ∂μ) ≤
      ENNReal.ofReal (coldSmearedProductShiftedAffineMoment b m k a T s χ (fun i ↦ g (z i))) := by
    change (d * (n * z₀)) * (∫⁻ p, K p * (∏ i, ENNReal.ofReal (F (z i) (p.1 i) * F (z i) (p.2 i))) ∂μ) ≤ _
    rw [lintegral_coldRemovedArcKernel_realRankOneProduct b m k a hs (sub_pos.mpr hShort)
      (fun i ↦ hF' (z i)) (fun i ↦ hF₀ (z i)) ENNReal.toReal_nonneg (fun i ↦ hM (z i))]
    let L := (coldRemovedArcSmearedProductIntegral b m k a s (T.val⁻¹ - s) (fun i ↦ Fc (z i))).re
    have hZ : 0 < Z := hB
    have hScale : (n * z₀) * ENNReal.ofReal L = ENNReal.ofReal (((m + k).descFactorial k : ℝ) * L / Z) := by
      rw [ENNReal.ofReal_div_of_pos hZ, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      change (n * z₀) * ENNReal.ofReal L = (n * ENNReal.ofReal L) * z₀
      ac_rfl
    change (d * (n * z₀)) * ENNReal.ofReal L ≤ _
    rw [mul_assoc, hScale, ← ENNReal.ofReal_mul (Real.rpow_nonneg hχ.le _)]
    exact ENNReal.ofReal_le_ofReal (coldRemovedArcSmearedProductIntegral_le_shifted_affine b m k a T hs
      hShort (fun i ↦ g (z i)) (fun i ↦ Fc (z i)) (fun i ↦ hFc (z i)) ENNReal.toReal_nonneg
      (fun i ↦ hNorm (z i)) (fun i ↦ hg (z i)) hA hB hχ)
  rw [lintegral_coldRemovedArcKernel_mul_localizedHeatProduct_eq_feature b m k a s (T.val⁻¹ - s) hh hψ]
  change d * ((n * z₀) * (∫⁻ z, ∫⁻ p, W (z, p) ∂μ ∂ν)) ≤ _
  rw [← mul_assoc, ← lintegral_const_mul _ hW.lintegral_prod_right']
  exact lintegral_mono hSection

end
end BoseEinstein
