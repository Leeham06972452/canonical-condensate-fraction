import BoseEinstein.CanonicalMarkedColdSingletonArcBound
import BoseEinstein.CanonicalMarkedColdSingletonHeatMajorant
import BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss

/-! # The actual singleton localized heat test under strip interpolation -/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal ComplexConjugate

open private exists_freeTorusHeatKernel_fixedSide_bound from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss
open private measurable_coldHeatFeature from BoseEinstein.CanonicalMarkedColdHeatTraceClass

noncomputable section

/-- The affine combination of the actual Gibbs endpoint moments at the two
ends of the singleton removal strip, divided by the full-sector partition. -/
def coldSingletonAffineMoment (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature) (s : ℝ)
    (g : ColdTorusL2 b.side) : ℝ :=
  let A := b.withParticles m
  let B := b.withParticles (m + 1)
  letI := completeSpace_hardSphereSector A a.val
  letI := completeSpace_hardSphereSector B a.val
  let D : HardSphereL2 B a.val →L[ℂ] HardSphereL2 A a.val :=
    hardSphereBathAnnihilation b m (Fin.last m) a.val g MeasurableSet.univ
  let D' := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardSphereL2 B a.val) (F := HardSphereL2 A a.val) D
  let r := s / T.val⁻¹
  let Z := partitionFunction (hardSphereEigenenergy B a) T
  (1 - r) * ((∑' j, boltzmannWeight (hardSphereEigenenergy B a) T j * ‖D (hardSphereEigenbasis B a j)‖ ^ 2) / Z) +
    r * ((∑' i, boltzmannWeight (hardSphereEigenenergy A a) T i * ‖D' (hardSphereEigenbasis A a i)‖ ^ 2) / Z)

private theorem exists_canonicalColdRemovedArcKernel_bound (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a})
    {s rest : ℝ} (hs : 0 < s) (hRest : 0 < rest) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ p, canonicalColdRemovedArcKernel b m 1 a s rest p ≤ C := by
  let A := b.withParticles m
  let B := b.withParticles (m + 1)
  let μ := EndpointVolume A
  obtain ⟨C₁, hC₁, hK⟩ := bridgeEndpointKernel_bounded A hs
    (interactionPathWeight_le_one A (.hardSphere a) hs.le)
  obtain ⟨C₂, _, hH⟩ := symmetrizedHeatKernel_bounded B (.hardSphere a) hRest
  refine ⟨(C₁ * ENNReal.ofReal C₂) * μ univ, ENNReal.mul_ne_top (ENNReal.mul_ne_top hC₁
    ENNReal.ofReal_ne_top) (measure_ne_top μ _), fun p ↦ ?_⟩
  calc
    _ ≤ ∫⁻ _ : LabelledEndpoints A, C₁ * ENNReal.ofReal C₂ ∂μ :=
      lintegral_mono (fun q ↦ mul_le_mul' (hK q) (ENNReal.ofReal_le_ofReal (hH _)))
    _ = _ := lintegral_const _

private theorem lintegral_coldRemovedArcKernel_realRankOne (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a})
    {s rest : ℝ} (hs : 0 < s) (hRest : 0 < rest) {f : Torus b.side → ℝ}
    (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) {M : ℝ} (hM : 0 ≤ M) (hB : ∀ x, f x ≤ M) :
    (∫⁻ p, canonicalColdRemovedArcKernel b m 1 a s rest p * ENNReal.ofReal (f (p.1 0) * f (p.2 0))
      ∂EndpointVolume (b.withParticles 1)) = ENNReal.ofReal
        (coldRemovedArcSingletonSmearedIntegral b m a s rest (fun x ↦ (f x : ℂ))).re := by
  let X := LabelledEndpoints (b.withParticles 1)
  let μ := EndpointVolume (b.withParticles 1)
  let K := canonicalColdRemovedArcKernel b m 1 a s rest
  let F (p : X) := (K p).toReal * (f (p.1 0) * f (p.2 0))
  obtain ⟨C, hC, hK⟩ := exists_canonicalColdRemovedArcKernel_bound b m a hs hRest
  have hFin (p : X) : K p ≠ ∞ := ((hK p).trans_lt hC.lt_top).ne
  have hF : Measurable F :=
    (measurable_canonicalColdRemovedArcKernel b m 1 a s rest).ennreal_toReal.mul
      ((hf.comp ((measurable_pi_apply 0).comp measurable_fst)).mul
        (hf.comp ((measurable_pi_apply 0).comp measurable_snd)))
  have hF₀ (p : X) : 0 ≤ F p := by
    dsimp only [F]
    positivity [hf₀ (p.1 0), hf₀ (p.2 0)]
  have hFI : Integrable F μ := by
    apply (integrable_const (C.toReal * (M * M))).mono' hF.aestronglyMeasurable
    refine Eventually.of_forall (fun p ↦ ?_)
    rw [Real.norm_of_nonneg (hF₀ p)]
    exact mul_le_mul (ENNReal.toReal_mono hC (hK p))
      (mul_le_mul (hB _) (hB _) (hf₀ _) hM) (mul_nonneg (hf₀ _) (hf₀ _)) ENNReal.toReal_nonneg
  have hEq (p : X) : K p * ENNReal.ofReal (f (p.1 0) * f (p.2 0)) = ENNReal.ofReal (F p) := by
    dsimp only [F]
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hFin p)]
  rw [show (∫⁻ p : X, K p * ENNReal.ofReal (f (p.1 0) * f (p.2 0)) ∂μ) =
      ∫⁻ p : X, ENNReal.ofReal (F p) ∂μ from lintegral_congr hEq]
  rw [← ofReal_integral_eq_lintegral_ofReal hFI (Eventually.of_forall hF₀)]
  congr 1
  have hComp : (∫ p : X, (F p : ℂ) ∂μ) = Complex.ofReal (∫ p : X, F p ∂μ) :=
    Complex.ofRealCLM.integral_comp_comm hFI
  have hRewrite : coldRemovedArcSingletonSmearedIntegral b m a s rest (fun x ↦ (f x : ℂ)) =
      ∫ p : X, (F p : ℂ) ∂μ := by
    apply integral_congr_ae
    refine Eventually.of_forall (fun p ↦ ?_)
    change ((K p).toReal : ℂ) * ((f (p.2 0) : ℂ) * conj (f (p.1 0) : ℂ)) = (F p : ℂ)
    rw [Complex.conj_ofReal]
    dsimp only [F]
    push_cast
    ring
  rw [hRewrite, hComp, Complex.ofReal_re]

set_option maxHeartbeats 5000000 in
/-- Integrating the Gram tests against the actual canonical removed-arc
endpoint measure gives the affine singleton strip bound. Each spectator
column is represented by the physical localized heat profile. -/
theorem exists_lintegral_canonicalMarkedColdSingletonWeight_le_affineHeatMoment
    (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature) (α : Icc (0 : ℝ) 1)
    (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹ / 2)
    {w : ConfigurationPath 1 b.side → ℝ≥0∞} (hw : Measurable w) (q : ℝ≥0∞)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (hU : ∀ p, bridgeEndpointKernel (b.withParticles 1) s w p ≤ q * coldSingletonLocalizedHeatTest b h ψ p)
    (hA : 0 < partitionFunction (hardSphereEigenenergy (b.withParticles m) a) T)
    (hB : 0 < partitionFunction (hardSphereEigenenergy (b.withParticles (m + 1)) a) T) :
    let B := b.withParticles (m + 1)
    ∃ g : Torus b.side → ColdTorusL2 b.side,
      (∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ)) ∧
      (∫⁻ p, ∑ J ∈ (Finset.univ : Finset (Fin B.particles)).powersetCard 1,
          ∏ i ∈ J, w (MarkedSegment.singleSegment (canonicalMarkedColdArm B T s hs hShort false p) i)
        ∂canonicalMarkedLoopMeasure B (.hardSphere a) T α) ≤
          q * ∫⁻ z : Torus b.side, ENNReal.ofReal (coldSingletonAffineMoment b m a T s (g z)) := by
  intro B
  let X := LabelledEndpoints (b.withParticles 1)
  let Y := Torus b.side
  let μ := EndpointVolume (b.withParticles 1)
  let ν : Measure Y := volume
  let Z := partitionFunction (hardSphereEigenenergy B a) T
  let z₀ := (ENNReal.ofReal Z)⁻¹
  let n := ((m + 1 : ℕ) : ℝ≥0∞)
  let K := canonicalColdRemovedArcKernel b m 1 a s (T.val⁻¹ - s)
  let F (z : Y) (x : Y) := coldLocalizedHeatFeature b.side h ψ x z
  let Fr (z : Y) (x : Y) := (F z x : ℂ)
  have hF : Measurable (Function.uncurry F) := by
    have hJ : Measurable (fun p : Y × Y ↦ (p.2, p.1)) := measurable_snd.prodMk measurable_fst
    exact (measurable_coldHeatFeature b.side h hψ).comp hJ
  have hF' (z : Y) : Measurable (F z) := by
    have hz : Measurable (fun x : Y ↦ (z, x)) := measurable_const.prodMk measurable_id
    exact hF.comp hz
  have hFr (z : Y) : Measurable (Fr z) := Complex.continuous_ofReal.measurable.comp (hF' z)
  have hF₀ (z x : Y) : 0 ≤ F z x := mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  obtain ⟨C, hC, hHeat⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side hh
  have hM (z x : Y) : F z x ≤ C.toReal := by
    dsimp only [F, coldLocalizedHeatFeature]
    apply le_trans (mul_le_of_le_one_left ENNReal.toReal_nonneg ?_)
      (ENNReal.toReal_mono hC (hHeat x z))
    simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt (hψB x))
  have hNorm (z x : Y) : ‖Fr z x‖ ≤ C.toReal := by
    change ‖(F z x : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (hF₀ z x)]
    exact hM z x
  have hLp (z : Y) : MemLp (Fr z) 2 ν :=
    MemLp.of_bound (hFr z).aestronglyMeasurable C.toReal (Eventually.of_forall (hNorm z))
  let g (z : Y) := (hLp z).toLp (Fr z)
  have hg (z : Y) : g z =ᵐ[ν] Fr z := (hLp z).coeFn_toLp
  refine ⟨g, hg, ?_⟩
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hS : s < T.val⁻¹ := hShort.trans (half_lt_self hβ)
  let W (p : Y × X) := K p.2 * ENNReal.ofReal (F p.1 (p.2.1 0) * F p.1 (p.2.2 0))
  have hL : Measurable (fun p : Y × X ↦ (p.1, p.2.1 0)) :=
    measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd.fst)
  have hR : Measurable (fun p : Y × X ↦ (p.1, p.2.2 0)) :=
    measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd.snd)
  have hW : Measurable W :=
    ((measurable_canonicalColdRemovedArcKernel b m 1 a s _).comp measurable_snd).mul
      ((hF.comp hL).mul (hF.comp hR)).ennreal_ofReal
  have hSection (z : Y) :
      (n * z₀) * (∫⁻ p, W (z, p) ∂μ) ≤ ENNReal.ofReal (coldSingletonAffineMoment b m a T s (g z)) := by
    change (n * z₀) * (∫⁻ p, K p * ENNReal.ofReal (F z (p.1 0) * F z (p.2 0)) ∂μ) ≤ _
    rw [lintegral_coldRemovedArcKernel_realRankOne b m a hs (sub_pos.mpr hS) (hF' z) (hF₀ z)
      ENNReal.toReal_nonneg (hM z)]
    let L := (coldRemovedArcSingletonSmearedIntegral b m a s (T.val⁻¹ - s) (Fr z)).re
    have hZ : 0 < Z := hB
    have hScale : (n * z₀) * ENNReal.ofReal L = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * L / Z) := by
      rw [ENNReal.ofReal_div_of_pos hZ, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      change (n * z₀) * ENNReal.ofReal L = (n * ENNReal.ofReal L) * z₀
      ac_rfl
    change (n * z₀) * ENNReal.ofReal L ≤ _
    rw [hScale]
    apply ENNReal.ofReal_le_ofReal
    exact coldRemovedArcSingletonSmearedIntegral_normalized_le_affine b m a T hs hS (g z) (Fr z)
      (hFr z) ENNReal.toReal_nonneg (hNorm z) (hg z) hA hB
  have hBase := lintegral_canonicalMarkedColdSingletonWeight_le_localizedHeatFeature b m a T α s hs hShort hw q hh hψ hU
  refine hBase.trans ?_
  change q * (n * z₀) * (∫⁻ z, ∫⁻ p, W (z, p) ∂μ ∂ν) ≤ _
  have hIntM : Measurable (fun z : Y ↦ ∫⁻ p, W (z, p) ∂μ) := hW.lintegral_prod_right'
  rw [mul_assoc, ← lintegral_const_mul _ hIntM]
  exact mul_le_mul' le_rfl (lintegral_mono hSection)

end
end BoseEinstein
