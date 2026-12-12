import BoseEinstein.CanonicalMarkedColdSmearedArcBound
import BoseEinstein.CanonicalMarkedColdHeatProduct
import BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss

/-! # The physical finite-product localized heat test under strip interpolation -/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal ComplexConjugate

open private exists_freeTorusHeatKernel_fixedSide_bound from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss
open private measurable_coldHeatFeature from BoseEinstein.CanonicalMarkedColdHeatTraceClass
open private smearedArcWave from BoseEinstein.CanonicalMarkedColdSmearedTrace

noncomputable section

/-- The affine combination of the actual Gibbs endpoint moments at the two
ends of the finite short-arc removal strip, divided by the full-sector partition. -/
def coldSmearedProductAffineMoment (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature) (s : ℝ)
    (g : Fin k → ColdTorusL2 b.side) : ℝ :=
  let A := b.withParticles m
  let B := b.withParticles (m + k)
  letI := completeSpace_hardSphereSector A a.val
  letI := completeSpace_hardSphereSector B a.val
  let D : HardSphereL2 B a.val →L[ℂ] HardSphereL2 A a.val :=
    hardSphereSmearedAnnihilationProduct b a.val m k g
  let D' := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardSphereL2 B a.val) (F := HardSphereL2 A a.val) D
  let r := s / T.val⁻¹
  let Z := partitionFunction (hardSphereEigenenergy B a) T
  (1 - r) * ((∑' j, boltzmannWeight (hardSphereEigenenergy B a) T j * ‖D (hardSphereEigenbasis B a j)‖ ^ 2) / Z) +
    r * ((∑' i, boltzmannWeight (hardSphereEigenenergy A a) T i * ‖D' (hardSphereEigenbasis A a i)‖ ^ 2) / Z)

private theorem exists_canonicalColdRemovedArcKernel_bound (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a})
    {s rest : ℝ} (hs : 0 < s) (hRest : 0 < rest) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ p, canonicalColdRemovedArcKernel b m k a s rest p ≤ C := by
  let A := b.withParticles m
  let B := b.withParticles (m + k)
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

private theorem lintegral_coldRemovedArcKernel_realRankOneProduct (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a})
    {s rest : ℝ} (hs : 0 < s) (hRest : 0 < rest) {f : Fin k → Torus b.side → ℝ}
    (hf : ∀ i, Measurable (f i)) (hf₀ : ∀ i x, 0 ≤ f i x) {M : ℝ} (hM : 0 ≤ M) (hB : ∀ i x, f i x ≤ M) :
    (∫⁻ p, canonicalColdRemovedArcKernel b m k a s rest p *
        (∏ i, ENNReal.ofReal (f i (p.1 i) * f i (p.2 i))) ∂EndpointVolume (b.withParticles k)) =
      ENNReal.ofReal (coldRemovedArcSmearedProductIntegral b m k a s rest (fun i x ↦ (f i x : ℂ))).re := by
  let X := LabelledEndpoints (b.withParticles k)
  let μ := EndpointVolume (b.withParticles k)
  let K := canonicalColdRemovedArcKernel b m k a s rest
  let U (x : Configuration (b.withParticles k)) := ∏ i, f i (x i)
  let G (p : X) := (K p).toReal * (U p.1 * U p.2)
  obtain ⟨C, hC, hK⟩ := exists_canonicalColdRemovedArcKernel_bound b m k a hs hRest
  have hFin (p : X) : K p ≠ ∞ := ((hK p).trans_lt hC.lt_top).ne
  have hU : Measurable U := Finset.measurable_fun_prod _ fun i _ ↦ (hf i).comp (measurable_pi_apply i)
  have hU₀ (x) : 0 ≤ U x := Finset.prod_nonneg (fun i _ ↦ hf₀ i (x i))
  have hUB (x) : U x ≤ M ^ k := by
    unfold U
    rw [← show (∏ _ : Fin k, M) = M ^ k by simp]
    exact Finset.prod_le_prod₀ (fun i _ ↦ hf₀ i (x i)) (fun i _ ↦ hB i (x i))
  have hG : Measurable G :=
    (measurable_canonicalColdRemovedArcKernel b m k a s rest).ennreal_toReal.mul
      ((hU.comp measurable_fst).mul (hU.comp measurable_snd))
  have hG₀ (p : X) : 0 ≤ G p :=
    mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (hU₀ p.1) (hU₀ p.2))
  have hGI : Integrable G μ := by
    apply (integrable_const (C.toReal * (M ^ k * M ^ k))).mono' hG.aestronglyMeasurable
    refine Eventually.of_forall (fun p ↦ ?_)
    rw [Real.norm_of_nonneg (hG₀ p)]
    exact mul_le_mul (ENNReal.toReal_mono hC (hK p))
      (mul_le_mul (hUB _) (hUB _) (hU₀ _) (pow_nonneg hM _))
      (mul_nonneg (hU₀ _) (hU₀ _)) ENNReal.toReal_nonneg
  have hEq (p : X) : K p * (∏ i, ENNReal.ofReal (f i (p.1 i) * f i (p.2 i))) = ENNReal.ofReal (G p) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ mul_nonneg (hf₀ i _) (hf₀ i _)), Finset.prod_mul_distrib]
    change K p * ENNReal.ofReal (U p.1 * U p.2) = _
    rw [show G p = (K p).toReal * (U p.1 * U p.2) from rfl,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hFin p)]
  rw [show (∫⁻ p : X, K p * (∏ i, ENNReal.ofReal (f i (p.1 i) * f i (p.2 i))) ∂μ) =
      ∫⁻ p : X, ENNReal.ofReal (G p) ∂μ from lintegral_congr hEq]
  rw [← ofReal_integral_eq_lintegral_ofReal hGI (Eventually.of_forall hG₀)]
  congr 1
  have hComp : (∫ p : X, (G p : ℂ) ∂μ) = ((∫ p : X, G p ∂μ : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hGI
  have hWave (x : Configuration (b.withParticles k)) :
      smearedArcWave b k (fun i z ↦ (f i z : ℂ)) x = (U x : ℂ) := by
    simp only [smearedArcWave, U, Complex.ofReal_prod]
  have hRewrite : coldRemovedArcSmearedProductIntegral b m k a s rest (fun i x ↦ (f i x : ℂ)) =
      ∫ p : X, (G p : ℂ) ∂μ := by
    apply integral_congr_ae
    refine Eventually.of_forall (fun p ↦ ?_)
    change ((K p).toReal : ℂ) * (smearedArcWave b k (fun i x ↦ (f i x : ℂ)) p.2 *
      conj (smearedArcWave b k (fun i x ↦ (f i x : ℂ)) p.1)) = (G p : ℂ)
    rw [hWave, hWave, Complex.conj_ofReal]
    dsimp only [G]
    push_cast
    ring
  rw [hRewrite, hComp, Complex.ofReal_re]

set_option maxHeartbeats 5000000 in
/-- Transfer the physical unordered short-arc coefficient to the affine
Gibbs moments of the product of localized heat annihilators. -/
theorem exists_lintegral_canonicalMarkedColdUnorderedWeight_le_affineHeatMoment
    (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature) (α : Icc (0 : ℝ) 1)
    (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹ / 2)
    {w : ConfigurationPath 1 b.side → ℝ≥0∞} (hw : Measurable w) (q : ℝ≥0∞)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (hU : ∀ p, bridgeEndpointKernel (b.withParticles 1) s w p ≤ q * coldSingletonLocalizedHeatTest b h ψ p)
    (hA : 0 < partitionFunction (hardSphereEigenenergy (b.withParticles m) a) T)
    (hB : 0 < partitionFunction (hardSphereEigenenergy (b.withParticles (m + k)) a) T) :
    let B := b.withParticles (m + k)
    ∃ g : Torus b.side → ColdTorusL2 b.side,
      (∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ)) ∧
      (∫⁻ p, ∑ J ∈ (Finset.univ : Finset (Fin B.particles)).powersetCard k,
          ∏ i ∈ J, w (MarkedSegment.singleSegment (canonicalMarkedColdArm B T s hs hShort false p) i)
        ∂canonicalMarkedLoopMeasure B (.hardSphere a) T α) ≤
          (k.factorial : ℝ≥0∞)⁻¹ * q ^ k *
            ∫⁻ z : Configuration (b.withParticles k),
              ENNReal.ofReal (coldSmearedProductAffineMoment b m k a T s (fun i ↦ g (z i))) := by
  intro B
  let X := LabelledEndpoints (b.withParticles k)
  let Y := Configuration (b.withParticles k)
  let μ := EndpointVolume (b.withParticles k)
  let ν : Measure Y := volume
  let Z := partitionFunction (hardSphereEigenenergy B a) T
  let z₀ := (ENNReal.ofReal Z)⁻¹
  let n := ((m + k).descFactorial k : ℝ≥0∞)
  let K := canonicalColdRemovedArcKernel b m k a s (T.val⁻¹ - s)
  let F (z x : Torus b.side) := coldLocalizedHeatFeature b.side h ψ x z
  let Fr (z x : Torus b.side) := (F z x : ℂ)
  have hF : Measurable (Function.uncurry F) := by
    have hJ : Measurable (fun p : Torus b.side × Torus b.side ↦ (p.2, p.1)) := measurable_snd.prodMk measurable_fst
    exact (measurable_coldHeatFeature b.side h hψ).comp hJ
  have hF' (z : Torus b.side) : Measurable (F z) := by
    have hz : Measurable (fun x : Torus b.side ↦ (z, x)) := measurable_const.prodMk measurable_id
    exact hF.comp hz
  have hFr (z : Torus b.side) : Measurable (Fr z) := Complex.continuous_ofReal.measurable.comp (hF' z)
  have hF₀ (z x : Torus b.side) : 0 ≤ F z x := mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  obtain ⟨C, hC, hHeat⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side hh
  have hM (z x : Torus b.side) : F z x ≤ C.toReal := by
    dsimp only [F, coldLocalizedHeatFeature]
    apply le_trans (mul_le_of_le_one_left ENNReal.toReal_nonneg ?_)
      (ENNReal.toReal_mono hC (hHeat x z))
    simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt (hψB x))
  have hNorm (z x : Torus b.side) : ‖Fr z x‖ ≤ C.toReal := by
    change ‖(F z x : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (hF₀ z x)]
    exact hM z x
  have hLp (z : Torus b.side) : MemLp (Fr z) 2 volume :=
    MemLp.of_bound (hFr z).aestronglyMeasurable C.toReal (Eventually.of_forall (hNorm z))
  let g (z : Torus b.side) := (hLp z).toLp (Fr z)
  have hg (z : Torus b.side) : g z =ᵐ[volume] Fr z := (hLp z).coeFn_toLp
  refine ⟨g, hg, ?_⟩
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hS : s < T.val⁻¹ := hShort.trans (half_lt_self hβ)
  let W (p : Y × X) := K p.2 * ∏ i, ENNReal.ofReal (F (p.1 i) (p.2.1 i) * F (p.1 i) (p.2.2 i))
  have hL (i : Fin k) : Measurable (fun p : Y × X ↦ (p.1 i, p.2.1 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd.fst)
  have hR (i : Fin k) : Measurable (fun p : Y × X ↦ (p.1 i, p.2.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd.snd)
  have hW : Measurable W :=
    ((measurable_canonicalColdRemovedArcKernel b m k a s _).comp measurable_snd).mul
      (Finset.measurable_fun_prod _ fun i _ ↦ ((hF.comp (hL i)).mul (hF.comp (hR i))).ennreal_ofReal)
  have hSection (z : Y) : (n * z₀) * (∫⁻ p, W (z, p) ∂μ) ≤
      ENNReal.ofReal (coldSmearedProductAffineMoment b m k a T s (fun i ↦ g (z i))) := by
    change (n * z₀) * (∫⁻ p, K p * (∏ i, ENNReal.ofReal (F (z i) (p.1 i) * F (z i) (p.2 i))) ∂μ) ≤ _
    rw [lintegral_coldRemovedArcKernel_realRankOneProduct b m k a hs (sub_pos.mpr hS)
      (fun i ↦ hF' (z i)) (fun i ↦ hF₀ (z i)) ENNReal.toReal_nonneg (fun i ↦ hM (z i))]
    let L := (coldRemovedArcSmearedProductIntegral b m k a s (T.val⁻¹ - s) (fun i ↦ Fr (z i))).re
    have hZ : 0 < Z := hB
    have hScale : (n * z₀) * ENNReal.ofReal L = ENNReal.ofReal (((m + k).descFactorial k : ℝ) * L / Z) := by
      rw [ENNReal.ofReal_div_of_pos hZ, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      change (n * z₀) * ENNReal.ofReal L = (n * ENNReal.ofReal L) * z₀
      ac_rfl
    change (n * z₀) * ENNReal.ofReal L ≤ _
    rw [hScale]
    apply ENNReal.ofReal_le_ofReal
    exact coldRemovedArcSmearedProductIntegral_normalized_le_affine b m k a T hs hS (fun i ↦ g (z i))
      (fun i ↦ Fr (z i)) (fun i ↦ hFr (z i)) ENNReal.toReal_nonneg (fun i ↦ hNorm (z i))
      (fun i ↦ hg (z i)) hA hB
  refine (lintegral_canonicalMarkedColdUnorderedWeight_le_localizedHeatFeature b m k a T α s hs hShort hw q hh hψ hU).trans ?_
  change (k.factorial : ℝ≥0∞)⁻¹ * (q ^ k * (n * z₀)) * (∫⁻ z, ∫⁻ p, W (z, p) ∂μ ∂ν) ≤ _
  have hIntM : Measurable (fun z : Y ↦ ∫⁻ p, W (z, p) ∂μ) := hW.lintegral_prod_right'
  rw [show (k.factorial : ℝ≥0∞)⁻¹ * (q ^ k * (n * z₀)) * (∫⁻ z, ∫⁻ p, W (z, p) ∂μ ∂ν) =
      ((k.factorial : ℝ≥0∞)⁻¹ * q ^ k) * ((n * z₀) * (∫⁻ z, ∫⁻ p, W (z, p) ∂μ ∂ν)) from by ac_rfl,
    ← lintegral_const_mul _ hIntM]
  exact mul_le_mul' le_rfl (lintegral_mono hSection)

end
end BoseEinstein
