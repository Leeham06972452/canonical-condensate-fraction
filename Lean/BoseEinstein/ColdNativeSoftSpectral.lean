import BoseEinstein.CanonicalColdPartitionInterpolation
import BoseEinstein.ColdNativeSoftMoment
import BoseEinstein.CanonicalTerminalBoundedPosition

/-! # Spectral endpoint moments for bounded repulsions -/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical ComplexConjugate InnerProductSpace

open private countable_boundedEigenIndex from BoseEinstein.CanonicalTerminalBoundedPosition
open private inner_conj_toLp_eq_integral integral_norm_le_volume_add_norm_sq integrable_weighted_rankOne
  from BoseEinstein.HardSphereSpectralKernelTest

open private smearedArcWave measurable_smearedArcWave norm_smearedArcWave_le from BoseEinstein.CanonicalMarkedColdSmearedTrace
open private integral_bounded_split_waves splitLoopEndpoints_joinConfiguration from BoseEinstein.MarkedBufferWavePairing
open private boltzmannWeight_rpow_eq_heatWeight summable_bufferedBoltzmannEntry from BoseEinstein.HardSphereMarkedSpectralTrace

open private summable_coldDiagonalTraceTerm from BoseEinstein.CanonicalMarkedColdSpectralInterpolation
open private exists_freeTorusHeatKernel_fixedSide_bound from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss
open private measurable_coldHeatFeature from BoseEinstein.CanonicalMarkedColdHeatTraceClass

open private lintegral_configuration_prod from BoseEinstein.CanonicalMarkedColdHeatProduct

noncomputable section

private theorem labelledHeat_bounded_eigenvector (b : Box) (v : BoundedRepulsion)
    {t : ℝ} (ht : 0 < t) (i : BoundedEigenIndex b v) :
    labelledHeat b (.bounded v) t ht (boundedEigenbasis b v i).val =
      (Real.exp (-t * boundedEigenenergy b v i) : ℂ) • (boundedEigenbasis b v i).val := by
  rw [labelledHeat, ← softConfigurationHeat_of_nonneg b v ht.le]
  exact softConfigurationHeat_boundedEigenbasis b v ht.le i

private theorem projectedBoundedKernelRow_hasSum_ae (b : Box) (v : BoundedRepulsion)
    {t : ℝ} (ht : 0 < t) :
    let u (i : BoundedEigenIndex b v) := (boundedEigenbasis b v i).val
    ∀ᵐ X ∂(volume : Measure (Configuration b)),
      HasSum (fun i ↦ conj ((Real.exp (-t * boundedEigenenergy b v i) : ℂ) * u i X) • u i)
        (projectedHeatKernelRow b (.bounded v) ht X).val := by
  intro u
  let _ := countable_boundedEigenIndex b v
  let B := boundedEigenbasis b v
  let J := (bosonicSubmodule b).subtypeL
  have hCoeff (i : BoundedEigenIndex b v) :
      ∀ᵐ X ∂(volume : Measure (Configuration b)),
        ⟪projectedHeatKernelRow b (.bounded v) ht X, B i⟫_ℂ =
          (Real.exp (-t * boundedEigenenergy b v i) : ℂ) * u i X := by
    let z : ℂ := Real.exp (-t * boundedEigenenergy b v i)
    filter_upwards [labelledHeat_ae_inner_heatKernelRow b (.bounded v) ht (u i),
      Lp.coeFn_smul z (u i)] with X hX hZ
    rw [projectedHeatKernelRow, (bosonicSubmodule b).inner_orthogonalProjectionOnto_eq_of_mem_right,
      ← hX, labelledHeat_bounded_eigenvector b v ht i]
    exact hZ
  filter_upwards [ae_all_iff.mpr hCoeff] with X hX
  let r := projectedHeatKernelRow b (.bounded v) ht X
  have he (i : BoundedEigenIndex b v) : B.repr r i =
      conj ((Real.exp (-t * boundedEigenenergy b v i) : ℂ) * u i X) := by
    rw [HilbertBasis.repr_apply_apply, ← inner_conj_symm (B i) r]
    exact congrArg conj (hX i)
  have h := (B.hasSum_repr r).mapL J
  simpa only [map_smul, he, J, B, r, u, Submodule.subtypeL_apply] using h

private theorem summable_boundedHeatWeights (b : Box) (v : BoundedRepulsion) {t : ℝ}
    (ht : 0 < t) : Summable (fun i ↦ Real.exp (-t * boundedEigenenergy b v i)) := by
  let T : Temperature := ⟨t⁻¹, inv_pos.mpr ht⟩
  have h : (fun i ↦ Real.exp (-t * boundedEigenenergy b v i)) =
      boltzmannWeight (boundedEigenenergy b v) T := by
    funext i
    change Real.exp (-t * boundedEigenenergy b v i) =
      Real.exp (-boundedEigenenergy b v i / t⁻¹)
    rw [div_inv_eq_mul, mul_comm (-boundedEigenenergy b v i), mul_neg, neg_mul]
  exact h ▸ (boundedBoltzmannTrace b v T).1

set_option maxHeartbeats 950000 in
private theorem projectedBoundedKernelRow_test_hasSum_ae (b : Box)
    (v : BoundedRepulsion) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {F : LabelledEndpoints b → ℂ} {C : ℝ} (hF : Measurable F) (hB : ∀ p, ‖F p‖ ≤ C) :
    let u (i : BoundedEigenIndex b v) := (boundedEigenbasis b v i).val
    let w (i : BoundedEigenIndex b v) := Real.exp (-(s + t) * boundedEigenenergy b v i)
    ∀ᵐ X ∂(volume : Measure (Configuration b)),
      HasSum (fun i ↦ ∫ Y, (w i : ℂ) * conj (u i X) * u i Y * F (X, Y))
        (∫ Y, (symmetrizedHeatKernel b (.bounded v) (s + t) (X, Y) : ℂ) * F (X, Y)) := by
  intro u w
  filter_upwards [projectedBoundedKernelRow_hasSum_ae b v (add_pos hs ht)] with X hX
  let f (Y : Configuration b) := F (X, Y)
  have hf : Measurable f := hF.comp (measurable_const.prodMk measurable_id)
  have hf₂ : MemLp (fun Y ↦ conj (f Y)) 2 (volume : Measure (Configuration b)) :=
    MemLp.of_bound (Complex.continuous_conj.measurable.comp hf).aestronglyMeasurable C
      (Eventually.of_forall (fun Y ↦ by simpa only [Complex.norm_conj] using hB (X, Y)))
  let g := hf₂.toLp (fun Y ↦ conj (f Y))
  let r := (projectedHeatKernelRow b (.bounded v) (add_pos hs ht) X).val
  have hCoeff : HasSum (fun i ↦ conj ((w i : ℂ) * u i X) • u i) r := hX
  have hMap := hCoeff.mapL (innerSL ℂ g)
  have hR : innerSL ℂ g r =
      ∫ Y, (symmetrizedHeatKernel b (.bounded v) (s + t) (X, Y) : ℂ) * f Y := by
    rw [innerSL_apply_apply, inner_conj_toLp_eq_integral hf₂]
    apply integral_congr_ae
    filter_upwards [projectedHeatKernelRow_ae_symmetrizedKernel b (.bounded v) (add_pos hs ht) X]
      with Y hY
    rw [show r Y = _ from hY]
  rw [hR] at hMap
  convert hMap using 1
  funext i
  rw [map_smul, innerSL_apply_apply, inner_conj_toLp_eq_integral hf₂, smul_eq_mul, map_mul,
    Complex.conj_ofReal, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun Y ↦ mul_assoc ((w i : ℂ) * conj (u i X)) (u i Y) (f Y))

set_option maxHeartbeats 1100000 in
/-- The physical symmetrized endpoint kernel may be tested termwise
against any bounded measurable complex function of the two endpoints. -/
theorem integral_symmetrizedBoundedKernel_eq_tsum (b : Box)
    (v : BoundedRepulsion) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {F : LabelledEndpoints b → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hF : Measurable F) (hB : ∀ p, ‖F p‖ ≤ C) :
    let u (i : BoundedEigenIndex b v) := (boundedEigenbasis b v i).val
    let w (i : BoundedEigenIndex b v) := Real.exp (-(s + t) * boundedEigenenergy b v i)
    (∫ p, (symmetrizedHeatKernel b (.bounded v) (s + t) p : ℂ) * F p ∂EndpointVolume b) =
      ∑' i, ∫ p, (w i : ℂ) * conj (u i p.1) * u i p.2 * F p ∂EndpointVolume b := by
  intro u w
  let _ := countable_boundedEigenIndex b v
  let μ := (volume : Measure (Configuration b))
  let K (p : LabelledEndpoints b) := (symmetrizedHeatKernel b (.bounded v) (s + t) p : ℂ) * F p
  let D (i : BoundedEigenIndex b v) (p : LabelledEndpoints b) :=
    (w i : ℂ) * conj (u i p.1) * u i p.2 * F p
  let A (i : BoundedEigenIndex b v) (X : Configuration b) := ∫ Y, D i (X, Y) ∂μ
  let R := μ.real univ + 1
  have hInt (i : BoundedEigenIndex b v) : Integrable (u i) μ :=
    (Lp.memLp (u i)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hR (i : BoundedEigenIndex b v) : (∫ X, ‖u i X‖ ∂μ) ≤ R := by
    have hNorm : ‖u i‖ = 1 := (boundedEigenbasis b v).orthonormal.norm_eq_one i
    simpa only [hNorm, one_pow, R] using integral_norm_le_volume_add_norm_sq (u i)
  have hD (i : BoundedEigenIndex b v) := integrable_weighted_rankOne (hInt i) hF hB (w i)
    (Real.exp_pos _).le
  have hAB (i : BoundedEigenIndex b v) :
      (∫ X, ‖A i X‖ ∂μ) ≤ C * R ^ 2 * w i := by
    have hDi := (hD i).1
    calc
      _ ≤ ∫ X, ∫ Y, ‖D i (X, Y)‖ ∂μ ∂μ :=
        integral_mono hDi.integral_prod_left.norm hDi.integral_norm_prod_left
          (fun X ↦ norm_integral_le_integral_norm _)
      _ = ∫ p, ‖D i p‖ ∂μ.prod μ := (integral_prod _ hDi.norm).symm
      _ ≤ C * (∫ X, ‖u i X‖ ∂μ) ^ 2 * w i := (hD i).2
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (integral_nonneg (fun X ↦ norm_nonneg (u i X))) (hR i) 2) hC)
        (Real.exp_pos _).le
  have hSum : Summable (fun i ↦ ∫ X, ‖A i X‖ ∂μ) :=
    ((summable_boundedHeatWeights b v (add_pos hs ht)).mul_left (C * R ^ 2)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) hAB
  have hA : HasSum (fun i ↦ ∫ X, A i X ∂μ) (∫ X, ∑' i, A i X ∂μ) :=
    hasSum_integral_of_summable_integral_norm (fun i ↦ (hD i).1.integral_prod_left) hSum
  have hRows : (fun X ↦ ∑' i, A i X) =ᵐ[μ] fun X ↦ ∫ Y, K (X, Y) ∂μ := by
    filter_upwards [projectedBoundedKernelRow_test_hasSum_ae b v hs ht hF hB] with X hX
    exact hX.tsum_eq
  obtain ⟨M, hM, hKB⟩ := symmetrizedHeatKernel_bounded b (.bounded v) (add_pos hs ht)
  have hKi : Integrable K (μ.prod μ) := by
    have hKm : Measurable K := (Complex.continuous_ofReal.measurable.comp
      (measurable_symmetrizedHeatKernel b (.bounded v) (s + t))).mul hF
    apply (integrable_const (M * C)).mono' hKm.aestronglyMeasurable
    refine Eventually.of_forall (fun p ↦ ?_)
    change ‖(symmetrizedHeatKernel b (.bounded v) (s + t) p : ℂ) * F p‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (symmetrizedHeatKernel_nonneg b (.bounded v) _ _)]
    exact mul_le_mul (hKB p) (hB p) (norm_nonneg _) hM
  change (∫ p, K p ∂μ.prod μ) = ∑' i, ∫ p, D i p ∂μ.prod μ
  calc
    _ = ∫ X, ∫ Y, K (X, Y) ∂μ ∂μ := integral_prod _ hKi
    _ = ∫ X, ∑' i, A i X ∂μ := (integral_congr_ae hRows).symm
    _ = ∑' i, ∫ X, A i X ∂μ := hA.tsum_eq.symm
    _ = _ := tsum_congr (fun i ↦ (integral_prod _ (hD i).1).symm)



private def unrestrictedSectorEmbedding (b : Box) : BosonicL2 b →L[ℂ] HardSphereL2 b (-1) :=
  (ContinuousLinearMap.id ℂ (BosonicL2 b)).codRestrict (hardSphereSubmodule b (-1)) (fun ψ ↦
    (mem_hardSphereSubmodule b (-1) ψ).mpr (Eventually.of_forall (fun X hX ↦ False.elim
      (hX ((mem_hardSphereDomain_iff_ne b (-1) X).mpr (fun _ _ _ ↦
        (by norm_num : (-1 : ℝ) < 0).trans_le (Real.sqrt_nonneg _)))))))

/-- Product annihilation in the uncompressed bosonic space. The existing
construction is evaluated at a negative exclusion radius, where the
support condition holds for every configuration. -/
def boundedColdSmearedAnnihilationProduct (b : Box) (m k : ℕ)
    (g : Fin k → ColdTorusL2 b.side) :
    BosonicL2 (b.withParticles (m + k)) →L[ℂ] BosonicL2 (b.withParticles m) :=
  (hardSphereSubmodule (b.withParticles m) (-1)).subtypeL.comp
    ((hardSphereSmearedAnnihilationProduct b (-1) m k g).comp
      (unrestrictedSectorEmbedding (b.withParticles (m + k))))

private theorem boundedHeat_kernelPairing_nativeCold (b : Box) (v : BoundedRepulsion) {r : ℝ}
    (hr : 0 < r) (x y : BosonicL2 b) :
    ⟪x, boundedHeat b v r y⟫_ℂ =
      ∫ p : LabelledEndpoints b, conj (x.val p.1) *
        (interactionKernel b (.bounded v) r p : ℂ) * y.val p.2 ∂EndpointVolume b := by
  have h := DFunLike.congr_fun (softConfigurationHeat_comp_subtypeL b v hr.le) y
  change softConfigurationHeat b v r y.val = (boundedHeat b v r y).val at h
  change ⟪x.val, (boundedHeat b v r y).val⟫_ℂ = _
  rw [← h, softConfigurationHeat_of_nonneg b v hr.le]
  exact labelledHeat_kernelPairing b (.bounded v) hr _ _

set_option maxHeartbeats 1050000 in
/-- Applying one positive-time heat kernel to a physical eigenvector
gives a measurable bounded representative of that vector. -/
theorem exists_bounded_softEigenvector_representative (b : Box) (v : BoundedRepulsion)
    (i : BoundedEigenIndex b v) :
    ∃ (M : ℝ) (F : Configuration b → ℂ), Measurable F ∧ (∀ X, ‖F X‖ ≤ M) ∧
      (boundedEigenbasis b v i).val =ᵐ[volume] F := by
  let t : ℝ := 1
  have ht : 0 < t := zero_lt_one
  let z : ℂ := Real.exp (-t * boundedEigenenergy b v i)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  let f := (boundedEigenbasis b v i).val
  let K := interactionKernel b (.bounded v) t
  let G (X : Configuration b) := ∫ Y, (K (X, Y) : ℂ) * f Y
  let F (X : Configuration b) := z⁻¹ * G X
  have hf : Measurable f := (Lp.stronglyMeasurable f).measurable
  have hK : Measurable K := measurable_interactionKernel b (.bounded v) t
  have hG : Measurable G := ((Complex.continuous_ofReal.measurable.comp hK).mul
    (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨C, hC, hKBound⟩ := interactionKernel_bounded b (.bounded v) ht
  have hfI : Integrable f (volume : Measure (Configuration b)) :=
    (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine ⟨‖z⁻¹‖ * (C * ∫ Y, ‖f Y‖), F, hG.const_mul _, fun X ↦ ?_, ?_⟩
  · have hInt : Integrable (fun Y ↦ C * ‖f Y‖) (volume : Measure (Configuration b)) := hfI.norm.const_mul _
    have hb : ‖G X‖ ≤ ∫ Y, C * ‖f Y‖ := by
      apply norm_integral_le_of_norm_le hInt
      refine Eventually.of_forall (fun Y ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (interactionKernel_nonneg b (.bounded v) t _)]
      exact mul_le_mul_of_nonneg_right (hKBound _) (norm_nonneg _)
    change ‖z⁻¹ * G X‖ ≤ ‖z⁻¹‖ * (C * ∫ Y, ‖f Y‖)
    rw [norm_mul, ← integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  · have hE : labelledHeat b (.bounded v) t ht f = z • f := labelledHeat_bounded_eigenvector b v ht i
    have hRow (X : Configuration b) : ⟪heatKernelRow b (.bounded v) ht X, f⟫_ℂ = G X := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [heatKernelRow_ae b (.bounded v) ht X] with Y hY
      rw [RCLike.inner_apply, hY, Complex.conj_ofReal]
      exact mul_comm _ _
    filter_upwards [labelledHeat_ae_inner_heatKernelRow b (.bounded v) ht f, Lp.coeFn_smul z f] with X hX hZ
    have h : z * f X = G X := by rw [← hRow, ← hX, hE]; exact hZ.symm
    change f X = z⁻¹ * G X
    rw [← h, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]


set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem boundedHeat_pairing_hasSum (b : Box) (v : BoundedRepulsion) {r : ℝ}
    (hr : 0 ≤ r) (x y : BosonicL2 b) :
    let U := boundedEigenbasis b v
    HasSum (fun i ↦ (Real.exp (-r * boundedEigenenergy b v i) : ℂ) *
      ⟪U i, y⟫_ℂ * conj ⟪U i, x⟫_ℂ) ⟪x, boundedHeat b v r y⟫_ℂ := by
  intro U
  let H := boundedHeat b v r
  let L : BosonicL2 b →L[ℂ] ℂ := innerSL ℂ x
  have h := ((U.hasSum_repr y).mapL H).mapL L
  change HasSum _ (L (H y))
  convert h using 1
  funext i
  change _ = L (H (U.repr y i • U i))
  rw [map_smul, map_smul, HilbertBasis.repr_apply_apply]
  change _ = ⟪U i, y⟫_ℂ • ⟪x, boundedHeat b v r (U i)⟫_ℂ
  rw [boundedHeat_eigenbasis b v hr, inner_smul_right (𝕜 := ℂ) (E := BosonicL2 b),
    smul_eq_mul, ← inner_conj_symm x (U i)]
  ring

/-- Test the full-sector endpoints against the bath heat kernel and one
rank-one product of smeared waves on the removed coordinates. -/
def boundedColdArcSmearedProductTest (b : Box) (m k : ℕ) (v : BoundedRepulsion) (s : ℝ)
    (g : Fin k → Torus b.side → ℂ) (p : LabelledEndpoints (b.withParticles (m + k))) : ℂ :=
  let q := splitLoopEndpoints (b.withParticles (m + k)) (finSumFinEquiv : Fin m ⊕ Fin k ≃ Fin (m + k)) p
  (interactionKernel (b.withParticles m) (.bounded v) s q.1 : ℂ) *
    (smearedArcWave b k g q.2.1 * conj (smearedArcWave b k g q.2.2))

theorem measurable_boundedColdArcSmearedProductTest (b : Box) (m k : ℕ) (v : BoundedRepulsion)
    (s : ℝ) {g : Fin k → Torus b.side → ℂ} (hg : ∀ i, Measurable (g i)) :
    Measurable (boundedColdArcSmearedProductTest b m k v s g) := by
  let E := splitLoopEndpoints (b.withParticles (m + k)) (finSumFinEquiv : Fin m ⊕ Fin k ≃ Fin (m + k))
  have hG := measurable_smearedArcWave b k hg
  exact ((Complex.continuous_ofReal.measurable.comp (measurable_interactionKernel _ (.bounded v) s)).comp
    E.measurable.fst).mul ((hG.comp E.measurable.snd.fst).mul
      (Complex.continuous_conj.measurable.comp (hG.comp E.measurable.snd.snd)))

private theorem exists_bound_boundedColdArcSmearedProductTest (b : Box) (m k : ℕ) (v : BoundedRepulsion)
    {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M) {g : Fin k → Torus b.side → ℂ} (hG : ∀ i x, ‖g i x‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖boundedColdArcSmearedProductTest b m k v s g p‖ ≤ C := by
  obtain ⟨K, hK, hBound⟩ := interactionKernel_bounded (b.withParticles m) (.bounded v) hs
  refine ⟨K * (M ^ k * M ^ k), by positivity, fun p ↦ ?_⟩
  unfold boundedColdArcSmearedProductTest
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg
    (interactionKernel_nonneg _ (.bounded v) s _)]
  exact mul_le_mul (hBound _) (mul_le_mul (norm_smearedArcWave_le b k hG _)
    (norm_smearedArcWave_le b k hG _) (norm_nonneg _) (pow_nonneg hM _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hK

set_option maxHeartbeats 2200000 in
private theorem integral_boundedColdArcSmearedProductTest_pairing (b : Box) (m k : ℕ)
    (v : BoundedRepulsion) {s : ℝ} (hs : 0 < s)
    (g : Fin k → Lp ℂ 2 (volume : Measure (Torus b.side))) (g₀ : Fin k → Torus b.side → ℂ)
    (hg : ∀ i, Measurable (g₀ i)) {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ i x, ‖g₀ i x‖ ≤ M)
    (hgEq : ∀ i, g i =ᵐ[volume] g₀ i) (i : BoundedEigenIndex (b.withParticles (m + k)) v) :
    let A := b.withParticles m
    let B := b.withParticles (m + k)
    let ψ := boundedEigenbasis B v i
    let D := boundedColdSmearedAnnihilationProduct b m k g
    ((m + k).descFactorial k : ℂ) * (∫ p : LabelledEndpoints B, conj (ψ.val p.1) * ψ.val p.2 *
      boundedColdArcSmearedProductTest b m k v s g₀ p ∂EndpointVolume B) =
      ⟪D ψ, boundedHeat A v s (D ψ)⟫_ℂ := by
  intro A B ψ D
  obtain ⟨N, F, hF, hFB, hψ⟩ := exists_bounded_softEigenvector_representative B v i
  let X := Configuration A
  let Z := Configuration (b.withParticles k)
  let μ := (volume : Measure X)
  let ν := (volume : Measure Z)
  let E := splitLoopEndpoints B (finSumFinEquiv : Fin m ⊕ Fin k ≃ Fin B.particles)
  let K (p : X × X) := (interactionKernel A (.bounded v) s p : ℂ)
  let u (p : X × Z) := conj (smearedArcWave b k g₀ p.2) * F (joinConfiguration m k b.side p)
  let V (Y : X) := ∫ z, u (Y, z) ∂ν
  let d : ℂ := (Real.sqrt ((m + k).descFactorial k : ℝ) : ℂ)
  have hN : 0 ≤ N := (norm_nonneg (F 0)).trans (hFB _)
  have hK : Measurable K := Complex.continuous_ofReal.measurable.comp (measurable_interactionKernel A (.bounded v) s)
  have hu : Measurable u := (Complex.continuous_conj.measurable.comp
    ((measurable_smearedArcWave b k hg).comp measurable_snd)).mul
      (hF.comp (joinConfiguration_continuous m k b.side).measurable)
  have huB (p : X × Z) : ‖u p‖ ≤ M ^ k * N := by
    dsimp only [u]
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (norm_smearedArcWave_le b k hgB _) (hFB _) (norm_nonneg _) (pow_nonneg hM _)
  obtain ⟨K₀, hK₀, hKB⟩ := interactionKernel_bounded A (.bounded v) hs
  have hKBound (p : X × X) : ‖K p‖ ≤ K₀ := by
    dsimp only [K]
    rw [Complex.norm_real, Real.norm_of_nonneg (interactionKernel_nonneg A (.bounded v) s p)]
    exact hKB p
  have hV : (D ψ).val =ᵐ[μ] fun Y ↦ d * V Y := by
    simpa only [D, boundedColdSmearedAnnihilationProduct, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, d, V, u, smearedArcWave, map_prod] using
      hardSphereSmearedAnnihilationProduct_ae_of_bounded b (-1) m k g g₀ M hM hg hgB hgEq
        (unrestrictedSectorEmbedding B ψ) F N hN hF hFB hψ
  have hRepack (p : (X × X) × (Z × Z)) : E.symm p =
      (joinConfiguration m k b.side (p.1.1, p.2.1), joinConfiguration m k b.side (p.1.2, p.2.2)) := by
    apply E.injective
    rw [E.apply_symm_apply]
    exact (splitLoopEndpoints_joinConfiguration b m k p.1 p.2).symm
  have hEndpoint :
      (∫ p : LabelledEndpoints B, conj (F p.1) * F p.2 * boundedColdArcSmearedProductTest b m k v s g₀ p ∂EndpointVolume B) =
        ∫ q : LabelledEndpoints A, K q * (conj (V q.1) * V q.2) ∂EndpointVolume A := by
    let G := fun p : LabelledEndpoints B ↦ conj (F p.1) * F p.2 * boundedColdArcSmearedProductTest b m k v s g₀ p
    have hE := measurePreserving_splitLoopEndpoints B (finSumFinEquiv : Fin m ⊕ Fin k ≃ Fin B.particles)
    calc
      _ = ∫ p : (X × X) × (Z × Z), G (E.symm p) ∂(μ.prod μ).prod (ν.prod ν) :=
        ((hE.symm E).integral_comp E.symm.measurableEmbedding G).symm
      _ = ∫ p : (X × X) × (Z × Z), K p.1 * (conj (u (p.1.1, p.2.1)) * u (p.1.2, p.2.2))
          ∂(μ.prod μ).prod (ν.prod ν) := by
        apply integral_congr_ae
        refine Eventually.of_forall (fun p ↦ ?_)
        have hEval : boundedColdArcSmearedProductTest b m k v s g₀ (E.symm p) =
            K p.1 * (smearedArcWave b k g₀ p.2.1 * conj (smearedArcWave b k g₀ p.2.2)) := by
          change K (E (E.symm p)).1 * (smearedArcWave b k g₀ (E (E.symm p)).2.1 *
            conj (smearedArcWave b k g₀ (E (E.symm p)).2.2)) = _
          rw [E.apply_symm_apply]
        have h₀ := congrArg Prod.fst (hRepack p)
        have h₁ := congrArg Prod.snd (hRepack p)
        simp [G, hEval, h₀, h₁, u]
        ring
      _ = _ := integral_bounded_split_waves μ ν hK hu hu hK₀ (mul_nonneg (pow_nonneg hM _) hN) hKBound huB huB
  have hψ₁ := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Configuration B)))
    (ν := (volume : Measure (Configuration B)))).ae hψ
  have hψ₂ := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Configuration B)))
    (ν := (volume : Measure (Configuration B)))).ae hψ
  have hV₁ := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hV
  have hV₂ := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hV
  have hd : conj d = d := Complex.conj_ofReal _
  have hd₂ : d * d = ((m + k).descFactorial k : ℂ) := by
    rw [show d = (Real.sqrt ((m + k).descFactorial k : ℝ) : ℂ) from rfl, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    norm_cast
  calc
    _ = ((m + k).descFactorial k : ℂ) * (∫ p : LabelledEndpoints B, conj (F p.1) * F p.2 *
        boundedColdArcSmearedProductTest b m k v s g₀ p ∂EndpointVolume B) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hψ₁, hψ₂] with p hp h'p
      change ψ.val p.1 = F p.1 at hp
      change ψ.val p.2 = F p.2 at h'p
      rw [hp, h'p]
    _ = _ := by
      rw [hEndpoint, boundedHeat_kernelPairing_nativeCold A v hs, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hV₁, hV₂] with p hp h'p
      change (D ψ).val p.1 = d * V p.1 at hp
      change (D ψ).val p.2 = d * V p.2 at h'p
      rw [hp, h'p, map_mul, hd, ← hd₂]
      dsimp only [K]
      ring

set_option maxHeartbeats 2300000 in
/-- The physical finite-product endpoint test at the complementary duration
has the exact spectral expansion in the bath and full sectors. -/
theorem descFactorial_mul_integral_boundedColdArcSmearedProductTest_eq_trace (b : Box) (m k : ℕ)
    (v : BoundedRepulsion) (T : Temperature) {s : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹)
    (g : Fin k → Lp ℂ 2 (volume : Measure (Torus b.side))) (g₀ : Fin k → Torus b.side → ℂ)
    (hg : ∀ i, Measurable (g₀ i)) {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ i x, ‖g₀ i x‖ ≤ M) (hgEq : ∀ i, g i =ᵐ[volume] g₀ i)
    (hA : 0 < partitionFunction (boundedEigenenergy (b.withParticles m) v) T)
    (hB : 0 < partitionFunction (boundedEigenenergy (b.withParticles (m + k)) v) T) :
    let A := b.withParticles m
    let B := b.withParticles (m + k)
    let D := boundedColdSmearedAnnihilationProduct b m k g
    ((m + k).descFactorial k : ℂ) * (∫ p : LabelledEndpoints B,
      (symmetrizedHeatKernel B (.bounded v) (T.val⁻¹ - s) p : ℂ) *
        boundedColdArcSmearedProductTest b m k v s g₀ p ∂EndpointVolume B) =
      ∑' p, bufferedSpectralEntry (boundedEigenbasis A v) (boundedEigenbasis B v)
        (boltzmannWeight (boundedEigenenergy A v) T) (boltzmannWeight (boundedEigenenergy B v) T)
        D D (s / T.val⁻¹) p := by
  intro A B D
  let β := T.val⁻¹
  let t := β - s
  let r := s / β
  have hβ : 0 < β := inv_pos.mpr T.property
  have ht : 0 < t := sub_pos.mpr hShort
  have hr : 0 ≤ r := div_nonneg hs.le hβ.le
  have hr' : r ≤ 1 := (div_le_one₀ hβ).mpr hShort.le
  have hTimeA : T.val⁻¹ * r = s := mul_div_cancel₀ s hβ.ne'
  have hTimeB : T.val⁻¹ * (1 - r) = t := by
    change β * (1 - r) = _
    rw [mul_sub, mul_one, hTimeA]
  let Φ := boundedColdArcSmearedProductTest b m k v s g₀
  let z (i : BoundedEigenIndex B v) := (boundedEigenbasis B v i).val
  let w (i : BoundedEigenIndex B v) := Real.exp (-t * boundedEigenenergy B v i)
  let V (i : BoundedEigenIndex B v) := ∫ p : LabelledEndpoints B, conj (z i p.1) * z i p.2 * Φ p ∂EndpointVolume B
  let G := bufferedSpectralEntry (boundedEigenbasis A v) (boundedEigenbasis B v)
    (boltzmannWeight (boundedEigenenergy A v) T) (boltzmannWeight (boundedEigenenergy B v) T) D D r
  let n : ℂ := ((m + k).descFactorial k : ℂ)
  obtain ⟨C, hC, hΦ⟩ := exists_bound_boundedColdArcSmearedProductTest b m k v hs hM hgB
  have hHalf := half_pos ht
  have hTest := integral_symmetrizedBoundedKernel_eq_tsum B v hHalf hHalf hC
    (measurable_boundedColdArcSmearedProductTest b m k v s hg) hΦ
  dsimp only at hTest
  rw [show t / 2 + t / 2 = t from by ring] at hTest
  have hInt (i : BoundedEigenIndex B v) :
      (∫ p : LabelledEndpoints B, (w i : ℂ) * conj (z i p.1) * z i p.2 * Φ p ∂EndpointVolume B) =
        (w i : ℂ) * V i := by
    dsimp only [V]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun p ↦ by ac_rfl)
  let _ : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
  let _ : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
  have hSum : Summable G := summable_bufferedBoltzmannEntry
    (H := BosonicL2 A) (K := BosonicL2 B) (boundedEigenbasis A v) (boundedEigenbasis B v)
    (boundedEigenbasis A v).orthonormal (boundedEigenbasis B v).orthonormal
    (boundedEigenenergy A v) (boundedEigenenergy B v) T
    (boundedBoltzmannTrace A v T).1 (boundedBoltzmannTrace B v T).1 hA hB D D hr hr'
  have hPair (i : BoundedEigenIndex B v) : n * V i =
      ⟪D (boundedEigenbasis B v i), boundedHeat A v s (D (boundedEigenbasis B v i))⟫_ℂ :=
    integral_boundedColdArcSmearedProductTest_pairing b m k v hs g g₀ hg hM hgB hgEq i
  have hCol (i : BoundedEigenIndex B v) : HasSum (fun j ↦ G (j, i)) ((w i : ℂ) * (n * V i)) := by
    rw [hPair]
    have h := (boundedHeat_pairing_hasSum A v hs.le (D (boundedEigenbasis B v i))
      (D (boundedEigenbasis B v i))).mul_left (w i : ℂ)
    convert h using 1
    funext j
    dsimp only [G, bufferedSpectralEntry]
    rw [boltzmannWeight_rpow_eq_heatWeight, boltzmannWeight_rpow_eq_heatWeight, hTimeA, hTimeB, Complex.ofReal_mul]
    dsimp only [w]
    ring
  let e := Equiv.prodComm (BoundedEigenIndex B v) (BoundedEigenIndex A v)
  have hSwap : Summable (G ∘ e) := e.summable_iff.mpr hSum
  have hDouble : (∑' i, ∑' j, G (j, i)) = ∑' p, G p :=
    (hSwap.tsum_prod' (fun i ↦ (hCol i).summable)).symm.trans (e.tsum_eq G)
  change n * (∫ p, (symmetrizedHeatKernel B (.bounded v) t p : ℂ) * Φ p ∂EndpointVolume B) = ∑' p, G p
  rw [hTest]
  change n * (∑' i, ∫ p : LabelledEndpoints B, (w i : ℂ) * conj (z i p.1) * z i p.2 * Φ p ∂EndpointVolume B) = _
  simp_rw [hInt, ← tsum_mul_left]
  refine (tsum_congr (fun i ↦ ?_)).trans hDouble
  rw [(hCol i).tsum_eq]
  ring


/-- Rank-one test of the positive physical finite-product removal kernel. -/
def boundedColdRemovedArcSmearedProductIntegral (b : Box) (m k : ℕ) (v : BoundedRepulsion)
    (s rest : ℝ) (g₀ : Fin k → Torus b.side → ℂ) : ℂ :=
  ∫ p : LabelledEndpoints (b.withParticles k),
    ((canonicalSubperiodRemovedArcKernel b m k (.bounded v) s rest p).toReal : ℂ) *
      (smearedArcWave b k g₀ p.2 * conj (smearedArcWave b k g₀ p.1)) ∂EndpointVolume (b.withParticles k)

set_option maxHeartbeats 1600000 in
/-- The actual removed arc tested by a product of rank-one kernels is
the full-sector endpoint trace with the bath weight on its paired
coordinates. -/
theorem boundedColdRemovedArcSmearedProductIntegral_eq_endpointTest (b : Box) (m k : ℕ)
    (v : BoundedRepulsion) {s rest : ℝ} (hs : 0 < s) (hRest : 0 < rest)
    {g₀ : Fin k → Torus b.side → ℂ} (hg : ∀ i, Measurable (g₀ i)) {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ i x, ‖g₀ i x‖ ≤ M) :
    boundedColdRemovedArcSmearedProductIntegral b m k v s rest g₀ =
      ∫ p : LabelledEndpoints (b.withParticles (m + k)),
        (symmetrizedHeatKernel (b.withParticles (m + k)) (.bounded v) rest p : ℂ) *
          boundedColdArcSmearedProductTest b m k v s g₀ p ∂EndpointVolume (b.withParticles (m + k)) := by
  let A := b.withParticles m
  let B := b.withParticles (m + k)
  let C := b.withParticles k
  let X := LabelledEndpoints A
  let Y := LabelledEndpoints C
  let μ := EndpointVolume A
  let ν := EndpointVolume C
  let E := splitLoopEndpoints B (finSumFinEquiv : Fin m ⊕ Fin k ≃ Fin B.particles)
  let K := bridgeEndpointKernel A s (interactionPathWeight A (.bounded v) s)
  let H := symmetrizedHeatKernel B (.bounded v) rest
  let J (q : X × Y) : LabelledEndpoints B :=
    (joinConfiguration m k b.side (q.1.2, q.2.2), joinConfiguration m k b.side (q.1.1, q.2.1))
  let U (p : Y) := smearedArcWave b k g₀ p.2 * conj (smearedArcWave b k g₀ p.1)
  let F (q : X × Y) := (K q.1).toReal * H (J q)
  have hK : Measurable K := measurable_bridgeEndpointKernel A s (measurable_interactionPathWeight A (.bounded v) s)
  have hH : Measurable H := measurable_symmetrizedHeatKernel B (.bounded v) rest
  have hJoin := (joinConfiguration_continuous m k b.side).measurable
  have hJ : Measurable J :=
    (hJoin.comp (measurable_fst.snd.prodMk measurable_snd.snd)).prodMk
      (hJoin.comp (measurable_fst.fst.prodMk measurable_snd.fst))
  have hG := measurable_smearedArcWave b k hg
  have hU : Measurable U := (hG.comp measurable_snd).mul
    (Complex.continuous_conj.measurable.comp (hG.comp measurable_fst))
  have hF : Measurable F := (hK.ennreal_toReal.comp measurable_fst).mul (hH.comp hJ)
  obtain ⟨C₁, hC₁, hKBound⟩ := bridgeEndpointKernel_bounded A hs
    (interactionPathWeight_le_one A (.bounded v) hs.le)
  obtain ⟨C₂, hC₂, hHBound⟩ := symmetrizedHeatKernel_bounded B (.bounded v) hRest
  have hKF (p : X) : K p ≠ ∞ := ((hKBound p).trans_lt hC₁.lt_top).ne
  have hF₀ (q : X × Y) : 0 ≤ F q :=
    mul_nonneg ENNReal.toReal_nonneg (symmetrizedHeatKernel_nonneg B (.bounded v) _ _)
  have hFB (q : X × Y) : F q ≤ C₁.toReal * C₂ :=
    mul_le_mul (ENNReal.toReal_mono hC₁ (hKBound q.1)) (hHBound _) (symmetrizedHeatKernel_nonneg B (.bounded v) _ _)
      ENNReal.toReal_nonneg
  have hFI (p : Y) : Integrable (fun q : X ↦ F (q, p)) μ :=
    (integrable_const (C₁.toReal * C₂)).mono' (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall (fun q ↦ by rw [Real.norm_of_nonneg (hF₀ (q, p))]; exact hFB (q, p)))
  have hRow (p : Y) :
      ((canonicalSubperiodRemovedArcKernel b m k (.bounded v) s rest p).toReal : ℂ) = ∫ q : X, (F (q, p) : ℂ) ∂μ := by
    have h' (q : X) : K q * ENNReal.ofReal (H (J (q, p))) = ENNReal.ofReal (F (q, p)) := by
      dsimp only [F]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hKF q)]
    change ((∫⁻ q : X, K q * ENNReal.ofReal (H (J (q, p))) ∂μ).toReal : ℂ) = _
    simp_rw [h']
    rw [← ofReal_integral_eq_lintegral_ofReal (hFI p) (Eventually.of_forall (fun q ↦ hF₀ (q, p))),
      ENNReal.toReal_ofReal (integral_nonneg (fun q ↦ hF₀ (q, p)))]
    exact (Complex.ofRealCLM.integral_comp_comm (hFI p)).symm
  let W (q : X × Y) := (F q : ℂ) * U q.2
  have hW : Measurable W := (Complex.continuous_ofReal.measurable.comp hF).mul (hU.comp measurable_snd)
  have hWI : Integrable W (μ.prod ν) := by
    apply (integrable_const (C₁.toReal * C₂ * (M ^ k * M ^ k))).mono' hW.aestronglyMeasurable
    refine Eventually.of_forall (fun q ↦ ?_)
    dsimp only [W, U]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hF₀ q), norm_mul, Complex.norm_conj]
    exact mul_le_mul (hFB q) (mul_le_mul (norm_smearedArcWave_le b k hgB _) (norm_smearedArcWave_le b k hgB _) (norm_nonneg _) (pow_nonneg hM _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg ENNReal.toReal_nonneg hC₂)
  let V (p : LabelledEndpoints B) := (H p : ℂ) * boundedColdArcSmearedProductTest b m k v s g₀ p
  have hV : Measurable V := (Complex.continuous_ofReal.measurable.comp hH).mul
    (measurable_boundedColdArcSmearedProductTest b m k v s hg)
  have hE : MeasurePreserving E (EndpointVolume B) (μ.prod ν) :=
    measurePreserving_splitLoopEndpoints B finSumFinEquiv
  have hSwap : MeasurePreserving (Prod.map Prod.swap Prod.swap : X × Y → X × Y) (μ.prod ν) (μ.prod ν) :=
    Measure.measurePreserving_swap.prod Measure.measurePreserving_swap
  have hVMap : MeasurePreserving J (μ.prod ν) (EndpointVolume B) := by
    have hJE (p : X × Y) : (E.symm ∘ Prod.map Prod.swap Prod.swap) p = J p := by
      apply E.injective
      rw [Function.comp_apply, E.apply_symm_apply]
      exact (splitLoopEndpoints_joinConfiguration b m k p.1.swap p.2.swap).symm
    rw [← funext hJE]
    exact (hE.symm E).comp hSwap
  have hKernelSym := interactionKernel_symmetric_ae A (.bounded v) hs
  calc
    _ = ∫ p : Y, (∫ q : X, (F (q, p) : ℂ) ∂μ) * U p ∂ν := by
      unfold boundedColdRemovedArcSmearedProductIntegral
      simp_rw [hRow]
      rfl
    _ = ∫ q, W q ∂μ.prod ν := by
      rw [integral_prod_symm W hWI]
      apply integral_congr_ae
      exact Eventually.of_forall (fun p ↦ (integral_mul_const _ _).symm)
    _ = ∫ q, V (J q) ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hKernelSym] with q hq
      have hJE : E (J q) = (q.1.swap, q.2.swap) :=
        splitLoopEndpoints_joinConfiguration b m k q.1.swap q.2.swap
      have hEval : boundedColdArcSmearedProductTest b m k v s g₀ (J q) =
          (interactionKernel A (.bounded v) s q.1.swap : ℂ) * U q.2 := by
        change (interactionKernel A (.bounded v) s (E (J q)).1 : ℂ) *
          (smearedArcWave b k g₀ (E (J q)).2.1 * conj (smearedArcWave b k g₀ (E (J q)).2.2)) = _
        rw [hJE]
        rfl
      rw [show V (J q) = (H (J q) : ℂ) * boundedColdArcSmearedProductTest b m k v s g₀ (J q) from rfl,
        hEval]
      change interactionKernel A (.bounded v) s q.1 = interactionKernel A (.bounded v) s q.1.swap at hq
      rw [← hq]
      change (↑((K q.1).toReal * H (J q)) : ℂ) * U q.2 = _
      rw [Complex.ofReal_mul]
      change ((K q.1).toReal : ℂ) * (H (J q) : ℂ) * U q.2 =
        (H (J q) : ℂ) * ((K q.1).toReal * U q.2)
      ring
    _ = _ := by
      rw [← hVMap.map_eq, integral_map hVMap.measurable.aemeasurable hV.aestronglyMeasurable]

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The normalized rank-one contribution is bounded by the two Gibbs
endpoint moments with precisely the physical time fractions. -/
theorem boundedColdRemovedArcSmearedProductIntegral_normalized_le_affine (b : Box) (m k : ℕ)
    (v : BoundedRepulsion) (T : Temperature) {s : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹)
    (g : Fin k → Lp ℂ 2 (volume : Measure (Torus b.side))) (g₀ : Fin k → Torus b.side → ℂ)
    (hg : ∀ i, Measurable (g₀ i)) {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ i x, ‖g₀ i x‖ ≤ M) (hgEq : ∀ i, g i =ᵐ[volume] g₀ i)
    (hA : 0 < partitionFunction (boundedEigenenergy (b.withParticles m) v) T)
    (hB : 0 < partitionFunction (boundedEigenenergy (b.withParticles (m + k)) v) T) :
    let A := b.withParticles m
    let B := b.withParticles (m + k)
    let D : BosonicL2 B →L[ℂ] BosonicL2 A :=
      boundedColdSmearedAnnihilationProduct b m k g
    letI : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
    letI : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
    let D' := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := BosonicL2 B) (F := BosonicL2 A) D
    let r := s / T.val⁻¹
    let Z := partitionFunction (boundedEigenenergy B v) T
    ((m + k).descFactorial k : ℝ) * (boundedColdRemovedArcSmearedProductIntegral b m k v s (T.val⁻¹ - s) g₀).re / Z ≤
      (1 - r) * ((∑' j, boltzmannWeight (boundedEigenenergy B v) T j * ‖D (boundedEigenbasis B v j)‖ ^ 2) / Z) +
      r * ((∑' i, boltzmannWeight (boundedEigenenergy A v) T i * ‖D' (boundedEigenbasis A v i)‖ ^ 2) / Z) := by
  intro A B D D' r Z
  let _ : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
  let _ : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
  let _ : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
  let _ : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
  let x := boltzmannWeight (boundedEigenenergy A v) T
  let y := boltzmannWeight (boundedEigenenergy B v) T
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hr : 0 ≤ r := div_nonneg hs.le hβ.le
  have hr' : r ≤ 1 := (div_le_one₀ hβ).mpr hShort.le
  have hEq := descFactorial_mul_integral_boundedColdArcSmearedProductTest_eq_trace b m k v T hs hShort g g₀ hg hM hgB hgEq hA hB
  dsimp only at hEq
  rw [← boundedColdRemovedArcSmearedProductIntegral_eq_endpointTest b m k v hs (sub_pos.mpr hShort) hg hM hgB] at hEq
  simp_rw [bufferedSpectralEntry_self_eq_ofReal] at hEq
  have hSum := tsum_coldDiagonalTraceTerm_le_affine (boundedEigenbasis A v) (boundedEigenbasis B v)
    x y (fun i ↦ (boltzmannWeight_pos (boundedEigenenergy A v) T i).le)
    (fun j ↦ (boltzmannWeight_pos (boundedEigenenergy B v) T j).le)
    (boundedBoltzmannTrace A v T).1 (boundedBoltzmannTrace B v T).1 hA hB D hr hr'
  have hSumm := summable_coldDiagonalTraceTerm (boundedEigenbasis A v) (boundedEigenbasis B v) x y
    (fun i ↦ (boltzmannWeight_pos (boundedEigenenergy A v) T i).le)
    (fun j ↦ (boltzmannWeight_pos (boundedEigenenergy B v) T j).le)
    (boundedBoltzmannTrace A v T).1 (boundedBoltzmannTrace B v T).1 hA hB D hr hr'
  change ((m + k).descFactorial k : ℂ) * (boundedColdRemovedArcSmearedProductIntegral b m k v s (T.val⁻¹ - s) g₀) =
    ∑' p, ((coldDiagonalTraceTerm (boundedEigenbasis A v) (boundedEigenbasis B v) x y D r p : ℝ) : ℂ) at hEq
  have hCast := Complex.ofRealCLM.map_tsum hSumm
  change ((∑' p, coldDiagonalTraceTerm (boundedEigenbasis A v) (boundedEigenbasis B v) x y D r p : ℝ) : ℂ) =
    ∑' p, ((coldDiagonalTraceTerm (boundedEigenbasis A v) (boundedEigenbasis B v) x y D r p : ℝ) : ℂ) at hCast
  rw [← hCast] at hEq
  have hRe := congrArg Complex.re hEq
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.ofReal_re] at hRe
  rw [hRe]
  exact (div_le_div_of_nonneg_right hSum hB.le).trans_eq (by
    dsimp only [x, y, Z, D']
    ring)


/-- The affine combination of the actual Gibbs endpoint moments at the two
ends of the finite short-arc removal strip, divided by the full-sector partition. -/
def boundedColdSmearedProductAffineMoment (b : Box) (m k : ℕ) (v : BoundedRepulsion) (T : Temperature) (s : ℝ)
    (g : Fin k → ColdTorusL2 b.side) : ℝ :=
  let A := b.withParticles m
  let B := b.withParticles (m + k)
  let D : BosonicL2 B →L[ℂ] BosonicL2 A :=
    boundedColdSmearedAnnihilationProduct b m k g
  letI : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
  letI : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
  let D' := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := BosonicL2 B) (F := BosonicL2 A) D
  let r := s / T.val⁻¹
  let Z := partitionFunction (boundedEigenenergy B v) T
  (1 - r) * ((∑' j, boltzmannWeight (boundedEigenenergy B v) T j * ‖D (boundedEigenbasis B v j)‖ ^ 2) / Z) +
    r * ((∑' i, boltzmannWeight (boundedEigenenergy A v) T i * ‖D' (boundedEigenbasis A v i)‖ ^ 2) / Z)

private theorem lintegral_boundedColdRemovedArcKernel_realRankOneProduct (b : Box) (m k : ℕ) (v : BoundedRepulsion)
    {s rest : ℝ} (hs : 0 < s) (hRest : 0 < rest) {f : Fin k → Torus b.side → ℝ}
    (hf : ∀ i, Measurable (f i)) (hf₀ : ∀ i x, 0 ≤ f i x) {M : ℝ} (hM : 0 ≤ M) (hB : ∀ i x, f i x ≤ M) :
    (∫⁻ p, canonicalSubperiodRemovedArcKernel b m k (.bounded v) s rest p *
        (∏ i, ENNReal.ofReal (f i (p.1 i) * f i (p.2 i))) ∂EndpointVolume (b.withParticles k)) =
      ENNReal.ofReal (boundedColdRemovedArcSmearedProductIntegral b m k v s rest (fun i x ↦ (f i x : ℂ))).re := by
  let X := LabelledEndpoints (b.withParticles k)
  let μ := EndpointVolume (b.withParticles k)
  let K := canonicalSubperiodRemovedArcKernel b m k (.bounded v) s rest
  let U (x : Configuration (b.withParticles k)) := ∏ i, f i (x i)
  let G (p : X) := (K p).toReal * (U p.1 * U p.2)
  obtain ⟨C, hC, hK⟩ := canonicalSubperiodRemovedArcKernel_uniform_bound b m k hs hRest
  have hFin (p : X) : K p ≠ ∞ := ((hK (.bounded v) p).trans_lt hC.lt_top).ne
  have hU : Measurable U := Finset.measurable_fun_prod _ fun i _ ↦ (hf i).comp (measurable_pi_apply i)
  have hU₀ (x) : 0 ≤ U x := Finset.prod_nonneg (fun i _ ↦ hf₀ i (x i))
  have hUB (x) : U x ≤ M ^ k := by
    unfold U
    rw [← show (∏ _ : Fin k, M) = M ^ k by simp]
    exact Finset.prod_le_prod₀ (fun i _ ↦ hf₀ i (x i)) (fun i _ ↦ hB i (x i))
  have hG : Measurable G :=
    (measurable_canonicalSubperiodRemovedArcKernel b m k (.bounded v) s rest).ennreal_toReal.mul
      ((hU.comp measurable_fst).mul (hU.comp measurable_snd))
  have hG₀ (p : X) : 0 ≤ G p :=
    mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (hU₀ p.1) (hU₀ p.2))
  have hGI : Integrable G μ := by
    apply (integrable_const (C.toReal * (M ^ k * M ^ k))).mono' hG.aestronglyMeasurable
    refine Eventually.of_forall (fun p ↦ ?_)
    rw [Real.norm_of_nonneg (hG₀ p)]
    exact mul_le_mul (ENNReal.toReal_mono hC (hK (.bounded v) p))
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
  have hRewrite : boundedColdRemovedArcSmearedProductIntegral b m k v s rest (fun i x ↦ (f i x : ℂ)) =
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

/-- The product of physical heat majorants is the integral of the
rank-one Gram test with one independent spectator coordinate per label. -/
theorem lintegral_subperiodRemovedArcKernel_mul_localizedHeatProduct_eq_feature
    (b : Box) (m k : ℕ) (v : Interaction) (s rest : ℝ) {h : ℝ} (hh : 0 < h)
    {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) :
    (∫⁻ p, canonicalSubperiodRemovedArcKernel b m k v s rest p *
      (∏ i, coldSingletonLocalizedHeatTest b h ψ (coldSingletonEndpoint (b.withParticles k) p i))
      ∂EndpointVolume (b.withParticles k)) =
      ∫⁻ z : Configuration (b.withParticles k), ∫⁻ p, canonicalSubperiodRemovedArcKernel b m k v s rest p *
        (∏ i, ENNReal.ofReal (coldLocalizedHeatFeature b.side h ψ (p.1 i) (z i) *
          coldLocalizedHeatFeature b.side h ψ (p.2 i) (z i))) ∂EndpointVolume (b.withParticles k) := by
  let X := LabelledEndpoints (b.withParticles k)
  let Y := Configuration (b.withParticles k)
  let μ := EndpointVolume (b.withParticles k)
  let ν : Measure Y := volume
  let K := canonicalSubperiodRemovedArcKernel b m k v s rest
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
  have hK := measurable_canonicalSubperiodRemovedArcKernel b m k v s rest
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
theorem lintegral_canonicalMarkedSubperiodUnorderedWeight_le_localizedHeatFeature
    (b : Box) (m k : ℕ) (v : Interaction) (T : Temperature) (α : Icc (0 : ℝ) 1)
    (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹ / 2)
    {w : ConfigurationPath 1 b.side → ℝ≥0∞} (hw : Measurable w) (q : ℝ≥0∞)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ)
    (hU : ∀ p, bridgeEndpointKernel (b.withParticles 1) s w p ≤ q * coldSingletonLocalizedHeatTest b h ψ p) :
    let B := b.withParticles (m + k)
    let z₀ := (ENNReal.ofReal (interactionPartitionFunction B v T))⁻¹
    (∫⁻ p, ∑ J ∈ (Finset.univ : Finset (Fin B.particles)).powersetCard k,
        ∏ i ∈ J, w (MarkedSegment.singleSegment (canonicalMarkedColdArm B T s hs hShort false p) i)
      ∂canonicalMarkedLoopMeasure B v T α) ≤
      (k.factorial : ℝ≥0∞)⁻¹ * (q ^ k * ((B.particles.descFactorial k : ℝ≥0∞) * z₀)) *
        ∫⁻ z : Configuration (b.withParticles k), ∫⁻ p, canonicalSubperiodRemovedArcKernel b m k v s (T.val⁻¹ - s) p *
          (∏ i, ENNReal.ofReal (coldLocalizedHeatFeature b.side h ψ (p.1 i) (z i) *
            coldLocalizedHeatFeature b.side h ψ (p.2 i) (z i))) ∂EndpointVolume (b.withParticles k) := by
  intro B z₀
  let K := canonicalSubperiodRemovedArcKernel b m k v s (T.val⁻¹ - s)
  let V (p : LabelledEndpoints (b.withParticles k)) (i : Fin k) :=
    coldSingletonLocalizedHeatTest b h ψ (coldSingletonEndpoint (b.withParticles k) p i)
  have hV (i : Fin k) : Measurable (fun p ↦ V p i) :=
    (measurable_coldSingletonLocalizedHeatTest b h hψ).comp
      ((measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply i).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply i).comp measurable_snd))
  have hBound := lintegral_canonicalMarkedSubperiodUnorderedWeight_le_endpointMajorant b m k v T α s hs hShort hw
    (fun p ↦ q * coldSingletonLocalizedHeatTest b h ψ p) hU
  dsimp only at hBound
  refine hBound.trans_eq ?_
  rw [← lintegral_subperiodRemovedArcKernel_mul_localizedHeatProduct_eq_feature b m k v s (T.val⁻¹ - s) hh hψ]
  have hProduct (p : LabelledEndpoints (b.withParticles k)) :
      K p * (∏ i, q * V p i) = q ^ k * (K p * ∏ i, V p i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_left_comm]
  change (k.factorial : ℝ≥0∞)⁻¹ * (((B.particles.descFactorial k : ℝ≥0∞) * z₀) *
    ∫⁻ p, K p * (∏ i, q * V p i) ∂EndpointVolume (b.withParticles k)) = _
  simp_rw [hProduct]
  have hKV : Measurable (fun p ↦ K p * ∏ i, V p i) :=
    (measurable_canonicalSubperiodRemovedArcKernel b m k v s (T.val⁻¹ - s)).mul
      (Finset.measurable_fun_prod _ fun i _ ↦ hV i)
  rw [lintegral_const_mul _ hKV]
  rw [show (∫⁻ p, K p * (∏ i, V p i) ∂EndpointVolume (b.withParticles k)) =
      ∫⁻ p, (∏ i, V p i) * K p ∂EndpointVolume (b.withParticles k) from
    lintegral_congr fun _ ↦ mul_comm _ _]
  ac_rfl


set_option maxHeartbeats 5000000 in
/-- Transfer the physical unordered short-arc coefficient to the affine
Gibbs moments of the product of localized heat annihilators. -/
theorem exists_lintegral_canonicalBoundedMarkedColdUnorderedWeight_le_affineHeatMoment
    (b : Box) (m k : ℕ) (v : BoundedRepulsion) (T : Temperature) (α : Icc (0 : ℝ) 1)
    (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹ / 2)
    {w : ConfigurationPath 1 b.side → ℝ≥0∞} (hw : Measurable w) (q : ℝ≥0∞)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (hU : ∀ p, bridgeEndpointKernel (b.withParticles 1) s w p ≤ q * coldSingletonLocalizedHeatTest b h ψ p)
    (hA : 0 < partitionFunction (boundedEigenenergy (b.withParticles m) v) T)
    (hB : 0 < partitionFunction (boundedEigenenergy (b.withParticles (m + k)) v) T) :
    let B := b.withParticles (m + k)
    ∃ g : Torus b.side → ColdTorusL2 b.side,
      (∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ)) ∧
      (∫⁻ p, ∑ J ∈ (Finset.univ : Finset (Fin B.particles)).powersetCard k,
          ∏ i ∈ J, w (MarkedSegment.singleSegment (canonicalMarkedColdArm B T s hs hShort false p) i)
        ∂canonicalMarkedLoopMeasure B (.bounded v) T α) ≤
          (k.factorial : ℝ≥0∞)⁻¹ * q ^ k *
            ∫⁻ z : Configuration (b.withParticles k),
              ENNReal.ofReal (boundedColdSmearedProductAffineMoment b m k v T s (fun i ↦ g (z i))) := by
  intro B
  let X := LabelledEndpoints (b.withParticles k)
  let Y := Configuration (b.withParticles k)
  let μ := EndpointVolume (b.withParticles k)
  let ν : Measure Y := volume
  let Z := partitionFunction (boundedEigenenergy B v) T
  let z₀ := (ENNReal.ofReal Z)⁻¹
  let n := ((m + k).descFactorial k : ℝ≥0∞)
  let K := canonicalSubperiodRemovedArcKernel b m k (.bounded v) s (T.val⁻¹ - s)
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
    ((measurable_canonicalSubperiodRemovedArcKernel b m k (.bounded v) s _).comp measurable_snd).mul
      (Finset.measurable_fun_prod _ fun i _ ↦ ((hF.comp (hL i)).mul (hF.comp (hR i))).ennreal_ofReal)
  have hSection (z : Y) : (n * z₀) * (∫⁻ p, W (z, p) ∂μ) ≤
      ENNReal.ofReal (boundedColdSmearedProductAffineMoment b m k v T s (fun i ↦ g (z i))) := by
    change (n * z₀) * (∫⁻ p, K p * (∏ i, ENNReal.ofReal (F (z i) (p.1 i) * F (z i) (p.2 i))) ∂μ) ≤ _
    rw [lintegral_boundedColdRemovedArcKernel_realRankOneProduct b m k v hs (sub_pos.mpr hS)
      (fun i ↦ hF' (z i)) (fun i ↦ hF₀ (z i)) ENNReal.toReal_nonneg (fun i ↦ hM (z i))]
    let L := (boundedColdRemovedArcSmearedProductIntegral b m k v s (T.val⁻¹ - s) (fun i ↦ Fr (z i))).re
    have hZ : 0 < Z := hB
    have hScale : (n * z₀) * ENNReal.ofReal L = ENNReal.ofReal (((m + k).descFactorial k : ℝ) * L / Z) := by
      rw [ENNReal.ofReal_div_of_pos hZ, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      change (n * z₀) * ENNReal.ofReal L = (n * ENNReal.ofReal L) * z₀
      ac_rfl
    change (n * z₀) * ENNReal.ofReal L ≤ _
    rw [hScale]
    apply ENNReal.ofReal_le_ofReal
    exact boundedColdRemovedArcSmearedProductIntegral_normalized_le_affine b m k v T hs hS (fun i ↦ g (z i))
      (fun i ↦ Fr (z i)) (fun i ↦ hFr (z i)) ENNReal.toReal_nonneg (fun i ↦ hNorm (z i))
      (fun i ↦ hg (z i)) hA hB
  refine (lintegral_canonicalMarkedSubperiodUnorderedWeight_le_localizedHeatFeature b m k (.bounded v) T α s hs hShort hw q hh hψ hU).trans ?_
  change (k.factorial : ℝ≥0∞)⁻¹ * (q ^ k * (n * z₀)) * (∫⁻ z, ∫⁻ p, W (z, p) ∂μ ∂ν) ≤ _
  have hIntM : Measurable (fun z : Y ↦ ∫⁻ p, W (z, p) ∂μ) := hW.lintegral_prod_right'
  rw [show (k.factorial : ℝ≥0∞)⁻¹ * (q ^ k * (n * z₀)) * (∫⁻ z, ∫⁻ p, W (z, p) ∂μ ∂ν) =
      ((k.factorial : ℝ≥0∞)⁻¹ * q ^ k) * ((n * z₀) * (∫⁻ z, ∫⁻ p, W (z, p) ∂μ ∂ν)) from by ac_rfl,
    ← lintegral_const_mul _ hIntM]
  exact mul_le_mul' le_rfl (lintegral_mono hSection)


set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The physical removed-arc term is bounded by an affine average of Gibbs
moments in their own sectors times the geometric partition factor. -/
theorem boundedColdRemovedArcSmearedProductIntegral_le_partition_interpolation (b : Box) (m k : ℕ)
    (v : BoundedRepulsion) (T : Temperature) {s : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹)
    (g : Fin k → Lp ℂ 2 (volume : Measure (Torus b.side))) (g₀ : Fin k → Torus b.side → ℂ)
    (hg : ∀ i, Measurable (g₀ i)) {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ i x, ‖g₀ i x‖ ≤ M) (hgEq : ∀ i, g i =ᵐ[volume] g₀ i)
    (hA : 0 < partitionFunction (boundedEigenenergy (b.withParticles m) v) T)
    (hB : 0 < partitionFunction (boundedEigenenergy (b.withParticles (m + k)) v) T) :
    let A := b.withParticles m
    let B := b.withParticles (m + k)
    let D : BosonicL2 B →L[ℂ] BosonicL2 A :=
      boundedColdSmearedAnnihilationProduct b m k g
    letI : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
    letI : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
    let D' := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := BosonicL2 B) (F := BosonicL2 A) D
    let r := s / T.val⁻¹
    let ZA := partitionFunction (boundedEigenenergy A v) T
    let ZB := partitionFunction (boundedEigenenergy B v) T
    ((m + k).descFactorial k : ℝ) * (boundedColdRemovedArcSmearedProductIntegral b m k v s (T.val⁻¹ - s) g₀).re / ZB ≤
      (ZA / ZB) ^ r * ((1 - r) * ((∑' j, boltzmannWeight (boundedEigenenergy B v) T j * ‖D (boundedEigenbasis B v j)‖ ^ 2) / ZB) +
      r * ((∑' i, boltzmannWeight (boundedEigenenergy A v) T i * ‖D' (boundedEigenbasis A v i)‖ ^ 2) / ZA)) := by
  intro A B D D' r ZA ZB
  let _ : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
  let _ : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
  let x := boltzmannWeight (boundedEigenenergy A v) T
  let y := boltzmannWeight (boundedEigenenergy B v) T
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hr : 0 ≤ r := div_nonneg hs.le hβ.le
  have hr' : r ≤ 1 := (div_le_one₀ hβ).mpr hShort.le
  have hEq := descFactorial_mul_integral_boundedColdArcSmearedProductTest_eq_trace b m k v T hs hShort g g₀ hg hM hgB hgEq hA hB
  dsimp only at hEq
  rw [← boundedColdRemovedArcSmearedProductIntegral_eq_endpointTest b m k v hs (sub_pos.mpr hShort) hg hM hgB] at hEq
  simp_rw [bufferedSpectralEntry_self_eq_ofReal] at hEq
  have hSum := tsum_coldDiagonalTraceTerm_le_partition_interpolation (boundedEigenbasis A v) (boundedEigenbasis B v)
    x y (fun i ↦ (boltzmannWeight_pos (boundedEigenenergy A v) T i).le)
    (fun j ↦ (boltzmannWeight_pos (boundedEigenenergy B v) T j).le)
    (boundedBoltzmannTrace A v T).1 (boundedBoltzmannTrace B v T).1 hA hB D hr hr'
  have hSumm := summable_coldDiagonalTraceTerm (boundedEigenbasis A v) (boundedEigenbasis B v) x y
    (fun i ↦ (boltzmannWeight_pos (boundedEigenenergy A v) T i).le)
    (fun j ↦ (boltzmannWeight_pos (boundedEigenenergy B v) T j).le)
    (boundedBoltzmannTrace A v T).1 (boundedBoltzmannTrace B v T).1 hA hB D hr hr'
  change ((m + k).descFactorial k : ℂ) * (boundedColdRemovedArcSmearedProductIntegral b m k v s (T.val⁻¹ - s) g₀) =
    ∑' p, ((coldDiagonalTraceTerm (boundedEigenbasis A v) (boundedEigenbasis B v) x y D r p : ℝ) : ℂ) at hEq
  have hCast := Complex.ofRealCLM.map_tsum hSumm
  change ((∑' p, coldDiagonalTraceTerm (boundedEigenbasis A v) (boundedEigenbasis B v) x y D r p : ℝ) : ℂ) =
    ∑' p, ((coldDiagonalTraceTerm (boundedEigenbasis A v) (boundedEigenbasis B v) x y D r p : ℝ) : ℂ) at hCast
  rw [← hCast] at hEq
  have hRe := congrArg Complex.re hEq
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.ofReal_re] at hRe
  rw [hRe]
  exact hSum


end
end BoseEinstein
