import BoseEinstein.CanonicalColdAdjointGramGraph
import BoseEinstein.CanonicalColdSingletonAntiHeat
import BoseEinstein.CanonicalColdGramBathMarginals
import BoseEinstein.CanonicalColdProductEmbeddingProjection
import BoseEinstein.ColdGraphBathDiagonal
import BoseEinstein.ColdGraphClosedRegion
import BoseEinstein.ColdGraphEncodedCoefficient
import BoseEinstein.ColdGraphEndpointSum
import BoseEinstein.ColdGraphStringWitness
import BoseEinstein.ColdGraphUnrootedRing
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! # Assembling the physical anti-normal graph coefficients -/

namespace BoseEinstein

open MeasureTheory Filter OAI.HardSphere
open scoped ENNReal ComplexConjugate
open MarkedSegment

open private measurable_coldHeatFeature from BoseEinstein.CanonicalMarkedColdHeatTraceClass
open private lintegral_configuration_prod from BoseEinstein.CanonicalMarkedColdHeatProduct
open private exists_freeTorusHeatKernel_fixedSide_bound from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss
open private ofReal_tsum_div_le from BoseEinstein.CanonicalColdSingletonAntiHeat
open private PartialMatching.finite_componentGramLaw from BoseEinstein.CanonicalColdGramObservationLaw

noncomputable section

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Integrated against the physical heat columns, the embedding sum
has one localized Gram edge from each added label to its image. A
pointwise measurable majorant also permits summation over Gibbs states. -/
private theorem exists_coldAdjointGramEmbedding_measurable_bound
    (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a})
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ))
    (v : HardSphereL2 (b.withParticles m) a.val)
    (F : Configuration (b.withParticles m) → ℂ) (hF : Measurable F) {N : ℝ}
    (hFB : ∀ X, ‖F X‖ ≤ N) (hFEq : v.val.val =ᵐ[volume] F)
    (hSym : ∀ τ Y, F (relabelConfiguration (b.withParticles m) τ Y) = F Y) :
    let A := b.withParticles m
    let B := b.withParticles (m + k)
    letI := completeSpace_hardSphereSector A a.val
    letI := completeSpace_hardSphereSector B a.val
    let D (z : Configuration (b.withParticles k)) : HardSphereL2 B a.val →L[ℂ] HardSphereL2 A a.val :=
      hardSphereSmearedAnnihilationProduct b a.val m k (fun i ↦ g (z i))
    let split := splitConfiguration m k b.side
    ∃ H : Configuration (b.withParticles k) → ℝ≥0∞, Measurable H ∧
      (∀ z, ENNReal.ofReal (‖(ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardSphereL2 B a.val)
        (F := HardSphereL2 A a.val) (D z)) v‖ ^ 2) ≤ H z) ∧
      (∫⁻ z, H z) =
      ∑ e : Fin k ↪ Fin B.particles, ∫⁻ X : Configuration B,
        (∏ i : Fin k, ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ (X (Fin.natAdd m i)) (X (e i)))) *
          ENNReal.ofReal (‖F (split X).1‖ *
            ‖F (split (relabelConfiguration B (coldMarkedEmbeddingCompletion m k e) X)).1‖) := by
  intro A B D split
  have : CompleteSpace (HardSphereL2 A a.val) := completeSpace_hardSphereSector A a.val
  have : CompleteSpace (HardSphereL2 B a.val) := completeSpace_hardSphereSector B a.val
  let X := Configuration B
  let P := Configuration (b.withParticles k)
  let E := Fin k ↪ Fin B.particles
  let T := Torus b.side
  let μ := (volume : Measure X)
  let ν := (volume : Measure P)
  let G (x z : T) := coldLocalizedHeatFeature b.side h ψ x z
  let V (z : P) := coldUnprojectedCreationWave b m k (fun i x ↦ (G x (z i) : ℂ)) F
  let σ (e : E) := coldMarkedEmbeddingCompletion m k e
  let R (e : E) := relabelConfiguration B (σ e)
  let I (i : Fin k) := Fin.natAdd m i
  let w (e : E) (x : X) := ‖F (split x).1‖ * ‖F (split (R e x)).1‖
  let Q (e : E) (p : P × X) :=
    (∏ i, ENNReal.ofReal (G (p.2 (I i)) (p.1 i) * G (p.2 (e i)) (p.1 i))) * ENNReal.ofReal (w e p.2)
  have hG : Measurable (Function.uncurry G) := measurable_coldHeatFeature b.side h hψ
  have hGx (x : T) : Measurable (G x) := hG.comp (measurable_const.prodMk measurable_id)
  have hGz (z : T) : Measurable (fun x : T ↦ G x z) := hG.comp (measurable_id.prodMk measurable_const)
  have hG₀ (x z : T) : 0 ≤ G x z := mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  obtain ⟨C, hC, hHeat⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side hh
  have hGB (x z : T) : ‖(G x z : ℂ)‖ ≤ C.toReal := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hG₀ x z)]
    have hθ : Real.sqrt (ψ x) ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hψB x)
    exact (mul_le_of_le_one_left ENNReal.toReal_nonneg hθ).trans (ENNReal.toReal_mono hC (hHeat x z))
  have hw (e : E) : Measurable (w e) := by
    have hSplit := (splitConfiguration_preserving m k b.side).measurable.fst
    exact ((hF.comp hSplit).norm).mul ((hF.comp (hSplit.comp (R e).measurable)).norm)
  have hQ (e : E) : Measurable (Q e) := by
    have hCoords (i : Fin k) (j : Fin B.particles) : Measurable (fun p : P × X ↦ (p.2 j, p.1 i)) :=
      ((measurable_pi_apply j).comp measurable_snd).prodMk ((measurable_pi_apply i).comp measurable_fst)
    have hP : Measurable (fun p : P × X ↦ ∏ i,
        ENNReal.ofReal (G (p.2 (I i)) (p.1 i) * G (p.2 (e i)) (p.1 i))) :=
      Finset.measurable_fun_prod _ fun i _ ↦ ((hG.comp (hCoords i (I i))).mul
        (hG.comp (hCoords i (e i)))).ennreal_ofReal
    exact hP.mul ((hw e).ennreal_ofReal.comp measurable_snd)
  have hMag (e : E) (z : P) (x : X) :
      ENNReal.ofReal (‖conj (V z x) * V z (R e x)‖) = Q e (z, x) := by
    have hVNorm (p : X) : ‖V z p‖ = ‖F (split p).1‖ * ∏ i, G (p (I i)) (z i) := by
      rw [show V z p = F (split p).1 * ∏ i, (G (p (I i)) (z i) : ℂ) from rfl, norm_mul, norm_prod]
      simp_rw [Complex.norm_real, Real.norm_of_nonneg (hG₀ _ _)]
    have hR (i : Fin k) : R e x (I i) = x (e i) := by
      change relabelConfiguration B (σ e) x (Fin.natAdd m i) = _
      rw [relabelConfiguration_apply, coldMarkedEmbeddingCompletion_apply]
    rw [norm_mul, Complex.norm_conj, hVNorm, hVNorm]
    simp only [hR, Q, w]
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ mul_nonneg (hG₀ _ _) (hG₀ _ _)), mul_comm]
  have hPt (z : P) : ENNReal.ofReal (‖(ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardSphereL2 B a.val)
      (F := HardSphereL2 A a.val) (D z)) v‖ ^ 2) ≤ ∑ e : E, ∫⁻ x : X, Q e (z, x) ∂μ := by
    let W (e : E) (x : X) := conj (V z x) * V z (R e x)
    have hUpper := hardSphereSmearedAnnihilationProduct_adjoint_norm_sq_le_embedding_integral b m k a
      (fun i ↦ g (z i)) (fun i x ↦ (G x (z i) : ℂ)) ENNReal.toReal_nonneg
      (fun i ↦ Complex.continuous_ofReal.measurable.comp (hGz (z i))) (fun i x ↦ hGB x (z i))
      (fun i ↦ hg (z i)) v F hF hFB hFEq hSym
    refine (ENNReal.ofReal_le_ofReal hUpper).trans ?_
    change ENNReal.ofReal (∑ e : E, ∫ x : X, W e x ∂μ).re ≤ _
    refine (ENNReal.ofReal_le_ofReal ((Complex.re_le_norm _).trans (norm_sum_le _ _))).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
    apply Finset.sum_le_sum
    intro e _
    rw [ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
    exact lintegral_congr fun x ↦ (ofReal_norm _).symm.trans (hMag e z x)
  have hQrow (e : E) : Measurable (fun z : P ↦ ∫⁻ x : X, Q e (z, x) ∂μ) := (hQ e).lintegral_prod_right'
  refine ⟨fun z : P ↦ ∑ e : E, ∫⁻ x : X, Q e (z, x) ∂μ,
    Finset.measurable_fun_sum _ fun e _ ↦ hQrow e, hPt, ?_⟩
  rw [lintegral_finsetSum _ (fun e _ ↦ hQrow e)]
  apply Finset.sum_congr rfl
  intro e _
  rw [lintegral_lintegral_swap (hQ e).aemeasurable]
  apply lintegral_congr
  intro x
  let H (i : Fin k) (z : T) := ENNReal.ofReal (G (x (I i)) z * G (x (e i)) z)
  have hH (i : Fin k) : Measurable (H i) := ((hGx (x (I i))).mul (hGx (x (e i)))).ennreal_ofReal
  have hPi : Measurable (fun z : P ↦ ∏ i, H i (z i)) :=
    Finset.measurable_fun_prod _ fun i _ ↦ (hH i).comp (measurable_pi_apply i)
  change (∫⁻ z : P, (∏ i, H i (z i)) * ENNReal.ofReal (w e x) ∂ν) = _
  rw [lintegral_mul_const _ hPi, lintegral_configuration_prod b k H hH]
  apply congrArg (· * ENNReal.ofReal (w e x))
  apply Finset.prod_congr rfl
  intro i _
  change (∫⁻ z, ENNReal.ofReal (G (x (I i)) z * G (x (e i)) z)) =
    ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ (x (I i)) (x (e i)))
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_coldLocalizedHeatFeature_mul b.side hh ψ _ _)
    (Eventually.of_forall fun z ↦ mul_nonneg (hG₀ _ z) (hG₀ _ z)),
    ← coldLocalizedHeatKernel_eq_integral_feature_mul b.side hh]

/-- The two complementary bath arrays in the embedding sum enter with
equal weight after the arithmetic–geometric mean inequality. -/
def coldGraphBathEndpointAverage (b : Box) (m k : ℕ) (e : Fin k ↪ Fin (m + k))
    (d : Configuration (b.withParticles m) → ℝ≥0∞)
    (X : Configuration (b.withParticles (m + k))) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * (d (splitConfiguration m k b.side X).1 +
    d (splitConfiguration m k b.side
      (relabelConfiguration (b.withParticles (m + k)) (coldMarkedEmbeddingCompletion m k e) X)).1)

/-- The labelled anti-normal coefficient, evaluated on a bath
diagonal. The ordering divisor is applied after summing the embeddings. -/
def coldGraphDiagonalCoefficient (b : Box) (m k : ℕ) (U : Torus b.side × Torus b.side → ℝ≥0∞)
    (d : Configuration (b.withParticles m) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ e : Fin k ↪ Fin (m + k), ∫⁻ X : Configuration (b.withParticles (m + k)),
    (∏ i : Fin k, U (X (Fin.natAdd m i), X (e i))) * coldGraphBathEndpointAverage b m k e d X

private theorem measurable_coldGraphBathEndpointAverage (b : Box) (m k : ℕ) (e : Fin k ↪ Fin (m + k))
    {d : Configuration (b.withParticles m) → ℝ≥0∞} (hd : Measurable d) :
    Measurable (coldGraphBathEndpointAverage b m k e d) := by
  let σ := relabelConfiguration (b.withParticles (m + k)) (coldMarkedEmbeddingCompletion m k e)
  have hSplit := (splitConfiguration_preserving m k b.side).measurable.fst
  exact ((hd.comp hSplit).add (hd.comp (hSplit.comp σ.measurable))).const_mul _

private theorem measurable_coldGraphKernelProduct (b : Box) (m k : ℕ) (e : Fin k ↪ Fin (m + k))
    {U : Torus b.side × Torus b.side → ℝ≥0∞} (hU : Measurable U) :
    Measurable (fun X : Configuration (b.withParticles (m + k)) ↦
      ∏ i : Fin k, U (X (Fin.natAdd m i), X (e i))) :=
  Finset.measurable_fun_prod _ fun i _ ↦
    hU.comp ((measurable_pi_apply (Fin.natAdd m i)).prodMk (measurable_pi_apply (e i)))

private theorem coldGraphDiagonalCoefficient_tsum (b : Box) (m k : ℕ)
    {U : Torus b.side × Torus b.side → ℝ≥0∞} (hU : Measurable U)
    {J : Type*} [Countable J] (w : J → ℝ≥0∞)
    (d : J → Configuration (b.withParticles m) → ℝ≥0∞) (hd : ∀ j, Measurable (d j)) :
    coldGraphDiagonalCoefficient b m k U (fun X ↦ ∑' j, w j * d j X) =
      ∑' j, w j * coldGraphDiagonalCoefficient b m k U (d j) := by
  classical
  have hAvg (e : Fin k ↪ Fin (m + k)) (X : Configuration (b.withParticles (m + k))) :
      coldGraphBathEndpointAverage b m k e (fun Y ↦ ∑' j, w j * d j Y) X =
        ∑' j, w j * coldGraphBathEndpointAverage b m k e (d j) X := by
    unfold coldGraphBathEndpointAverage
    simp_rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro j
    rw [← mul_add, mul_left_comm]
  unfold coldGraphDiagonalCoefficient
  simp_rw [Finset.mul_sum]
  have hComm (F : J → (Fin k ↪ Fin (m + k)) → ℝ≥0∞) :
      (∑' j, ∑ e, F j e) = ∑ e, ∑' j, F j e := by
    simpa only [tsum_fintype] using (ENNReal.tsum_comm (f := F))
  rw [hComm]
  apply Finset.sum_congr rfl
  intro e _
  simp_rw [hAvg, ← ENNReal.tsum_mul_left]
  have hm (j : J) : Measurable (fun X : Configuration (b.withParticles (m + k)) ↦
      (∏ i : Fin k, U (X (Fin.natAdd m i), X (e i))) * (w j * coldGraphBathEndpointAverage b m k e (d j) X)) :=
    (measurable_coldGraphKernelProduct b m k e hU).mul
      ((measurable_coldGraphBathEndpointAverage b m k e (hd j)).const_mul (w j))
  rw [lintegral_tsum (fun j ↦ (hm j).aemeasurable)]
  apply tsum_congr
  intro j
  have hInt : Measurable (fun X : Configuration (b.withParticles (m + k)) ↦
      (∏ i : Fin k, U (X (Fin.natAdd m i), X (e i))) * coldGraphBathEndpointAverage b m k e (d j) X) :=
    (measurable_coldGraphKernelProduct b m k e hU).mul
      (measurable_coldGraphBathEndpointAverage b m k e (hd j))
  rw [← lintegral_const_mul (w j) hInt]
  apply lintegral_congr
  intro X
  rw [mul_left_comm]

private theorem coldGraphDiagonalCoefficient_congr_ae (b : Box) (m k : ℕ)
    (U : Torus b.side × Torus b.side → ℝ≥0∞)
    {d d' : Configuration (b.withParticles m) → ℝ≥0∞} (h : d =ᵐ[volume] d') :
    coldGraphDiagonalCoefficient b m k U d = coldGraphDiagonalCoefficient b m k U d' := by
  unfold coldGraphDiagonalCoefficient
  apply Finset.sum_congr rfl
  intro e _
  apply lintegral_congr_ae
  have hProj := Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure (Configuration (b.withParticles m))))
    (ν := (volume : Measure (Configuration (b.withParticles k))))
  have hSplit := hProj.comp (splitConfiguration_preserving m k b.side).quasiMeasurePreserving
  have hRelabel := (measurePreserving_relabelConfiguration (b.withParticles (m + k))
    (coldMarkedEmbeddingCompletion m k e)).quasiMeasurePreserving
  filter_upwards [hSplit.ae h, (hSplit.comp hRelabel).ae h] with X hX hX'
  simp only [Function.comp_apply] at hX hX'
  simp only [coldGraphBathEndpointAverage, hX, hX']

private theorem coldGraphDiagonalCoefficient_const_mul (b : Box) (m k : ℕ)
    {U : Torus b.side × Torus b.side → ℝ≥0∞} (hU : Measurable U)
    {d : Configuration (b.withParticles m) → ℝ≥0∞} (hd : Measurable d) (q : ℝ≥0∞) :
    coldGraphDiagonalCoefficient b m k U (fun X ↦ q * d X) = q * coldGraphDiagonalCoefficient b m k U d := by
  unfold coldGraphDiagonalCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have hInt : Measurable (fun X : Configuration (b.withParticles (m + k)) ↦
      (∏ i : Fin k, U (X (Fin.natAdd m i), X (e i))) * coldGraphBathEndpointAverage b m k e d X) :=
    (measurable_coldGraphKernelProduct b m k e hU).mul
      (measurable_coldGraphBathEndpointAverage b m k e hd)
  rw [← lintegral_const_mul q hInt]
  apply lintegral_congr
  intro X
  simp only [coldGraphBathEndpointAverage, ← mul_add]
  ac_rfl

private theorem ofReal_mul_norm_le_endpointAverage (p q : ℂ) :
    ENNReal.ofReal (‖p‖ * ‖q‖) ≤
      (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (‖p‖ ^ 2) + ENNReal.ofReal (‖q‖ ^ 2)) := by
  have h : ‖p‖ * ‖q‖ ≤ (2 : ℝ)⁻¹ * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
    nlinarith [sq_nonneg (‖p‖ - ‖q‖)]
  apply (ENNReal.ofReal_le_ofReal h).trans_eq
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

/-- The unnormalized hard-sphere Gibbs position density of the bath. -/
def coldGraphBathSpectralDensity (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (X : Configuration b) : ℝ≥0∞ :=
  ∑' j : HardSphereEigenIndex b a, ENNReal.ofReal (boltzmannWeight (hardSphereEigenenergy b a) T j) *
    ENNReal.ofReal (‖(hardSphereEigenbasis b a j).val.val X‖ ^ 2)

theorem measurable_coldGraphBathSpectralDensity (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) :
    Measurable (coldGraphBathSpectralDensity b a T) := by
  let : Countable (HardSphereEigenIndex b a) := countable_hardSphereEigenIndex b a
  exact Measurable.tsum fun j ↦
    (((Lp.stronglyMeasurable (hardSphereEigenbasis b a j).val.val).measurable.norm.pow_const 2).ennreal_ofReal).const_mul _

theorem coldGraphBathSpectralDensity_ae_relabel (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (σ : Equiv.Perm (Fin b.particles)) :
    (coldGraphBathSpectralDensity b a T ∘ relabelConfiguration b σ) =ᵐ[volume]
      coldGraphBathSpectralDensity b a T := by
  let : Countable (HardSphereEigenIndex b a) := countable_hardSphereEigenIndex b a
  have h (j : HardSphereEigenIndex b a) :
      ((hardSphereEigenbasis b a j).val.val ∘ relabelConfiguration b σ) =ᵐ[volume]
        (hardSphereEigenbasis b a j).val.val := by
    have hBos := (mem_bosonicSubmodule b (hardSphereEigenbasis b a j).val.val).mp
      (hardSphereEigenbasis b a j).val.property
    filter_upwards [hBos σ] with X hX
    rw [Function.comp_apply, show relabelConfiguration b σ X = (fun i ↦ X (σ i)) from
      funext (relabelConfiguration_apply b σ X)]
    exact hX
  filter_upwards [ae_all_iff.mpr h] with X hX
  unfold Function.comp coldGraphBathSpectralDensity
  exact tsum_congr fun j ↦ congrArg (fun v : ℂ ↦
    ENNReal.ofReal (boltzmannWeight (hardSphereEigenenergy b a) T j) * ENNReal.ofReal (‖v‖ ^ 2)) (hX j)

/-- A bounded symmetric test of the physical Gibbs density reduces to
the exact normalized canonical cut expectation. -/
theorem lintegral_coldGraphBathSpectralDensity_test (b : Box)
    (a : {a : ℝ // 0 < a}) (T : Temperature) (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    {G : Configuration b → ℝ} (hG : Measurable G) (hG₀ : ∀ X, 0 ≤ G X) {C : ℝ} (hC : ∀ X, G X ≤ C)
    (hSym : ∀ (σ : Equiv.Perm (Fin b.particles)) X, G (relabelConfiguration b σ X) = G X) :
    (∫⁻ X, ENNReal.ofReal (G X) * coldGraphBathSpectralDensity b a T X) =
      ENNReal.ofReal (interactionPartitionFunction b (.hardSphere a) T) *
        (∫⁻ X, ENNReal.ofReal (G X) ∂canonicalCutLaw b (.hardSphere a) T) := by
  let : Countable (HardSphereEigenIndex b a) := countable_hardSphereEigenIndex b a
  let d (j : HardSphereEigenIndex b a) (X : Configuration b) := ENNReal.ofReal (‖(hardSphereEigenbasis b a j).val.val X‖ ^ 2)
  let w (j : HardSphereEigenIndex b a) := ENNReal.ofReal (boltzmannWeight (hardSphereEigenenergy b a) T j)
  have hd (j : HardSphereEigenIndex b a) : Measurable (d j) :=
    ((Lp.stronglyMeasurable (hardSphereEigenbasis b a j).val.val).measurable.norm.pow_const 2).ennreal_ofReal
  change (∫⁻ X, ENNReal.ofReal (G X) * ∑' j, w j * d j X) = _
  simp_rw [← ENNReal.tsum_mul_left, mul_left_comm (ENNReal.ofReal (G _))]
  have hProd (j : HardSphereEigenIndex b a) : Measurable (fun X ↦ ENNReal.ofReal (G X) * d j X) :=
    hG.ennreal_ofReal.mul (hd j)
  have hWeighted (j : HardSphereEigenIndex b a) :
      Measurable (fun X ↦ w j * (ENNReal.ofReal (G X) * d j X)) := (hProd j).const_mul (w j)
  rw [lintegral_tsum (fun j ↦ (hWeighted j).aemeasurable)]
  refine Eq.trans ?_ (canonicalCutLaw_lintegral_ofReal_eq_hardSphere_weightedPositionTrace b a T hZ hG hG₀ hC hSym).symm
  exact tsum_congr fun j ↦ lintegral_const_mul (w j) (hProd j)

/-- Symmetric tests determine a relabel-invariant position density.
Summing a set indicator over all relabellings makes the test symmetric
and multiplies each density's set integral by the same factorial. -/
private theorem coldGraphBathDensity_ae_eq_of_symmetric_tests (b : Box)
    {d d' : Configuration b → ℝ≥0∞} (hd : Measurable d) (hd' : Measurable d')
    (hInv : ∀ σ : Equiv.Perm (Fin b.particles), (d ∘ relabelConfiguration b σ) =ᵐ[volume] d)
    (hInv' : ∀ σ : Equiv.Perm (Fin b.particles), (d' ∘ relabelConfiguration b σ) =ᵐ[volume] d')
    (hTest : ∀ {G : Configuration b → ℝ}, Measurable G → (∀ X, 0 ≤ G X) → (∃ C, ∀ X, G X ≤ C) →
      (∀ (σ : Equiv.Perm (Fin b.particles)) X, G (relabelConfiguration b σ X) = G X) →
      (∫⁻ X, ENNReal.ofReal (G X) * d X) = ∫⁻ X, ENNReal.ofReal (G X) * d' X) : d =ᵐ[volume] d' := by
  classical
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hd hd'
  intro s hs _
  let I := s.indicator (fun _ : Configuration b ↦ (1 : ℝ))
  have hI : Measurable I := measurable_const.indicator hs
  have hI₀ (X : Configuration b) : 0 ≤ I X := by by_cases h : X ∈ s <;> simp [I, h]
  have hI₁ (X : Configuration b) : I X ≤ 1 := by by_cases h : X ∈ s <;> simp [I, h]
  let G (X : Configuration b) := ∑ σ : Equiv.Perm (Fin b.particles), I (relabelConfiguration b σ X)
  have hG : Measurable G := Finset.measurable_fun_sum _ fun σ _ ↦ hI.comp (relabelConfiguration b σ).measurable
  have hG₀ (X : Configuration b) : 0 ≤ G X := Finset.sum_nonneg fun _ _ ↦ hI₀ _
  have hGB (X : Configuration b) : G X ≤ ∑ _ : Equiv.Perm (Fin b.particles), (1 : ℝ) :=
    Finset.sum_le_sum fun _ _ ↦ hI₁ _
  have hGS (τ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
      G (relabelConfiguration b τ X) = G X := by
    have hR (σ : Equiv.Perm (Fin b.particles)) :
        relabelConfiguration b σ (relabelConfiguration b τ X) = relabelConfiguration b (τ * σ) X := by
      funext i
      simp only [relabelConfiguration_apply, Equiv.Perm.mul_apply]
    unfold G
    simp_rw [hR]
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ ↦ I (relabelConfiguration b σ X))
  have hFactor {f : Configuration b → ℝ≥0∞} (hf : Measurable f)
      (hF : ∀ σ : Equiv.Perm (Fin b.particles), (f ∘ relabelConfiguration b σ) =ᵐ[volume] f) :
      (∫⁻ X, ENNReal.ofReal (G X) * f X) = (b.particles.factorial : ℝ≥0∞) * ∫⁻ X in s, f X := by
    have hEach (σ : Equiv.Perm (Fin b.particles)) :
        (∫⁻ X, ENNReal.ofReal (I (relabelConfiguration b σ X)) * f X) = ∫⁻ X in s, f X := by
      have hChange := (measurePreserving_relabelConfiguration b σ).lintegral_comp (hI.ennreal_ofReal.mul hf)
      calc
        _ = ∫⁻ X, ENNReal.ofReal (I (relabelConfiguration b σ X)) * f (relabelConfiguration b σ X) := by
          apply lintegral_congr_ae
          filter_upwards [hF σ] with X hX
          exact congrArg (ENNReal.ofReal (I (relabelConfiguration b σ X)) * ·) hX.symm
        _ = ∫⁻ X, ENNReal.ofReal (I X) * f X := hChange
        _ = _ := by
          rw [← lintegral_indicator hs]
          apply lintegral_congr
          intro X
          by_cases h : X ∈ s <;> simp [I, h]
    unfold G
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ hI₀ (relabelConfiguration b σ _)), Finset.sum_mul]
    have hM (σ : Equiv.Perm (Fin b.particles)) :
        Measurable (fun X ↦ ENNReal.ofReal (I (relabelConfiguration b σ X)) * f X) :=
      (hI.ennreal_ofReal.comp (relabelConfiguration b σ).measurable).mul hf
    rw [lintegral_finsetSum _ (fun σ _ ↦ hM σ)]
    simp_rw [hEach]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h := hTest hG hG₀ ⟨_, hGB⟩ hGS
  rw [hFactor hd hInv, hFactor hd' hInv'] at h
  have hFac : (b.particles.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hTop : (b.particles.factorial : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  apply_fun ((b.particles.factorial : ℝ≥0∞)⁻¹ * ·) at h
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hFac hTop, one_mul] using h

theorem coldGraphBathSpectralDensity_ae_eq_cutDensity (b : Box)
    (a : {a : ℝ // 0 < a}) (T : Temperature) (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) :
    coldGraphBathSpectralDensity b a T =ᵐ[volume] fun X ↦
      ENNReal.ofReal (interactionPartitionFunction b (.hardSphere a) T) *
        MarkedSegment.coldGraphBathCutDensity b (.hardSphere a) T X := by
  let d := MarkedSegment.coldGraphBathCutDensity b (.hardSphere a) T
  let Z := ENNReal.ofReal (interactionPartitionFunction b (.hardSphere a) T)
  have hd : Measurable d := MarkedSegment.measurable_coldGraphBathCutDensity b (.hardSphere a) T
  refine coldGraphBathDensity_ae_eq_of_symmetric_tests b (measurable_coldGraphBathSpectralDensity b a T)
    (hd.const_mul Z) (coldGraphBathSpectralDensity_ae_relabel b a T) (fun σ ↦ ?_) ?_
  · exact Eventually.of_forall fun X ↦ congrArg (Z * ·)
      (MarkedSegment.coldGraphBathCutDensity_relabel b (.hardSphere a) T σ X)
  · intro G hG hG₀ hGB hSym
    obtain ⟨C, hC⟩ := hGB
    rw [lintegral_coldGraphBathSpectralDensity_test b a T hZ hG hG₀ hC hSym]
    change Z * (∫⁻ X, ENNReal.ofReal (G X) ∂canonicalCutLaw b (.hardSphere a) T) =
      ∫⁻ X, ENNReal.ofReal (G X) * (Z * d X)
    simp_rw [mul_left_comm (ENNReal.ofReal (G _)), mul_comm (ENNReal.ofReal (G _)) (d _)]
    have hM : Measurable (fun X ↦ d X * ENNReal.ofReal (G X)) := hd.mul hG.ennreal_ofReal
    rw [lintegral_const_mul Z hM,
      MarkedSegment.lintegral_coldGraphBathCutDensity_mul b (.hardSphere a) T hG.ennreal_ofReal]

set_option maxHeartbeats 3500000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The whole anti-normal Gibbs moment has a measurable majorant whose
integral is controlled by the concrete weighted embedding coefficient.
This passes from each projected creation wave to a single bath density. -/
theorem exists_coldSmearedProductAntiNormalMoment_measurable_bound_graph
    (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction (b.withParticles (m + k)) (.hardSphere a) T)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ)) :
    let U (p : Torus b.side × Torus b.side) := ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ p.1 p.2)
    let B := b.withParticles (m + k)
    ∃ H : Configuration (b.withParticles k) → ℝ≥0∞, Measurable H ∧
      (∀ z, ENNReal.ofReal (coldSmearedProductAntiNormalMoment b m k a T (fun i ↦ g (z i))) ≤ H z) ∧
      (∫⁻ z, H z) ≤ (ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T))⁻¹ *
        coldGraphDiagonalCoefficient b m k U (coldGraphBathSpectralDensity (b.withParticles m) a T) := by
  intro U B
  let A := b.withParticles m
  let P := Configuration (b.withParticles k)
  let E := HardSphereEigenIndex A a
  let : Countable E := countable_hardSphereEigenIndex A a
  let : CompleteSpace (HardSphereL2 A a.val) := completeSpace_hardSphereSector A a.val
  let : CompleteSpace (HardSphereL2 B a.val) := completeSpace_hardSphereSector B a.val
  let D (z : P) : HardSphereL2 B a.val →L[ℂ] HardSphereL2 A a.val :=
    hardSphereSmearedAnnihilationProduct b a.val m k (fun i ↦ g (z i))
  let N (z : P) (j : E) := ‖(ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardSphereL2 B a.val)
    (F := HardSphereL2 A a.val) (D z)) (hardSphereEigenbasis A a j)‖ ^ 2
  let W := boltzmannWeight (hardSphereEigenenergy A a) T
  let Z := ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T)
  let d (j : E) (X : Configuration A) := ENNReal.ofReal (‖(hardSphereEigenbasis A a j).val.val X‖ ^ 2)
  choose C F _ hF hFB hFEq hSym using fun j : E ↦
    exists_bounded_pointwiseSymmetric_hardSphereEigenbasis A a j
  choose H hHm hHb hHeq using fun j : E ↦ exists_coldAdjointGramEmbedding_measurable_bound b m k a
    hh hψ hψB g hg (hardSphereEigenbasis A a j) (F j) (hF j) (hFB j) (hFEq j) (hSym j)
  have hU : Measurable U := by
    have hS := (Real.continuous_sqrt.measurable.comp hψ).ennreal_ofReal
    have hP := ((hS.comp measurable_fst).mul (measurable_freeTorusHeatKernel b.side (h + h))).mul
      (hS.comp measurable_snd)
    convert hP using 1
    funext p
    exact ofReal_coldLocalizedHeatKernel b.side hh ψ p.1 p.2
  have hd (j : E) : Measurable (d j) :=
    ((Lp.stronglyMeasurable (hardSphereEigenbasis A a j).val.val).measurable.norm.pow_const 2).ennreal_ofReal
  have hHle (j : E) : (∫⁻ z, H j z) ≤ coldGraphDiagonalCoefficient b m k U (d j) := by
    have hDensity : d j =ᵐ[volume] fun X ↦ ENNReal.ofReal (‖F j X‖ ^ 2) :=
      (hFEq j).mono fun _ hX ↦ congrArg (fun v : ℂ ↦ ENNReal.ofReal (‖v‖ ^ 2)) hX
    rw [hHeq j, coldGraphDiagonalCoefficient_congr_ae b m k U hDensity]
    apply Finset.sum_le_sum
    intro e _
    apply lintegral_mono
    intro X
    exact mul_le_mul' le_rfl (ofReal_mul_norm_le_endpointAverage _ _)
  have hHmW (j : E) : Measurable (fun z : P ↦ ENNReal.ofReal (W j) * H j z) := (hHm j).const_mul _
  have hSum : Measurable (fun z : P ↦ ∑' j : E, ENNReal.ofReal (W j) * H j z) := Measurable.tsum hHmW
  refine ⟨fun z ↦ Z⁻¹ * (∑' j : E, ENNReal.ofReal (W j) * H j z), hSum.const_mul _, ?_, ?_⟩
  · intro z
    change ENNReal.ofReal ((∑' j : E, W j * N z j) / interactionPartitionFunction B (.hardSphere a) T) ≤ _
    refine (ofReal_tsum_div_le hZ (fun j ↦ (boltzmannWeight_pos (hardSphereEigenenergy A a) T j).le)
      (fun j ↦ sq_nonneg _)).trans ?_
    exact mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun j ↦ mul_le_mul' le_rfl (hHb j z))
  · rw [lintegral_const_mul _ hSum, lintegral_tsum (fun j ↦ (hHmW j).aemeasurable)]
    apply mul_le_mul' le_rfl
    change _ ≤ coldGraphDiagonalCoefficient b m k U (fun X ↦ ∑' j : E, ENNReal.ofReal (W j) * d j X)
    rw [coldGraphDiagonalCoefficient_tsum b m k hU _ _ hd]
    apply ENNReal.tsum_le_tsum
    intro j
    rw [lintegral_const_mul _ (hHm j)]
    exact mul_le_mul' le_rfl (hHle j)

/-- The measurable physical coefficient is bounded by the same concrete
embedding term evaluated against the normalized canonical bath density.
The two sectors retain their exact partition-function ratio. -/
theorem exists_coldSmearedProductAntiNormalMoment_measurable_bound_cutGraph
    (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (hZA : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hZB : 0 < interactionPartitionFunction (b.withParticles (m + k)) (.hardSphere a) T)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ)) :
    let U (p : Torus b.side × Torus b.side) := ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ p.1 p.2)
    let Z_A := ENNReal.ofReal (interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    let Z_B := ENNReal.ofReal (interactionPartitionFunction (b.withParticles (m + k)) (.hardSphere a) T)
    ∃ H : Configuration (b.withParticles k) → ℝ≥0∞, Measurable H ∧
      (∀ z, ENNReal.ofReal (coldSmearedProductAntiNormalMoment b m k a T (fun i ↦ g (z i))) ≤ H z) ∧
      (∫⁻ z, H z) ≤ (Z_B⁻¹ * Z_A) * coldGraphDiagonalCoefficient b m k U
        (MarkedSegment.coldGraphBathCutDensity (b.withParticles m) (.hardSphere a) T) := by
  intro U Z_A Z_B
  obtain ⟨H, hH, hPt, hMass⟩ := exists_coldSmearedProductAntiNormalMoment_measurable_bound_graph b m k a T hZB
    hh hψ hψB g hg
  have hU : Measurable U := by
    have hS := (Real.continuous_sqrt.measurable.comp hψ).ennreal_ofReal
    have hP := ((hS.comp measurable_fst).mul (measurable_freeTorusHeatKernel b.side (h + h))).mul
      (hS.comp measurable_snd)
    convert hP using 1
    funext p
    exact ofReal_coldLocalizedHeatKernel b.side hh ψ p.1 p.2
  refine ⟨H, hH, hPt, hMass.trans_eq ?_⟩
  change Z_B⁻¹ * coldGraphDiagonalCoefficient b m k U (coldGraphBathSpectralDensity (b.withParticles m) a T) = _
  rw [coldGraphDiagonalCoefficient_congr_ae b m k U
      (coldGraphBathSpectralDensity_ae_eq_cutDensity (b.withParticles m) a T hZA),
    coldGraphDiagonalCoefficient_const_mul b m k hU
      (MarkedSegment.measurable_coldGraphBathCutDensity (b.withParticles m) (.hardSphere a) T), mul_assoc]

private def coldGraphBathComponentEmbedding (m k : ℕ) (e : Fin k ↪ Fin (m + k)) :
    Fin m ↪ (coldAdjointEmbeddingMatching m k e).Components :=
  ⟨fun j ↦ (coldAdjointLeftBathComponents m k e j).val,
    fun _ _ h ↦ (coldAdjointLeftBathComponents m k e).injective (Subtype.ext h)⟩

private def coldGraphComponentLaw (b : Box) (m k : ℕ) (e : Fin k ↪ Fin (m + k))
    (U : Torus b.side × Torus b.side → ℝ≥0∞) (c : (coldAdjointEmbeddingMatching m k e).Components) :
    Measure (Torus b.side × Torus b.side) := by
  classical
  let M := coldAdjointEmbeddingMatching m k e
  exact ((Measure.pi fun _ : M.ComponentVertices c ↦ (volume : Measure (Torus b.side))).withDensity
    (M.componentGramWeight c U)).map (M.gramBathObserve (0, 0) c)

/-- The product of the closed components' masses. A closed component
contains none of the terminal bath labels. -/
def coldGraphClosedMass (b : Box) (m k : ℕ) (e : Fin k ↪ Fin (m + k))
    (U : Torus b.side × Torus b.side → ℝ≥0∞) : ℝ≥0∞ := by
  classical
  exact ∏ c : {c // c ∉ Set.range (coldGraphBathComponentEmbedding m k e)}, coldGraphComponentLaw b m k e U c.val Set.univ

private theorem map_coldGraphComponentLaw_bathSlot (b : Box) (m k : ℕ) (e : Fin k ↪ Fin (m + k))
    {U : Torus b.side × Torus b.side → ℝ≥0∞} (hU : Measurable U) (j : Fin m) (terminal : Bool) :
    (coldGraphComponentLaw b m k e U (coldGraphBathComponentEmbedding m k e j)).map
      (if terminal then Prod.snd else Prod.fst) =
    volume.withDensity (fun x ↦ (if terminal then coldStringCol else coldStringRow) volume U x (coldGraphStringLength e j)) := by
  classical
  let M := coldAdjointEmbeddingMatching m k e
  let c := coldAdjointLeftBathComponents m k e j
  let first := M.openComponentFirst c
  let last := M.openComponentLast c
  let n := coldGraphStringLength e j
  let ν := (volume : Measure (Torus b.side))
  have hfirst := M.openComponentFirst_initial c
  have hlast := M.openComponentLast_terminal c
  have hPath : M.orbit n first.val = some last.val := M.orbit_openComponent c
  have hc : M.componentOf first.val = (coldGraphBathComponentEmbedding m k e j) := first.property
  let f : Torus b.side × Torus b.side → Torus b.side := if terminal then Prod.snd else Prod.fst
  change (coldGraphComponentLaw b m k e U (coldGraphBathComponentEmbedding m k e j)).map f = _
  cases hN : n with
  | zero =>
    have he : first.val = last.val := Option.some.inj (by rwa [hN, M.orbit_zero] at hPath)
    have hObs := M.map_gramBathObserve_isolated ν U (0, 0) hfirst (he.symm ▸ hlast)
    have hLaw : coldGraphComponentLaw b m k e U (M.componentOf first.val) = _ := hObs
    have hf : Measurable f := by cases terminal <;> first | exact measurable_fst | exact measurable_snd
    have hDiag : Measurable (fun x : Torus b.side ↦ (x, x)) := measurable_id.prodMk measurable_id
    rw [← hc, hLaw, Measure.map_map hf hDiag]
    change ν.map (f ∘ fun x ↦ (x, x)) = ν.withDensity _
    have hI : (f ∘ fun x : Torus b.side ↦ (x, x)) = id := by cases terminal <;> rfl
    rw [hI, Measure.map_id]
    have hD : (fun x : Torus b.side ↦
        (if terminal then coldStringCol else coldStringRow) ν U x (coldGraphStringLength e j)) = fun _ ↦ 1 := by
      have hn : coldGraphStringLength e j = 0 := hN
      cases terminal <;> simp [hn, coldStringCol, coldStringRow]
    rw [hD]
    change ν = ν.withDensity (1 : Torus b.side → ℝ≥0∞)
    rw [withDensity_one]
  | succ l =>
    have hP : M.orbit (l + 1) first.val = some last.val := hN ▸ hPath
    have hObs := M.map_gramBathObserve_string ν hU (0, 0) hfirst hlast hP
    have hLaw : coldGraphComponentLaw b m k e U (M.componentOf first.val) = _ := hObs
    rw [← hc, hLaw]
    have hn : coldGraphStringLength e j = l + 1 := hN
    rw [hn]
    have hK := measurable_kernelPower ν hU l
    cases terminal
    · ext S hS
      change (((ν.prod ν).withDensity (kernelPower ν U l)).map Prod.fst) S = _
      rw [Measure.map_apply measurable_fst hS, withDensity_apply _ (measurable_fst hS), withDensity_apply _ hS]
      rw [← lintegral_indicator (measurable_fst hS), lintegral_prod _ (hK.indicator (measurable_fst hS)).aemeasurable,
        ← lintegral_indicator hS]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ S <;> simp [hx, coldStringRow, ν]
    · ext S hS
      change (((ν.prod ν).withDensity (kernelPower ν U l)).map Prod.snd) S = _
      rw [Measure.map_apply measurable_snd hS, withDensity_apply _ (measurable_snd hS), withDensity_apply _ hS]
      rw [← lintegral_indicator (measurable_snd hS), lintegral_prod_symm' _ (hK.indicator (measurable_snd hS)),
        ← lintegral_indicator hS]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ S <;> simp [hx, coldStringCol, ν]

set_option maxHeartbeats 2500000 in
private theorem lintegral_coldGraphEndpoint_eq_closedMass_mul (b : Box) (m k : ℕ)
    (e : Fin k ↪ Fin (m + k)) {U : Torus b.side × Torus b.side → ℝ≥0∞} (hU : Measurable U)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hMax : ∀ x, U x ≤ C)
    {d : Configuration (b.withParticles m) → ℝ≥0∞} (hd : Measurable d)
    (hSym : ∀ (τ : Equiv.Perm (Fin m)) X, d (relabelConfiguration (b.withParticles m) τ X) = d X)
    (terminal : Bool) :
    (∫⁻ X : Configuration (b.withParticles (m + k)),
      (∏ i : Fin k, U (X (Fin.natAdd m i), X (e i))) *
      d (splitConfiguration m k b.side (if terminal then X else
        relabelConfiguration (b.withParticles (m + k)) (coldMarkedEmbeddingCompletion m k e) X)).1) =
    coldGraphClosedMass b m k e U * (∫⁻ X : Configuration (b.withParticles m),
      (∏ j : Fin m, (if terminal then coldStringCol else coldStringRow) volume U (X j) (coldGraphStringLength e j)) * d X) := by
  classical
  let M := coldAdjointEmbeddingMatching m k e
  let := Fintype.ofFinite M.Components
  let A := b.withParticles m
  let B := b.withParticles (m + k)
  let μ := (volume : Measure (Torus b.side))
  let W (x : Configuration B) := ∏ i, M.gramEdge U x i
  let ν := (volume : Measure (Configuration B)).withDensity W
  let G := M.componentAssemble (X := Torus b.side)
  let L := coldAdjointLeftBathComponents m k e
  let r := coldGraphBathComponentEmbedding m k e
  let q : Torus b.side × Torus b.side → Torus b.side := if terminal then Prod.snd else Prod.fst
  let O (x : Configuration B) (c : M.Components) := M.gramBathObserve (0, 0) c (G.symm x c)
  let P (p : M.Components → Torus b.side × Torus b.side) : Configuration A := fun j ↦ q (p (r j))
  let S (j : Fin m) (x : Torus b.side) :=
    (if terminal then coldStringCol else coldStringRow) μ U x (coldGraphStringLength e j)
  have hq : Measurable q := by cases terminal <;> first | exact measurable_fst | exact measurable_snd
  have hO : Measurable O := Measurable.of_eval fun c ↦ (M.measurable_gramBathObserve (0, 0) c).comp
    ((measurable_pi_apply c).comp G.symm.measurable)
  have hP : Measurable P := Measurable.of_eval fun j ↦ hq.comp (measurable_pi_apply (r j))
  have hS (j : Fin m) : Measurable (S j) := by
    cases terminal
    · exact measurable_coldStringRow μ hU (coldGraphStringLength e j)
    · exact measurable_coldStringCol μ hU (coldGraphStringLength e j)
  have hW : Measurable W := by
    have hGram := coldAdjointEmbedding_prod_gramEdge m k e U
    rw [show W = _ from funext hGram]
    exact measurable_coldGraphKernelProduct b m k e hU
  have hL (x : Configuration B) (j : Fin m) :
      O x (r j) = (x (M.openComponentFirst (L j)).val, x (M.openComponentLast (L j)).val) := by
    change M.gramBathObserve (0, 0) (L j).val (G.symm x (L j).val) = _
    rw [M.gramBathObserve_open]
    have hEval (i : M.ComponentVertices (L j).val) : G.symm x (L j).val i = x i.val := by
      rw [← M.componentAssemble_apply (G.symm x) (L j).val i]
      exact congrArg (fun y : Configuration B ↦ y i.val) (G.apply_symm_apply x)
    rw [hEval, hEval]
  have hD (x : Configuration B) : d (P (O x)) =
      d (splitConfiguration m k b.side (if terminal then x else
        relabelConfiguration B (coldMarkedEmbeddingCompletion m k e) x)).1 := by
    cases terminal
    · let R := coldAdjointRightBathComponents m k e
      let τ := R.trans L.symm
      have heq : (splitConfiguration m k b.side
          (relabelConfiguration B (coldMarkedEmbeddingCompletion m k e) x)).1 =
          relabelConfiguration A τ (P (O x)) := by
        funext j
        simp only [P, q, Bool.false_eq_true, ↓reduceIte, relabelConfiguration_apply, hL, splitConfiguration,
          τ, Equiv.trans_apply]
        rw [L.apply_symm_apply]
        exact congrArg x (coldAdjointRightBathComponents_endpoint m k e j).symm
      change d (P (O x)) = d (splitConfiguration m k b.side (relabelConfiguration B
        (coldMarkedEmbeddingCompletion m k e) x)).1
      rw [heq, hSym]
    · congr 1
      funext j
      change (O x (r j)).2 = x (Fin.castAdd k j)
      rw [hL, coldAdjointLeftBathComponents_endpoint]
  let ξ := coldGraphComponentLaw b m k e U
  have (c : M.Components) : IsFiniteMeasure (ξ c) := by
    unfold ξ coldGraphComponentLaw
    have := PartialMatching.finite_componentGramLaw M μ c hC hMax
    infer_instance
  have (j : Fin m) : IsFiniteMeasure ((μ.withDensity (S j))) := by
    rw [← map_coldGraphComponentLaw_bathSlot b m k e hU j terminal]
    change IsFiniteMeasure ((ξ (r j)).map q)
    infer_instance
  have hObs : ν.map O = Measure.pi ξ := M.map_gramLaw_componentObservations μ hU hC hMax
    (fun c ↦ M.gramBathObserve (0, 0) c) (fun c ↦ M.measurable_gramBathObserve (0, 0) c)
  let Q (p : Fin m → Torus b.side × Torus b.side) (j : Fin m) := q (p j)
  let V (p : M.Components → Torus b.side × Torus b.side) (j : Fin m) := p (r j)
  have hQ : Measurable Q := Measurable.of_eval fun j ↦ hq.comp (measurable_pi_apply j)
  have hV : Measurable V := Measurable.of_eval fun j ↦ measurable_pi_apply (r j)
  have hProj : (Measure.pi ξ).map P = coldGraphClosedMass b m k e U • (volume : Measure (Configuration A)).withDensity
      (fun x ↦ ∏ j : Fin m, S j (x j)) := by
    change (Measure.pi ξ).map (Q ∘ V) = _
    rw [← Measure.map_map hQ hV, map_pi_along_embedding r ξ, Measure.map_smul _ hQ.aemeasurable,
      Measure.pi_map_pi (f := fun _ : Fin m ↦ q) (fun _ ↦ hq.aemeasurable)]
    have hPi : (volume : Measure (Configuration A)).withDensity (fun x ↦ ∏ j : Fin m, S j (x j)) =
        Measure.pi (fun j : Fin m ↦ μ.withDensity (S j)) := withDensity_depPi_prod (fun _ ↦ μ) S hS
    rw [hPi]
    have hSlot (j : Fin m) : (ξ (r j)).map q = μ.withDensity (S j) :=
      map_coldGraphComponentLaw_bathSlot b m k e hU j terminal
    simp_rw [hSlot]
    congr 1
    unfold coldGraphClosedMass
    apply Finset.prod_congr _ (fun _ _ ↦ rfl)
    ext i
    simp only [Finset.mem_univ]
  have hDP : Measurable (fun p ↦ d (P p)) := hd.comp hP
  have hDPO : Measurable (fun x ↦ d (P (O x))) := hDP.comp hO
  have hSProd : Measurable (fun x : Configuration A ↦ ∏ j : Fin m, S j (x j)) :=
    Finset.measurable_fun_prod _ fun j _ ↦ (hS j).comp (measurable_pi_apply j)
  calc
    _ = ∫⁻ x : Configuration B, W x * d (P (O x)) := by
      apply lintegral_congr
      intro x
      rw [hD x, show W x = _ from coldAdjointEmbedding_prod_gramEdge m k e U x]
    _ = ∫⁻ p, d (P p) ∂ν.map O := by
      rw [lintegral_map hDP hO]
      exact (lintegral_withDensity_eq_lintegral_mul _ hW hDPO).symm
    _ = ∫⁻ x, d x ∂(Measure.pi ξ).map P := by rw [hObs, lintegral_map hd hP]
    _ = _ := by
      rw [hProj, lintegral_smul_measure, smul_eq_mul, lintegral_withDensity_eq_lintegral_mul _ hSProd hd]
      rfl

/-- The raw embedding coefficient separates into a closed ring mass
and canonical expectations over the two ordered string endpoint arrays. -/
theorem coldGraphDiagonalCoefficient_eq_endpointIntegrals (b : Box) (m k : ℕ)
    {U : Torus b.side × Torus b.side → ℝ≥0∞} (hU : Measurable U)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hMax : ∀ x, U x ≤ C)
    {d : Configuration (b.withParticles m) → ℝ≥0∞} (hd : Measurable d)
    (hSym : ∀ (τ : Equiv.Perm (Fin m)) X, d (relabelConfiguration (b.withParticles m) τ X) = d X) :
    coldGraphDiagonalCoefficient b m k U d = ∑ e : Fin k ↪ Fin (m + k),
      coldGraphClosedMass b m k e U * ((2 : ℝ≥0∞)⁻¹ *
        ((∫⁻ X : Configuration (b.withParticles m),
          (∏ j : Fin m, coldStringCol volume U (X j) (coldGraphStringLength e j)) * d X) +
        (∫⁻ X : Configuration (b.withParticles m),
          (∏ j : Fin m, coldStringRow volume U (X j) (coldGraphStringLength e j)) * d X))) := by
  unfold coldGraphDiagonalCoefficient
  apply Finset.sum_congr rfl
  intro e _
  let I (terminal : Bool) (X : Configuration (b.withParticles (m + k))) :=
    (∏ i : Fin k, U (X (Fin.natAdd m i), X (e i))) *
      d (splitConfiguration m k b.side (if terminal then X else
        relabelConfiguration (b.withParticles (m + k)) (coldMarkedEmbeddingCompletion m k e) X)).1
  have hLeft : Measurable (I true) :=
    (measurable_coldGraphKernelProduct b m k e hU).mul
      (hd.comp (splitConfiguration_preserving m k b.side).measurable.fst)
  have hRight : Measurable (I false) :=
    (measurable_coldGraphKernelProduct b m k e hU).mul
      (hd.comp ((splitConfiguration_preserving m k b.side).measurable.fst.comp
        (relabelConfiguration (b.withParticles (m + k)) (coldMarkedEmbeddingCompletion m k e)).measurable))
  calc
    _ = ∫⁻ X, (2 : ℝ≥0∞)⁻¹ * (I true X + I false X) := by
      apply lintegral_congr
      intro X
      unfold coldGraphBathEndpointAverage
      rw [mul_left_comm, mul_add]
      rfl
    _ = (2 : ℝ≥0∞)⁻¹ * ((∫⁻ X, I true X) + (∫⁻ X, I false X)) := by
      have hSum : Measurable (fun X ↦ I true X + I false X) := hLeft.add hRight
      rw [lintegral_const_mul _ hSum, lintegral_add_left hLeft]
    _ = _ := by
      rw [lintegral_coldGraphEndpoint_eq_closedMass_mul b m k e hU hC hMax hd hSym true,
        lintegral_coldGraphEndpoint_eq_closedMass_mul b m k e hU hC hMax hd hSym false,
        ← mul_add, mul_left_comm]
      rfl

/-- The exact endpoint expression with respect to the physical cut law. -/
theorem coldGraphDiagonalCoefficient_cutDensity_eq_canonicalCut (b : Box) (m k : ℕ)
    (v : Interaction) (T : Temperature) {U : Torus b.side × Torus b.side → ℝ≥0∞} (hU : Measurable U)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hMax : ∀ x, U x ≤ C) :
    let A := b.withParticles m
    coldGraphDiagonalCoefficient b m k U (coldGraphBathCutDensity A v T) = ∑ e : Fin k ↪ Fin (m + k),
      coldGraphClosedMass b m k e U * ((2 : ℝ≥0∞)⁻¹ *
        ((∫⁻ X, ∏ j : Fin m, coldStringCol volume U (X j) (coldGraphStringLength e j) ∂canonicalCutLaw A v T) +
        (∫⁻ X, ∏ j : Fin m, coldStringRow volume U (X j) (coldGraphStringLength e j) ∂canonicalCutLaw A v T))) := by
  intro A
  rw [coldGraphDiagonalCoefficient_eq_endpointIntegrals b m k hU hC hMax
    (measurable_coldGraphBathCutDensity A v T) (coldGraphBathCutDensity_relabel A v T)]
  apply Finset.sum_congr rfl
  intro e _
  have hCol : Measurable (fun X : Configuration A ↦ ∏ j : Fin m,
      coldStringCol volume U (X j) (coldGraphStringLength e j)) :=
    Finset.measurable_fun_prod _ fun j _ ↦ (measurable_coldStringCol volume hU _).comp (measurable_pi_apply j)
  have hRow : Measurable (fun X : Configuration A ↦ ∏ j : Fin m,
      coldStringRow volume U (X j) (coldGraphStringLength e j)) :=
    Finset.measurable_fun_prod _ fun j _ ↦ (measurable_coldStringRow volume hU _).comp (measurable_pi_apply j)
  have hEq {F : Configuration A → ℝ≥0∞} (hF : Measurable F) :
      (∫⁻ X, F X * coldGraphBathCutDensity A v T X) = ∫⁻ X, F X ∂canonicalCutLaw A v T := by
    simp_rw [mul_comm (F _)]
    exact lintegral_coldGraphBathCutDensity_mul A v T hF
  rw [hEq hCol, hEq hRow]

/-- Charging each marked Gram edge contributes one power of the charge. -/
theorem coldGraphDiagonalCoefficient_scale (b : Box) (m k : ℕ)
    {U : Torus b.side × Torus b.side → ℝ≥0∞} (hU : Measurable U)
    {d : Configuration (b.withParticles m) → ℝ≥0∞} (hd : Measurable d) (q : ℝ≥0∞) :
    coldGraphDiagonalCoefficient b m k (fun p ↦ q * U p) d = q ^ k * coldGraphDiagonalCoefficient b m k U d := by
  unfold coldGraphDiagonalCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have hInt : Measurable (fun X : Configuration (b.withParticles (m + k)) ↦
      (∏ i : Fin k, U (X (Fin.natAdd m i), X (e i))) * coldGraphBathEndpointAverage b m k e d X) :=
    (measurable_coldGraphKernelProduct b m k e hU).mul (measurable_coldGraphBathEndpointAverage b m k e hd)
  rw [← lintegral_const_mul (q ^ k) hInt]
  apply lintegral_congr
  intro X
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]

private theorem coldGraph_endpointSums_le_cut (b : Box) (v : Interaction) (T : Temperature) (k : ℕ)
    (P : Finset (Fin b.particles → Fin (k + 1)))
    {U : Torus b.side × Torus b.side → ℝ≥0∞} (hU : Measurable U)
    {ψ : Torus b.side → ℝ} {t : ℝ} (hψ : ∀ z, 0 ≤ t * ψ z)
    (hrow : ∀ z, (∫⁻ y, stringKernel volume U (z, y)) ≤ ENNReal.ofReal (t * ψ z))
    (hcol : ∀ z, (∫⁻ y, stringKernel volume U (y, z)) ≤ ENNReal.ofReal (t * ψ z))
    {ρ E : ℝ≥0∞}
    (hCut : ρ * (∫⁻ X, ENNReal.ofReal (Real.exp (t * cutFieldSum b ψ X)) ∂canonicalCutLaw b v T) ≤ E) :
    ρ * (∑ l ∈ P, (2 : ℝ≥0∞)⁻¹ *
      ((∫⁻ X, ∏ j : Fin b.particles, coldStringCol volume U (X j) (l j).val ∂canonicalCutLaw b v T) +
      (∫⁻ X, ∏ j : Fin b.particles, coldStringRow volume U (X j) (l j).val ∂canonicalCutLaw b v T))) ≤ E := by
  let Row (l : Fin b.particles → Fin (k + 1)) (X : Configuration b) :=
    ∏ j : Fin b.particles, coldStringRow volume U (X j) (l j).val
  let Col (l : Fin b.particles → Fin (k + 1)) (X : Configuration b) :=
    ∏ j : Fin b.particles, coldStringCol volume U (X j) (l j).val
  let ν := canonicalCutLaw b v T
  have hRow (l : Fin b.particles → Fin (k + 1)) : Measurable (Row l) :=
    Finset.measurable_fun_prod _ fun j _ ↦ (measurable_coldStringRow volume hU _).comp (measurable_pi_apply j)
  have hCol (l : Fin b.particles → Fin (k + 1)) : Measurable (Col l) :=
    Finset.measurable_fun_prod _ fun j _ ↦ (measurable_coldStringCol volume hU _).comp (measurable_pi_apply j)
  obtain ⟨hR, hC⟩ := canonicalCut_coldStringAllocations_le_shifted b v T k P hU hψ hrow hcol hCut
  change ρ * (∑ l ∈ P, (2 : ℝ≥0∞)⁻¹ * ((∫⁻ X, Col l X ∂ν) + (∫⁻ X, Row l X ∂ν))) ≤ E
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← lintegral_finsetSum P (fun l _ ↦ hCol l),
    ← lintegral_finsetSum P (fun l _ ↦ hRow l), mul_left_comm ρ, mul_add ρ]
  refine mul_le_mul' le_rfl (add_le_add hC hR) |>.trans_eq ?_
  rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num), one_mul]

theorem coldGraphClosedMass_eq_permutation (b : Box) (m k : ℕ) (e : Fin k ↪ Fin (m + k))
    {U : Torus b.side × Torus b.side → ℝ≥0∞} (hU : Measurable U) :
    coldGraphClosedMass b m k e U = (by
      classical
      exact ∫⁻ z : ColdGraphClosedLabels e → Torus b.side, ∏ i, U (z i, z (coldGraphClosedPermutation e i))
        ∂Measure.pi (fun _ : ColdGraphClosedLabels e ↦ volume)) := by
  classical
  rw [lintegral_coldGraphClosedPermutation_eq_observedMass e volume hU (0, 0)]
  unfold coldGraphClosedMass
  refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
  apply Finset.ext
  intro c
  constructor
  · intro _
    exact @Finset.mem_univ (ColdGraphClosedComponents e) (Fintype.ofFinite _) c
  · intro _
    exact Finset.mem_univ c

/-- Forgetting the ordering of the marked labels gives exactly the
feasible ordered bath-length profiles and the unrooted closed coefficient. -/
theorem coldGraphDiagonalCoefficient_cutDensity_div_factorial_eq_profiles (b : Box) (m k : ℕ)
    (v : Interaction) (T : Temperature) {U : Torus b.side × Torus b.side → ℝ≥0∞} (hU : Measurable U)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hMax : ∀ x, U x ≤ C) :
    let A := b.withParticles m
    let P := Finset.univ.filter (fun l : Fin m → Fin (k + 1) ↦ (∑ j, (l j).val) ≤ k)
    let ν := canonicalCutLaw A v T
    let W (l : Fin m → ℕ) := (2 : ℝ≥0∞)⁻¹ *
      ((∫⁻ X, ∏ j : Fin m, coldStringCol volume U (X j) (l j) ∂ν) +
        (∫⁻ X, ∏ j : Fin m, coldStringRow volume U (X j) (l j) ∂ν))
    coldGraphDiagonalCoefficient b m k U (coldGraphBathCutDensity A v T) / (k.factorial : ℝ≥0∞) =
      ∑ l ∈ P, W (fun j ↦ (l j).val) * coldGraphClosedRingCoefficient volume U (k - ∑ j, (l j).val) := by
  classical
  intro A P ν W
  rw [coldGraphDiagonalCoefficient_cutDensity_eq_canonicalCut b m k v T hU hC hMax]
  change ((∑ e : Fin k ↪ Fin (m + k), coldGraphClosedMass b m k e U * W (coldGraphStringLength e)) /
    (k.factorial : ℝ≥0∞)) = _
  simp_rw [mul_comm (coldGraphClosedMass b m k _ U), coldGraphClosedMass_eq_permutation b m k _ hU]
  exact coldGraph_sum_closedPermutation_profiles_eq volume U m k W

set_option maxHeartbeats 2300000 in
/-- The normalized physical graph coefficient is bounded by the ring
exponential and the weighted cut Laplace moment of the bath. -/
theorem coldGraphDiagonalCoefficient_cutDensity_le_ringExp_mul (b : Box) (m k : ℕ)
    (v : Interaction) (T : Temperature) {U : Torus b.side × Torus b.side → ℝ≥0∞} (hU : Measurable U)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hMax : ∀ x, U x ≤ C)
    {R : ℝ} (hR₀ : 0 ≤ R) (hR : (∑' j : ℕ, segmentRingActivity volume U j) ≤ ENNReal.ofReal R)
    {ψ : Torus b.side → ℝ} {t : ℝ} (hψ : ∀ z, 0 ≤ t * ψ z)
    (hrow : ∀ z, (∫⁻ y, stringKernel volume U (z, y)) ≤ ENNReal.ofReal (t * ψ z))
    (hcol : ∀ z, (∫⁻ y, stringKernel volume U (y, z)) ≤ ENNReal.ofReal (t * ψ z))
    {ρ E : ℝ≥0∞} (hCut : ρ * (∫⁻ X, ENNReal.ofReal (Real.exp (t * cutFieldSum (b.withParticles m) ψ X))
      ∂canonicalCutLaw (b.withParticles m) v T) ≤ E) :
    ρ * (coldGraphDiagonalCoefficient b m k U (coldGraphBathCutDensity (b.withParticles m) v T) /
      (k.factorial : ℝ≥0∞)) ≤ ENNReal.ofReal (Real.exp R) * E := by
  classical
  let A := b.withParticles m
  let P := Finset.univ.filter (fun l : Fin m → Fin (k + 1) ↦ (∑ j, (l j).val) ≤ k)
  let ν := canonicalCutLaw A v T
  let W (l : Fin m → ℕ) := (2 : ℝ≥0∞)⁻¹ *
    ((∫⁻ X, ∏ j : Fin m, coldStringCol volume U (X j) (l j) ∂ν) +
      (∫⁻ X, ∏ j : Fin m, coldStringRow volume U (X j) (l j) ∂ν))
  rw [coldGraphDiagonalCoefficient_cutDensity_div_factorial_eq_profiles b m k v T hU hC hMax]
  change ρ * (∑ l ∈ P, W (fun j ↦ (l j).val) * coldGraphClosedRingCoefficient volume U (k - ∑ j, (l j).val)) ≤ _
  have hRing (j : ℕ) (hj : j ≤ k) :
      coldGraphClosedRingCoefficient volume U j ≤ ENNReal.ofReal (Real.exp R) := by
    refine le_trans (Finset.single_le_sum (f := coldGraphClosedRingCoefficient volume U)
      (fun _ _ ↦ bot_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) ?_
    exact sum_lintegral_permutationRing_div_factorial_le_exp volume hU k hR₀ hR
  calc
    _ ≤ ρ * (∑ l ∈ P, W (fun j ↦ (l j).val) * ENNReal.ofReal (Real.exp R)) := by
      exact mul_le_mul' le_rfl (Finset.sum_le_sum fun l _ ↦ mul_le_mul' le_rfl (hRing _ (Nat.sub_le _ _)))
    _ = ENNReal.ofReal (Real.exp R) * (ρ * ∑ l ∈ P, W (fun j ↦ (l j).val)) := by
      rw [← Finset.sum_mul, mul_comm _ (ENNReal.ofReal (Real.exp R)), mul_left_comm]
    _ ≤ _ := mul_le_mul' le_rfl (coldGraph_endpointSums_le_cut A v T k P hU hψ hrow hcol hCut)

/-- The Gibbs diagonal coefficient with one charge per marked edge and
the original full-sector normalization. -/
theorem coldGraphSpectralCoefficient_scale_le_ringExp_mul (b : Box) (m k : ℕ)
    (a : {a : ℝ // 0 < a}) (T : Temperature)
    (hZA : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    {U : Torus b.side × Torus b.side → ℝ≥0∞} (hU : Measurable U) (q : ℝ≥0∞)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hMax : ∀ x, q * U x ≤ C)
    {R : ℝ} (hR₀ : 0 ≤ R)
    (hR : (∑' j : ℕ, segmentRingActivity volume (fun p ↦ q * U p) j) ≤ ENNReal.ofReal R)
    {ψ : Torus b.side → ℝ} {t : ℝ} (hψ : ∀ z, 0 ≤ t * ψ z)
    (hrow : ∀ z, (∫⁻ y, stringKernel volume (fun p ↦ q * U p) (z, y)) ≤ ENNReal.ofReal (t * ψ z))
    (hcol : ∀ z, (∫⁻ y, stringKernel volume (fun p ↦ q * U p) (y, z)) ≤ ENNReal.ofReal (t * ψ z))
    {E : ℝ≥0∞} (hCut :
      ((ENNReal.ofReal (interactionPartitionFunction (b.withParticles (m + k)) (.hardSphere a) T))⁻¹ *
        ENNReal.ofReal (interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)) *
        (∫⁻ X, ENNReal.ofReal (Real.exp (t * cutFieldSum (b.withParticles m) ψ X))
          ∂canonicalCutLaw (b.withParticles m) (.hardSphere a) T) ≤ E) :
    (k.factorial : ℝ≥0∞)⁻¹ * q ^ k *
      ((ENNReal.ofReal (interactionPartitionFunction (b.withParticles (m + k)) (.hardSphere a) T))⁻¹ *
        coldGraphDiagonalCoefficient b m k U (coldGraphBathSpectralDensity (b.withParticles m) a T)) ≤
      ENNReal.ofReal (Real.exp R) * E := by
  rw [coldGraphDiagonalCoefficient_congr_ae b m k U
      (coldGraphBathSpectralDensity_ae_eq_cutDensity (b.withParticles m) a T hZA),
    coldGraphDiagonalCoefficient_const_mul b m k hU
      (measurable_coldGraphBathCutDensity (b.withParticles m) (.hardSphere a) T)]
  refine le_trans ?_ (coldGraphDiagonalCoefficient_cutDensity_le_ringExp_mul b m k (.hardSphere a) T
    (hU.const_mul q) hC hMax hR₀ hR hψ hrow hcol hCut)
  rw [div_eq_mul_inv, coldGraphDiagonalCoefficient_scale b m k hU
    (measurable_coldGraphBathCutDensity (b.withParticles m) (.hardSphere a) T) q]
  apply le_of_eq
  ac_rfl

/-- The charged physical heat coefficient has the explicit ring exponent
and the doubled string-row activity used in the cut Laplace moment. -/
theorem coldGraphSpectralHeatCoefficient_le_exp (b : Box) (m k : ℕ)
    (a : {a : ℝ // 0 < a}) (T : Temperature)
    (hZA : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    {q M A E : ℝ} (hq : 0 ≤ q) (hqSmall : q ≤ 1 / 2) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hHeat : ∀ x y, freeTorusHeatKernel b.side (h + h) x y ≤ ENNReal.ofReal M)
    (hMass : (∫⁻ x, ENNReal.ofReal (Real.sqrt (ψ x))) ≤ ENNReal.ofReal A)
    (hCut :
      ((ENNReal.ofReal (interactionPartitionFunction (b.withParticles (m + k)) (.hardSphere a) T))⁻¹ *
        ENNReal.ofReal (interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)) *
        (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * q) * cutFieldSum (b.withParticles m) (fun x ↦ Real.sqrt (ψ x)) X))
          ∂canonicalCutLaw (b.withParticles m) (.hardSphere a) T) ≤ ENNReal.ofReal (Real.exp E)) :
    let U (p : Torus b.side × Torus b.side) := ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ p.1 p.2)
    (k.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal q ^ k *
      ((ENNReal.ofReal (interactionPartitionFunction (b.withParticles (m + k)) (.hardSphere a) T))⁻¹ *
        coldGraphDiagonalCoefficient b m k U (coldGraphBathSpectralDensity (b.withParticles m) a T)) ≤
      ENNReal.ofReal (Real.exp (q * M * A + 2 * (q * M) * (q * A) + E)) := by
  intro U
  let V (p : Torus b.side × Torus b.side) := ENNReal.ofReal q * U p
  let φ (x : Torus b.side) := Real.sqrt (ψ x)
  let f (x : Torus b.side) := ENNReal.ofReal (q * φ x)
  have hφ : Measurable φ := Real.continuous_sqrt.measurable.comp hψ
  have hf : Measurable f := (hφ.const_mul q).ennreal_ofReal
  have hφ₀ (x : Torus b.side) : 0 ≤ φ x := Real.sqrt_nonneg _
  have hφB (x : Torus b.side) : φ x ≤ 1 := by simpa only [φ, Real.sqrt_one] using Real.sqrt_le_sqrt (hψB x)
  have hfB (x : Torus b.side) : f x ≤ ENNReal.ofReal (1 / 2) :=
    ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right hq (hφB x)).trans hqSmall)
  have hU : Measurable U := by
    exact (((hφ.comp measurable_fst).mul
      (measurable_freeTorusHeatKernel b.side (h + h)).ennreal_toReal).mul
        (hφ.comp measurable_snd)).ennreal_ofReal
  have hV : Measurable V := hU.const_mul _
  have hφE (x : Torus b.side) : ENNReal.ofReal (φ x) ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hφB x)
  have hPoint (p : Torus b.side × Torus b.side) : V p ≤ ENNReal.ofReal (q * M) * ENNReal.ofReal (φ p.1) := by
    change ENNReal.ofReal q * ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ p.1 p.2) ≤ _
    rw [ofReal_coldLocalizedHeatKernel b.side hh, ENNReal.ofReal_mul hq]
    calc
      _ ≤ ENNReal.ofReal q * (ENNReal.ofReal (φ p.1) * ENNReal.ofReal M * 1) :=
        mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl (hHeat _ _)) (hφE p.2))
      _ = _ := by rw [mul_one]; ac_rfl
  have hMax (p : Torus b.side × Torus b.side) : V p ≤ ENNReal.ofReal (q * M) :=
    (hPoint p).trans (mul_le_of_le_one_right' (hφE p.1))
  have hTrace : (∫⁻ x, V (x, x)) ≤ ENNReal.ofReal (q * M * A) := by
    refine (lintegral_mono fun x ↦ hPoint (x, x)).trans ?_
    rw [lintegral_const_mul _ hφ.ennreal_ofReal, ENNReal.ofReal_mul (mul_nonneg hq hM)]
    exact mul_le_mul' le_rfl hMass
  have hRow (x : Torus b.side) : (∫⁻ y, V (x, y)) ≤ f x := by
    change (∫⁻ y, ENNReal.ofReal q * U (x, y)) ≤ ENNReal.ofReal (q * φ x)
    have hR : Measurable (fun y ↦ U (x, y)) := hU.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_const_mul _ hR, ENNReal.ofReal_mul hq]
    exact mul_le_mul' le_rfl (lintegral_coldLocalizedHeatKernel_row_le b.side hh ψ hψB x)
  have hCol (y : Torus b.side) : (∫⁻ x, V (x, y)) ≤ f y := by
    change (∫⁻ x, ENNReal.ofReal q * U (x, y)) ≤ ENNReal.ofReal (q * φ y)
    have hC : Measurable (fun x ↦ U (x, y)) := hU.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_const_mul _ hC, ENNReal.ofReal_mul hq]
    exact mul_le_mul' le_rfl (lintegral_coldLocalizedHeatKernel_col_le b.side hh ψ hψB y)
  have hfMass : (∫⁻ x, f x) ≤ ENNReal.ofReal (q * A) := by
    simp_rw [f, ENNReal.ofReal_mul hq]
    rw [lintegral_const_mul _ hφ.ennreal_ofReal]
    exact mul_le_mul' le_rfl hMass
  have hGeom : ((1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2))⁻¹ = ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hDouble (x : Torus b.side) : ENNReal.ofReal 2 * f x = ENNReal.ofReal ((2 * q) * φ x) := by
    dsimp only [f]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  have hRowK (x : Torus b.side) : (∫⁻ y, stringKernel volume V (x, y)) ≤ ENNReal.ofReal ((2 * q) * φ x) := by
    rw [← hDouble x, ← hGeom]
    exact row_stringKernel_le volume hV hRow hfB x
  have hColK (x : Torus b.side) : (∫⁻ y, stringKernel volume V (y, x)) ≤ ENNReal.ofReal ((2 * q) * φ x) := by
    rw [← hDouble x, ← hGeom]
    exact column_stringKernel_le volume hV hCol hfB x
  have hR : (∑' j : ℕ, segmentRingActivity volume V j) ≤
      ENNReal.ofReal (q * M * A + 2 * (q * M) * (q * A)) := by
    calc
      _ ≤ (∫⁻ x, V (x, x)) + ENNReal.ofReal (q * M) *
          ((1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2))⁻¹ * (∫⁻ x, f x) :=
        tsum_ringActivity_le volume hV hMax hCol hfB hf
      _ ≤ ENNReal.ofReal (q * M * A) + ENNReal.ofReal (q * M) * ENNReal.ofReal 2 * ENNReal.ofReal (q * A) := by
        rw [hGeom]
        exact add_le_add hTrace (mul_le_mul' le_rfl hfMass)
      _ = _ := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hq hM), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  refine le_trans (coldGraphSpectralCoefficient_scale_le_ringExp_mul b m k a T hZA hU (ENNReal.ofReal q)
    ENNReal.ofReal_ne_top hMax (by positivity) hR (fun x ↦ by positivity) hRowK hColK hCut) ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]

end
end BoseEinstein
