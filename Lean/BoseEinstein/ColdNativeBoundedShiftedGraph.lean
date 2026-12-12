import BoseEinstein.ColdNativeBoundedShiftedMoment
import BoseEinstein.ColdNativeBoundedTerminalDiameter
import BoseEinstein.ColdGraphShiftedSparseCover

/-! # The bounded-repulsion shifted bath graph and its physical coefficients -/

namespace BoseEinstein

open MeasureTheory Filter Set OAI.HardSphere OAI.HardSphere.Wiener MarkedSegment
open scoped ComplexConjugate ENNReal InnerProductSpace

open private exists_boundedNormalHeat_smearedNorm_measurable_bound
  canonicalCutLaw_lintegral_ofReal_eq_bounded_weightedPositionTrace from BoseEinstein.ColdNativeBoundedTerminalDiameter
open private measurable_coldOrderedPositionWeight from BoseEinstein.CanonicalColdNormalHeat
open private countable_boundedEigenIndex from BoseEinstein.CanonicalTerminalBoundedPosition
open private measurable_coldHeatFeature from BoseEinstein.CanonicalMarkedColdHeatTraceClass
open private exists_freeTorusHeatKernel_fixedSide_bound from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss
open private lintegral_configuration_prod from BoseEinstein.CanonicalMarkedColdHeatProduct
open private ofReal_tsum_div_le from BoseEinstein.CanonicalColdSingletonAntiHeat
open private ofReal_weighted_add_le from BoseEinstein.CanonicalColdSingletonAffineHeat
open private coldGraphDiagonalCoefficient_tsum coldGraphDiagonalCoefficient_congr_ae
  coldGraphDiagonalCoefficient_const_mul ofReal_mul_norm_le_endpointAverage from BoseEinstein.ColdGraphCoefficientAssembly

open private sqrt_coldCoverGaussianProfile from BoseEinstein.ColdGraphPhysicalProbe

noncomputable section

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Integrated against the physical heat columns, the embedding sum
has one localized Gram edge from each added label to its image. A
pointwise measurable majorant also permits summation over Gibbs states. -/
private theorem exists_boundedColdAdjointGramEmbedding_measurable_bound
    (b : Box) (m k : ℕ) (w : BoundedRepulsion)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ))
    (v : BosonicL2 (b.withParticles m))
    (F : Configuration (b.withParticles m) → ℂ) (hF : Measurable F) {N : ℝ}
    (hFB : ∀ X, ‖F X‖ ≤ N) (hFEq : v.val =ᵐ[volume] F)
    (hSym : ∀ τ Y, F (relabelConfiguration (b.withParticles m) τ Y) = F Y) :
    let A := b.withParticles m
    let B := b.withParticles (m + k)
    letI : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
    letI : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
    let D (z : Configuration (b.withParticles k)) : BosonicL2 B →L[ℂ] BosonicL2 A :=
      boundedColdSmearedAnnihilationProduct b m k (fun i ↦ g (z i))
    let split := splitConfiguration m k b.side
    ∃ H : Configuration (b.withParticles k) → ℝ≥0∞, Measurable H ∧
      (∀ z, ENNReal.ofReal (‖(ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := BosonicL2 B)
        (F := BosonicL2 A) (D z)) v‖ ^ 2) ≤ H z) ∧
      (∫⁻ z, H z) =
      ∑ e : Fin k ↪ Fin B.particles, ∫⁻ X : Configuration B,
        (∏ i : Fin k, ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ (X (Fin.natAdd m i)) (X (e i)))) *
          ENNReal.ofReal (‖F (split X).1‖ *
            ‖F (split (relabelConfiguration B (coldMarkedEmbeddingCompletion m k e) X)).1‖) := by
  intro A B D split
  let _ : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
  let _ : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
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
  let weight (e : E) (x : X) := ‖F (split x).1‖ * ‖F (split (R e x)).1‖
  let Q (e : E) (p : P × X) :=
    (∏ i, ENNReal.ofReal (G (p.2 (I i)) (p.1 i) * G (p.2 (e i)) (p.1 i))) * ENNReal.ofReal (weight e p.2)
  have hG : Measurable (Function.uncurry G) := measurable_coldHeatFeature b.side h hψ
  have hGx (x : T) : Measurable (G x) := hG.comp (measurable_const.prodMk measurable_id)
  have hGz (z : T) : Measurable (fun x : T ↦ G x z) := hG.comp (measurable_id.prodMk measurable_const)
  have hG₀ (x z : T) : 0 ≤ G x z := mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  obtain ⟨C, hC, hHeat⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side hh
  have hGB (x z : T) : ‖(G x z : ℂ)‖ ≤ C.toReal := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hG₀ x z)]
    have hθ : Real.sqrt (ψ x) ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hψB x)
    exact (mul_le_of_le_one_left ENNReal.toReal_nonneg hθ).trans (ENNReal.toReal_mono hC (hHeat x z))
  have hw (e : E) : Measurable (weight e) := by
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
    simp only [hR, Q, weight]
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ mul_nonneg (hG₀ _ _) (hG₀ _ _)), mul_comm]
  have hPt (z : P) : ENNReal.ofReal (‖(ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := BosonicL2 B)
      (F := BosonicL2 A) (D z)) v‖ ^ 2) ≤ ∑ e : E, ∫⁻ x : X, Q e (z, x) ∂μ := by
    let W (e : E) (x : X) := conj (V z x) * V z (R e x)
    let g₀ (i : Fin k) (x : Torus b.side) := (G x (z i) : ℂ)
    have hg₀ (i : Fin k) : Measurable (g₀ i) := Complex.continuous_ofReal.measurable.comp (hGz (z i))
    have hg₀B (i : Fin k) (x : Torus b.side) : ‖g₀ i x‖ ≤ C.toReal := hGB x (z i)
    let U := (memLp_coldUnprojectedCreationWave b m k hg₀ hF hg₀B hFB).toLp (V z)
    have hU : U =ᵐ[volume] V z := (memLp_coldUnprojectedCreationWave b m k hg₀ hF hg₀B hFB).coeFn_toLp
    have hAdj : (D z).adjoint v =
        (Real.sqrt ((m + k).descFactorial k : ℝ) : ℂ) • (bosonicSubmodule B).orthogonalProjectionOnto U :=
      boundedColdSmearedAnnihilationProduct_adjoint_eq_tensor b m k w (fun i ↦ g (z i)) g₀
        ENNReal.toReal_nonneg hg₀ hg₀B (fun i ↦ hg (z i)) v F hF hFB hFEq
    have hUpper : ‖(D z).adjoint v‖ ^ 2 ≤ (∑ e : E, ∫ x : X, W e x ∂μ).re := by
      rw [hAdj, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _), bosonicProjection_norm_sq_eq_permutation_integral B U (V z) hU]
      exact le_of_eq (coldCreation_permutation_sum_eq_embedding_sum b m k g₀ F hSym)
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
  change (∫⁻ z : P, (∏ i, H i (z i)) * ENNReal.ofReal (weight e x) ∂ν) = _
  rw [lintegral_mul_const _ hPi, lintegral_configuration_prod b k H hH]
  apply congrArg (· * ENNReal.ofReal (weight e x))
  apply Finset.prod_congr rfl
  intro i _
  change (∫⁻ z, ENNReal.ofReal (G (x (I i)) z * G (x (e i)) z)) =
    ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ (x (I i)) (x (e i)))
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_coldLocalizedHeatFeature_mul b.side hh ψ _ _)
    (Eventually.of_forall fun z ↦ mul_nonneg (hG₀ _ z) (hG₀ _ z)),
    ← coldLocalizedHeatKernel_eq_integral_feature_mul b.side hh]

set_option maxHeartbeats 2400000 in
/-- The normal Gibbs endpoint has a measurable majorant at every degree,
whose exact integral is the canonical ordered position factorial moment. -/
theorem exists_boundedColdSmearedProductNormalMoment_measurable_bound
    (b : Box) (m k : ℕ) (v : BoundedRepulsion) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction (b.withParticles (m + k)) (.bounded v) T)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ)) :
    let B := b.withParticles (m + k)
    ∃ H : Configuration (b.withParticles k) → ℝ≥0∞, Measurable H ∧
      (∀ z, ENNReal.ofReal (boundedColdSmearedProductNormalMoment b m k v T (fun i ↦ g (z i))) ≤ H z) ∧
      (∫⁻ z, H z) = ∫⁻ X, ENNReal.ofReal (coldOrderedPositionWeight B k (fun x ↦ Real.sqrt (ψ x)) X)
        ∂canonicalCutLaw B (.bounded v) T := by
  intro B
  let P := Configuration (b.withParticles k)
  let J := BoundedEigenIndex B v
  let : Countable J := countable_boundedEigenIndex B v
  let W := boltzmannWeight (boundedEigenenergy B v) T
  let Z := ENNReal.ofReal (interactionPartitionFunction B (.bounded v) T)
  let G := coldOrderedPositionWeight B k (fun x ↦ Real.sqrt (ψ x))
  choose U hUm hUb hUeq using fun j : J ↦ exists_boundedNormalHeat_smearedNorm_measurable_bound b m k v hh hψ hψB g hg j
  have hU (j : J) : Measurable (fun z : P ↦ ENNReal.ofReal (W j) * U j z) := (hUm j).const_mul _
  have hSum : Measurable (fun z : P ↦ ∑' j : J, ENNReal.ofReal (W j) * U j z) := Measurable.tsum hU
  refine ⟨fun z ↦ Z⁻¹ * (∑' j : J, ENNReal.ofReal (W j) * U j z), hSum.const_mul _, ?_, ?_⟩
  · intro z
    let N (j : J) := ‖boundedColdSmearedAnnihilationProduct b m k
      (fun i ↦ g (z i)) (boundedEigenbasis B v j)‖ ^ 2
    change ENNReal.ofReal ((∑' j : J, W j * N j) / interactionPartitionFunction B (.bounded v) T) ≤ _
    refine (ofReal_tsum_div_le hZ (fun j ↦ (boltzmannWeight_pos (boundedEigenenergy B v) T j).le)
      (fun j ↦ sq_nonneg _)).trans ?_
    exact mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun j ↦ mul_le_mul' le_rfl (hUb j z))
  · have hG : Measurable G :=
      measurable_coldOrderedPositionWeight B k (Real.continuous_sqrt.measurable.comp hψ)
    have hDiag := canonicalCutLaw_lintegral_ofReal_eq_bounded_weightedPositionTrace B v T hZ hG
    have hEq : (∑' j : J, ENNReal.ofReal (W j) * (∫⁻ z : P, U j z)) =
        Z * (∫⁻ X, ENNReal.ofReal (G X) ∂canonicalCutLaw B (.bounded v) T) :=
      (tsum_congr fun j ↦ congrArg (ENNReal.ofReal (W j) * ·) (hUeq j)).trans hDiag.symm
    rw [lintegral_const_mul _ hSum, lintegral_tsum (fun j ↦ (hU j).aemeasurable)]
    change Z⁻¹ * (∑' j : J, ∫⁻ z : P, ENNReal.ofReal (W j) * U j z) = _
    rw [show (∑' j : J, ∫⁻ z : P, ENNReal.ofReal (W j) * U j z) =
        ∑' j : J, ENNReal.ofReal (W j) * (∫⁻ z : P, U j z) from
      tsum_congr fun j ↦ lintegral_const_mul _ (hUm j)]
    rw [hEq, ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ).ne' ENNReal.ofReal_ne_top, one_mul]

/-- The unnormalized bounded-repulsion Gibbs position density of the bath. -/
def boundedColdGraphBathSpectralDensity (b : Box) (v : BoundedRepulsion) (T : Temperature)
    (X : Configuration b) : ℝ≥0∞ :=
  ∑' j : BoundedEigenIndex b v, ENNReal.ofReal (boltzmannWeight (boundedEigenenergy b v) T j) *
    ENNReal.ofReal (‖(boundedEigenbasis b v j).val X‖ ^ 2)

theorem measurable_boundedColdGraphBathSpectralDensity (b : Box) (v : BoundedRepulsion) (T : Temperature) :
    Measurable (boundedColdGraphBathSpectralDensity b v T) := by
  let : Countable (BoundedEigenIndex b v) := countable_boundedEigenIndex b v
  exact Measurable.tsum fun j ↦
    (((Lp.stronglyMeasurable (boundedEigenbasis b v j).val).measurable.norm.pow_const 2).ennreal_ofReal).const_mul _

/-- A measurable position test of the physical Gibbs density reduces to
the exact normalized canonical cut expectation. -/
theorem lintegral_boundedColdGraphBathSpectralDensity_test (b : Box)
    (v : BoundedRepulsion) (T : Temperature) (hZ : 0 < interactionPartitionFunction b (.bounded v) T)
    {G : Configuration b → ℝ} (hG : Measurable G) :
    (∫⁻ X, ENNReal.ofReal (G X) * boundedColdGraphBathSpectralDensity b v T X) =
      ENNReal.ofReal (interactionPartitionFunction b (.bounded v) T) *
        (∫⁻ X, ENNReal.ofReal (G X) ∂canonicalCutLaw b (.bounded v) T) := by
  let : Countable (BoundedEigenIndex b v) := countable_boundedEigenIndex b v
  let d (j : BoundedEigenIndex b v) (X : Configuration b) := ENNReal.ofReal (‖(boundedEigenbasis b v j).val X‖ ^ 2)
  let w (j : BoundedEigenIndex b v) := ENNReal.ofReal (boltzmannWeight (boundedEigenenergy b v) T j)
  have hd (j : BoundedEigenIndex b v) : Measurable (d j) :=
    ((Lp.stronglyMeasurable (boundedEigenbasis b v j).val).measurable.norm.pow_const 2).ennreal_ofReal
  change (∫⁻ X, ENNReal.ofReal (G X) * ∑' j, w j * d j X) = _
  simp_rw [← ENNReal.tsum_mul_left, mul_left_comm (ENNReal.ofReal (G _))]
  have hProd (j : BoundedEigenIndex b v) : Measurable (fun X ↦ ENNReal.ofReal (G X) * d j X) :=
    hG.ennreal_ofReal.mul (hd j)
  have hWeighted (j : BoundedEigenIndex b v) :
      Measurable (fun X ↦ w j * (ENNReal.ofReal (G X) * d j X)) := (hProd j).const_mul (w j)
  rw [lintegral_tsum (fun j ↦ (hWeighted j).aemeasurable)]
  refine Eq.trans ?_ (canonicalCutLaw_lintegral_ofReal_eq_bounded_weightedPositionTrace b v T hZ hG).symm
  exact tsum_congr fun j ↦ lintegral_const_mul (w j) (hProd j)


theorem boundedColdGraphBathSpectralDensity_ae_eq_cutDensity (b : Box)
    (v : BoundedRepulsion) (T : Temperature) :
    boundedColdGraphBathSpectralDensity b v T =ᵐ[volume] fun X ↦
      ENNReal.ofReal (interactionPartitionFunction b (.bounded v) T) *
        coldGraphBathCutDensity b (.bounded v) T X := by
  let d := coldGraphBathCutDensity b (.bounded v) T
  let Z := ENNReal.ofReal (interactionPartitionFunction b (.bounded v) T)
  have hd := measurable_coldGraphBathCutDensity b (.bounded v) T
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (measurable_boundedColdGraphBathSpectralDensity b v T)
    (hd.const_mul Z)
  intro S hS _
  let G := S.indicator (fun _ : Configuration b ↦ (1 : ℝ))
  have hG : Measurable G := measurable_const.indicator hS
  have hI {f : Configuration b → ℝ≥0∞} :
      (∫⁻ X, ENNReal.ofReal (G X) * f X) = ∫⁻ X in S, f X := by
    rw [← lintegral_indicator hS]
    apply lintegral_congr
    intro X
    by_cases hx : X ∈ S <;> simp [G, hx]
  rw [← hI, ← hI, lintegral_boundedColdGraphBathSpectralDensity_test b v T
    (boundedPartitionFunction_pos b v T) hG]
  change Z * (∫⁻ X, ENNReal.ofReal (G X) ∂canonicalCutLaw b (.bounded v) T) =
    ∫⁻ X, ENNReal.ofReal (G X) * (Z * d X)
  simp_rw [mul_left_comm (ENNReal.ofReal (G _)), mul_comm (ENNReal.ofReal (G _)) (d _)]
  have hM : Measurable (fun X ↦ d X * ENNReal.ofReal (G X)) := hd.mul hG.ennreal_ofReal
  rw [lintegral_const_mul Z hM,
    lintegral_coldGraphBathCutDensity_mul b (.bounded v) T hG.ennreal_ofReal]

/-- The Gibbs creation moment measured against the full-sector partition. -/
def boundedColdSmearedProductAntiNormalFullPartitionMoment (b : Box) (m k : ℕ)
    (v : BoundedRepulsion) (T : Temperature) (g : Fin k → ColdTorusL2 b.side) : ℝ :=
  let A := b.withParticles m
  let B := b.withParticles (m + k)
  letI : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
  letI : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
  let D := boundedColdSmearedAnnihilationProduct b m k g
  (∑' j, boltzmannWeight (boundedEigenenergy A v) T j * ‖D.adjoint (boundedEigenbasis A v j)‖ ^ 2) /
    interactionPartitionFunction B (.bounded v) T

set_option maxHeartbeats 3500000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The whole anti-normal Gibbs moment has a measurable majorant whose
integral is controlled by the concrete weighted embedding coefficient.
This passes from each projected creation wave to a single bath density. -/
theorem exists_boundedColdSmearedProductAntiNormalMoment_measurable_bound_graph
    (b : Box) (m k : ℕ) (v : BoundedRepulsion) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction (b.withParticles (m + k)) (.bounded v) T)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ)) :
    let U (p : Torus b.side × Torus b.side) := ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ p.1 p.2)
    let B := b.withParticles (m + k)
    ∃ H : Configuration (b.withParticles k) → ℝ≥0∞, Measurable H ∧
      (∀ z, ENNReal.ofReal (boundedColdSmearedProductAntiNormalFullPartitionMoment b m k v T (fun i ↦ g (z i))) ≤ H z) ∧
      (∫⁻ z, H z) ≤ (ENNReal.ofReal (interactionPartitionFunction B (.bounded v) T))⁻¹ *
        coldGraphDiagonalCoefficient b m k U (boundedColdGraphBathSpectralDensity (b.withParticles m) v T) := by
  intro U B
  let A := b.withParticles m
  let P := Configuration (b.withParticles k)
  let E := BoundedEigenIndex A v
  let : Countable E := countable_boundedEigenIndex A v
  let _ : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
  let _ : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
  let D (z : P) : BosonicL2 B →L[ℂ] BosonicL2 A :=
    boundedColdSmearedAnnihilationProduct b m k (fun i ↦ g (z i))
  let N (z : P) (j : E) := ‖(ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := BosonicL2 B)
    (F := BosonicL2 A) (D z)) (boundedEigenbasis A v j)‖ ^ 2
  let W := boltzmannWeight (boundedEigenenergy A v) T
  let Z := ENNReal.ofReal (interactionPartitionFunction B (.bounded v) T)
  let d (j : E) (X : Configuration A) := ENNReal.ofReal (‖(boundedEigenbasis A v j).val X‖ ^ 2)
  choose _ F _ hF hFB hFEq hSym using fun j : E ↦
    exists_bounded_pointwiseSymmetric_softEigenbasis A v j
  choose H hHm hHb hHeq using fun j : E ↦ exists_boundedColdAdjointGramEmbedding_measurable_bound b m k v
    hh hψ hψB g hg (boundedEigenbasis A v j) (F j) (hF j) (hFB j) (hFEq j) (hSym j)
  have hU : Measurable U := by
    have hS := (Real.continuous_sqrt.measurable.comp hψ).ennreal_ofReal
    have hP := ((hS.comp measurable_fst).mul (measurable_freeTorusHeatKernel b.side (h + h))).mul
      (hS.comp measurable_snd)
    convert hP using 1
    funext p
    exact ofReal_coldLocalizedHeatKernel b.side hh ψ p.1 p.2
  have hd (j : E) : Measurable (d j) :=
    ((Lp.stronglyMeasurable (boundedEigenbasis A v j).val).measurable.norm.pow_const 2).ennreal_ofReal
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
    change ENNReal.ofReal ((∑' j : E, W j * N z j) / interactionPartitionFunction B (.bounded v) T) ≤ _
    refine (ofReal_tsum_div_le hZ (fun j ↦ (boltzmannWeight_pos (boundedEigenenergy A v) T j).le)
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



set_option maxHeartbeats 2200000 in
/-- The chemical-potential shift weights the anti-normal endpoint only. -/
theorem lintegral_boundedColdSmearedProductShiftedAffineMoment_le_coldGraph
    (b : Box) (m k : ℕ) (v : BoundedRepulsion) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction (b.withParticles (m + k)) (.bounded v) T)
    {s χ : ℝ} (hs : 0 ≤ s) (hShort : s ≤ T.val⁻¹) (hχ : 0 ≤ χ)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ)) :
    let A := b.withParticles m
    let B := b.withParticles (m + k)
    let τ := s / T.val⁻¹
    let U (p : Torus b.side × Torus b.side) := ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ p.1 p.2)
    (∫⁻ z : Configuration (b.withParticles k),
      ENNReal.ofReal (boundedColdSmearedProductShiftedAffineMoment b m k v T s χ (fun i ↦ g (z i)))) ≤
      ENNReal.ofReal (1 - τ) *
        (∫⁻ X, ENNReal.ofReal (coldOrderedPositionWeight B k (fun x ↦ Real.sqrt (ψ x)) X)
          ∂canonicalCutLaw B (.bounded v) T) +
        ENNReal.ofReal τ * (ENNReal.ofReal χ * ((ENNReal.ofReal (interactionPartitionFunction B (.bounded v) T))⁻¹ *
          coldGraphDiagonalCoefficient b m k U (boundedColdGraphBathSpectralDensity A v T))) := by
  intro A B τ U
  obtain ⟨N, hNm, hNb, hNe⟩ :=
    exists_boundedColdSmearedProductNormalMoment_measurable_bound b m k v T hZ hh hψ hψB g hg
  obtain ⟨G, hGm, hGb, hGe⟩ :=
    exists_boundedColdSmearedProductAntiNormalMoment_measurable_bound_graph b m k v T hZ hh hψ hψB g hg
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hτ : 0 ≤ τ := div_nonneg hs hβ.le
  have hτ₁ : τ ≤ 1 := (div_le_one₀ hβ).mpr hShort
  let W := ENNReal.ofReal χ
  have hWG : Measurable (fun z ↦ W * G z) := hGm.const_mul W
  have hNN : Measurable (fun z ↦ ENNReal.ofReal (1 - τ) * N z) := hNm.const_mul _
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (1 - τ) * N z + ENNReal.ofReal τ * (W * G z) := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal (boundedColdSmearedProductShiftedAffineMoment b m k v T s χ (fun i ↦ g (z i))) ≤
        ENNReal.ofReal (1 - τ) * N z + ENNReal.ofReal τ * (W * G z)
      change ENNReal.ofReal ((1 - τ) * boundedColdSmearedProductNormalMoment b m k v T (fun i ↦ g (z i)) +
        τ * (χ * boundedColdSmearedProductAntiNormalFullPartitionMoment b m k v T (fun i ↦ g (z i)))) ≤ _
      apply ofReal_weighted_add_le hτ hτ₁ (hNb z)
      rw [ENNReal.ofReal_mul hχ]
      exact mul_le_mul' le_rfl (hGb z)
    _ ≤ _ := by
      rw [lintegral_add_left hNN, lintegral_const_mul _ hNm, lintegral_const_mul _ hWG,
        lintegral_const_mul _ hGm, hNe]
      exact add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hGe))


/-- The shifted anti-normal graph can be tested directly on the physical bath cut. -/
theorem boundedColdGraphCoefficient_shifted_eq_cut (b : Box) (m k : ℕ)
    (v : BoundedRepulsion) (T : Temperature) {U : Torus b.side × Torus b.side → ℝ≥0∞}
    (hU : Measurable U) (χ : ℝ) :
    let A := b.withParticles m
    let B := b.withParticles (m + k)
    let Z_A := ENNReal.ofReal (interactionPartitionFunction A (.bounded v) T)
    let Z_B := ENNReal.ofReal (interactionPartitionFunction B (.bounded v) T)
    ENNReal.ofReal χ * (Z_B⁻¹ *
      coldGraphDiagonalCoefficient b m k U (boundedColdGraphBathSpectralDensity A v T)) =
      (ENNReal.ofReal χ * (Z_B⁻¹ * Z_A)) *
        coldGraphDiagonalCoefficient b m k U (coldGraphBathCutDensity A (.bounded v) T) := by
  intro A B Z_A Z_B
  rw [coldGraphDiagonalCoefficient_congr_ae b m k U
    (boundedColdGraphBathSpectralDensity_ae_eq_cutDensity A v T),
    coldGraphDiagonalCoefficient_const_mul b m k hU (measurable_coldGraphBathCutDensity A (.bounded v) T)]
  dsimp only [Z_A]
  ac_rfl

/-- The charged physical heat coefficient has the explicit ring exponent
and the doubled string-row activity used in the cut Laplace moment. -/
theorem coldGraphCutHeatCoefficient_weighted_le_exp (b : Box) (m k : ℕ)
    (v : Interaction) (T : Temperature)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    {q M A E : ℝ} (hq : 0 ≤ q) (hqSmall : q ≤ 1 / 2) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hHeat : ∀ x y, freeTorusHeatKernel b.side (h + h) x y ≤ ENNReal.ofReal M)
    (hMass : (∫⁻ x, ENNReal.ofReal (Real.sqrt (ψ x))) ≤ ENNReal.ofReal A)
    {ρ : ℝ≥0∞} (hCut : ρ *
        (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * q) * cutFieldSum (b.withParticles m) (fun x ↦ Real.sqrt (ψ x)) X))
          ∂canonicalCutLaw (b.withParticles m) v T) ≤ ENNReal.ofReal (Real.exp E)) :
    let U (p : Torus b.side × Torus b.side) := ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ p.1 p.2)
    (k.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal q ^ k *
      (ρ * coldGraphDiagonalCoefficient b m k U (coldGraphBathCutDensity (b.withParticles m) v T)) ≤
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
  refine le_trans ?_ ((coldGraphDiagonalCoefficient_cutDensity_le_ringExp_mul b m k v T hV
    ENNReal.ofReal_ne_top hMax (by positivity) hR (fun x ↦ by positivity) hRowK hColK hCut).trans_eq ?_)
  · rw [div_eq_mul_inv, coldGraphDiagonalCoefficient_scale b m k hU
      (measurable_coldGraphBathCutDensity (b.withParticles m) v T) (ENNReal.ofReal q)]
    apply le_of_eq
    ac_rfl
  · rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]

set_option maxHeartbeats 2300000 in
/-- The actual localized kernel coefficient in a bounded-repulsion sector
has geometric decay with the short-arc charge and the shifted bath cut. -/
theorem canonicalBoundedColdCloseKernelCoefficient_le_shifted_geometric
    (b : Box) (v : BoundedRepulsion) (T : Temperature) (k : ℕ) (hk : k ≤ b.particles)
    {s : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹) {h : ℝ} (hh : 0 < h)
    {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1) (μ : ℝ) (q : ℝ≥0∞)
    {θ M A E_N E_A : ℝ} (hθ : 0 ≤ θ) (hθSmall : θ ≤ 1 / 2) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hCharge : ENNReal.ofReal (Real.exp (s * μ)) * q ≤ (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal θ)
    (hHeat : ∀ x y, freeTorusHeatKernel b.side (h + h) x y ≤ ENNReal.ofReal M)
    (hMass : (∫⁻ x, ENNReal.ofReal (Real.sqrt (ψ x))) ≤ ENNReal.ofReal A)
    (hCutN : (∫⁻ X, ENNReal.ofReal (Real.exp (θ * cutFieldSum b (fun x ↦ Real.sqrt (ψ x)) X))
       ∂canonicalCutLaw b (.bounded v) T) ≤ ENNReal.ofReal (Real.exp E_N))
    (hCutA :
      let B := b.withParticles (b.particles - k)
      (ENNReal.ofReal (Real.exp (-T.val⁻¹ * μ * k)) *
        ((ENNReal.ofReal (interactionPartitionFunction b (.bounded v) T))⁻¹ *
          ENNReal.ofReal (interactionPartitionFunction B (.bounded v) T))) *
        (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * θ) * cutFieldSum B (fun x ↦ Real.sqrt (ψ x)) X))
          ∂canonicalCutLaw B (.bounded v) T) ≤ ENNReal.ofReal (Real.exp E_A)) :
    canonicalColdCloseKernelCoefficient b (.bounded v) T s h ψ q k ≤
      ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp (max E_N (θ * M * A + 2 * (θ * M) * (θ * A) + E_A))) := by
  let m := b.particles - k
  let χ := Real.exp (-T.val⁻¹ * μ * k)
  let Y := max E_N (θ * M * A + 2 * (θ * M) * (θ * A) + E_A)
  let B := b.withParticles (m + k)
  let U (p : Torus b.side × Torus b.side) := ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ p.1 p.2)
  let τ := s / T.val⁻¹
  let Fk := (k.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal θ ^ k
  let H := ENNReal.ofReal (Real.exp Y)
  let G := ENNReal.ofReal χ * ((ENNReal.ofReal (interactionPartitionFunction B (.bounded v) T))⁻¹ *
    coldGraphDiagonalCoefficient b m k U (boundedColdGraphBathSpectralDensity (b.withParticles m) v T))
  let N := ∫⁻ X, ENNReal.ofReal (coldOrderedPositionWeight B k (fun x ↦ Real.sqrt (ψ x)) X)
    ∂canonicalCutLaw B (.bounded v) T
  have hN : m + k = b.particles := Nat.sub_add_cancel hk
  have hB : B = b := by simp only [B, hN]
  have hZB : 0 < interactionPartitionFunction B (.bounded v) T := boundedPartitionFunction_pos B v T
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hτ₀ : 0 ≤ τ := div_nonneg hs.le hβ.le
  have hτ₁ : τ ≤ 1 := (div_le_one₀ hβ).mpr hShort.le
  have hSum : ENNReal.ofReal (1 - τ) + ENNReal.ofReal τ = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hτ₁) hτ₀, sub_add_cancel, ENNReal.ofReal_one]
  obtain ⟨g, hg, hUpper⟩ := exists_canonicalBoundedColdCloseKernelCoefficient_le_shiftedAffine b v T k hk s
    hs hShort hh hψ hψB μ q
  have hMoment := lintegral_boundedColdSmearedProductShiftedAffineMoment_le_coldGraph b m k v T hZB (χ := χ) hs.le hShort.le
    (Real.exp_nonneg _) hh hψ hψB g hg
  have hNormalAt (n : ℕ) (hn : n = b.particles) :
      Fk * (∫⁻ X, ENNReal.ofReal (coldOrderedPositionWeight (b.withParticles n) k
        (fun x ↦ Real.sqrt (ψ x)) X) ∂canonicalCutLaw (b.withParticles n) (.bounded v) T) ≤ H := by
    subst n
    exact (scaled_coldOrderedPositionWeight_le_canonicalCutLaplace b (.bounded v) T
      (Real.continuous_sqrt.measurable.comp hψ) (fun _ ↦ Real.sqrt_nonneg _) hθ hk).trans
      (hCutN.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_max_left _ _))))
  have hNormal : Fk * N ≤ H := hNormalAt _ hN
  have hCutA' : (ENNReal.ofReal χ * ((ENNReal.ofReal (interactionPartitionFunction B (.bounded v) T))⁻¹ *
      ENNReal.ofReal (interactionPartitionFunction (b.withParticles m) (.bounded v) T))) *
      (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * θ) * cutFieldSum (b.withParticles m) (fun x ↦ Real.sqrt (ψ x)) X))
        ∂canonicalCutLaw (b.withParticles m) (.bounded v) T) ≤ ENNReal.ofReal (Real.exp E_A) := by
    rw [hB]
    exact hCutA
  have hU : Measurable U := by
    have hS := (Real.continuous_sqrt.measurable.comp hψ).ennreal_ofReal
    have hm := ((hS.comp measurable_fst).mul (measurable_freeTorusHeatKernel b.side (h + h))).mul
      (hS.comp measurable_snd)
    convert hm using 1
    funext p
    exact ofReal_coldLocalizedHeatKernel b.side hh ψ p.1 p.2
  have hAnti : Fk * G ≤ H := by
    unfold G
    rw [boundedColdGraphCoefficient_shifted_eq_cut b m k v T hU χ]
    exact (coldGraphCutHeatCoefficient_weighted_le_exp b m k (.bounded v) T hh hψ hψB
      hθ hθSmall hM hA hHeat hMass hCutA').trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_max_right _ _)))
  have hComb : Fk * (ENNReal.ofReal (1 - τ) * N + ENNReal.ofReal τ * G) ≤ H := by
    calc
      _ = ENNReal.ofReal (1 - τ) * (Fk * N) + ENNReal.ofReal τ * (Fk * G) := by
        rw [mul_add, mul_left_comm Fk, mul_left_comm Fk]
      _ ≤ ENNReal.ofReal (1 - τ) * H + ENNReal.ofReal τ * H :=
        add_le_add (mul_le_mul' le_rfl hNormal) (mul_le_mul' le_rfl hAnti)
      _ = _ := by rw [← add_mul, hSum, one_mul]
  refine hUpper.trans (le_trans (mul_le_mul' le_rfl hMoment) ?_)
  change (k.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (Real.exp (s * μ)) * q) ^ k *
    (ENNReal.ofReal (1 - τ) * N + ENNReal.ofReal τ * G) ≤ _
  calc
    _ ≤ (k.factorial : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞)⁻¹) * ENNReal.ofReal θ) ^ k *
      (ENNReal.ofReal (1 - τ) * N + ENNReal.ofReal τ * G) :=
      mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hCharge k)) le_rfl
    _ = ((2 : ℝ≥0∞)⁻¹) ^ k * (Fk * (ENNReal.ofReal (1 - τ) * N + ENNReal.ofReal τ * G)) := by
      rw [mul_pow]
      unfold Fk
      ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl hComb


set_option maxHeartbeats 2300000 in
/-- A single pressure estimate on the physical sparse cover at the
doubled activity controls every Gaussian localized degree. The ring
mass is proportional to the physical cover cardinality times `r³`. -/
theorem canonicalBoundedColdCloseKernelCoefficient_le_shifted_sparseCover {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : Box) (w : BoundedRepulsion) (T : Temperature) (center : ι → Torus b.side)
    {s h : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹) (hh : 0 < h)
    {c K t r : ℝ} (hc : 0 < c) (hK : 0 < K) (ht : 0 < t) (hr : 0 < r) (htK : t ≤ K * r ^ 2)
    (radiusFactor μ : ℝ) (q : ℝ≥0∞)
    {θ M E : ℝ} (hθ : 0 ≤ θ) (hθSmall : θ ≤ 1 / 2) (hM : 0 ≤ M)
    (hCharge : ENNReal.ofReal (Real.exp (s * μ)) * q ≤ (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal θ)
    (hHeat : ∀ x y, freeTorusHeatKernel b.side (h + h) x y ≤ ENNReal.ofReal M)
    (hCut : ∀ j ≤ b.particles,
      let B := b.withParticles j
      let D := Real.exp (radiusFactor + 1 / (4 * ((c / 2) / K)))
      ENNReal.ofReal (coldCutSectorFugacityRatio b (.bounded w) T μ j) *
        (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * θ * D) * cutFieldSum B
            (sparseTorusEnvelopeReal b.side r center) X)) ∂canonicalCutLaw B (.bounded w) T) ≤
          ENNReal.ofReal (Real.exp E)) :
    let ψ := coldCoverGaussianProfile b.side center (radiusFactor * r) c t
    let A := Real.exp (radiusFactor + 1 / (4 * ((c / 2) / K))) * ((Fintype.card ι : ℝ) * (6 * r) ^ 3)
    ∀ k ≤ b.particles, canonicalColdCloseKernelCoefficient b (.bounded w) T s h ψ q k ≤
      ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp (θ * M * A + 2 * (θ * M) * (θ * A) + E)) := by
  intro ψ A k hk
  let D := Real.exp (radiusFactor + 1 / (4 * ((c / 2) / K)))
  let B := b.withParticles (b.particles - k)
  let v := Interaction.bounded w
  have hZ : 0 < interactionPartitionFunction b (.bounded w) T := boundedPartitionFunction_pos b w T
  have hD : 0 ≤ D := Real.exp_nonneg _
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hψ : Measurable ψ := measurable_coldCoverGaussianProfile b.side center (radiusFactor * r) c t
  have hψB : ∀ x, ψ x ≤ 1 := coldCoverGaussianProfile_le_one b.side center (radiusFactor * r) hc.le ht.le
  have hMass : (∫⁻ x, ENNReal.ofReal (Real.sqrt (ψ x))) ≤ ENNReal.ofReal A := by
    simp_rw [ψ, sqrt_coldCoverGaussianProfile]
    rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact lintegral_coldCoverGaussian_le b.side center (half_pos hc) hK ht hr htK radiusFactor
  have hFullOne : coldCutSectorFugacityRatio b (.bounded w) T μ b.particles = 1 := by
    have hSelf : b.withParticles b.particles = b := by cases b; rfl
    rw [coldCutSectorFugacityRatio, hSelf, sub_self, mul_zero, zero_div, Real.exp_zero, one_mul, div_self hZ.ne']
  have hCutFull := hCut b.particles le_rfl
  have hFull (n : ℕ) (hn : n = b.particles) :
      (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * θ * D) * cutFieldSum (b.withParticles n)
          (sparseTorusEnvelopeReal b.side r center) X)) ∂canonicalCutLaw (b.withParticles n) v T) ≤
        ENNReal.ofReal (Real.exp E) := by
    subst n
    simpa only [hFullOne, ENNReal.ofReal_one, one_mul] using hCutFull
  have hCutN : (∫⁻ X, ENNReal.ofReal (Real.exp (θ * cutFieldSum b (fun x ↦ Real.sqrt (ψ x)) X))
      ∂canonicalCutLaw b v T) ≤ ENNReal.ofReal (Real.exp E) := by
    refine le_trans ?_ (hFull b.particles rfl)
    exact le_trans (lintegral_mono fun X ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg (fun _ _ ↦ Real.sqrt_nonneg _)))))
      (canonicalCut_coldCoverGaussian_le_sparseEnvelope b v T center hc hK ht hr (by positivity : 0 ≤ 2 * θ)
        htK radiusFactor)
  have hCutA : (ENNReal.ofReal (Real.exp (-T.val⁻¹ * μ * k)) *
      ((ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ * ENNReal.ofReal (interactionPartitionFunction B v T))) *
      (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * θ) * cutFieldSum B (fun x ↦ Real.sqrt (ψ x)) X))
        ∂canonicalCutLaw B v T) ≤ ENNReal.ofReal (Real.exp E) := by
    rw [← ofReal_coldCutSectorFugacityRatio_remove b v T hZ μ hk]
    exact (mul_le_mul' le_rfl (canonicalCut_coldCoverGaussian_le_sparseEnvelope B v T center
      hc hK ht hr (by positivity : 0 ≤ 2 * θ) htK radiusFactor)).trans (hCut _ (Nat.sub_le _ _))
  have hBound := canonicalBoundedColdCloseKernelCoefficient_le_shifted_geometric b w T k hk hs hShort hh hψ hψB μ q
    hθ hθSmall hM hA hCharge hHeat hMass hCutN hCutA
  have hRing₀ : 0 ≤ θ * M * A + 2 * (θ * M) * (θ * A) := by positivity
  rw [max_eq_right (le_add_of_nonneg_left hRing₀)] at hBound
  exact hBound


set_option maxHeartbeats 1800000 in
/-- The same shifted sparse-cut estimates bound the exponential moment of
a physical singleton score through its actual bridge endpoint majorant. -/
theorem lintegral_canonicalBoundedColdArcScore_le_shifted_sparseCover {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : Box) (w : BoundedRepulsion) (T : Temperature) (α : Icc (0 : ℝ) 1) (center : ι → Torus b.side)
    {s h : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹ / 2) (hh : 0 < h)
    {c K t r : ℝ} (hc : 0 < c) (hK : 0 < K) (ht : 0 < t) (hr : 0 < r) (htK : t ≤ K * r ^ 2)
    (radiusFactor μ : ℝ) (q : ℝ≥0∞)
    {θ M E : ℝ} (hθ : 0 ≤ θ) (hθSmall : θ ≤ 1 / 2) (hM : 0 ≤ M)
    (hCharge : ENNReal.ofReal (Real.exp (s * μ)) * q ≤ (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal θ)
    (hHeat : ∀ x y, freeTorusHeatKernel b.side (h + h) x y ≤ ENNReal.ofReal M)
    (hCut : ∀ j ≤ b.particles,
      let B := b.withParticles j
      let D := Real.exp (radiusFactor + 1 / (4 * ((c / 2) / K)))
      ENNReal.ofReal (coldCutSectorFugacityRatio b (.bounded w) T μ j) *
        (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * θ * D) * cutFieldSum B
            (sparseTorusEnvelopeReal b.side r center) X)) ∂canonicalCutLaw B (.bounded w) T) ≤
          ENNReal.ofReal (Real.exp E))
    {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F) (hF₀ : ∀ ω, 0 ≤ F ω) :
    let ψ := coldCoverGaussianProfile b.side center (radiusFactor * r) c t
    let A := Real.exp (radiusFactor + 1 / (4 * ((c / 2) / K))) * ((Fintype.card ι : ℝ) * (6 * r) ^ 3)
    (∀ p, bridgeEndpointKernel (b.withParticles 1) s
      (fun ω ↦ ENNReal.ofReal (Real.exp (F ω) - 1)) p ≤ q * coldSingletonLocalizedHeatTest b h ψ p) →
    (∫⁻ ω, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b F ω))
      ∂(freePathLaw b.particles b.side s).withDensity (canonicalSubperiodArcDensity b (.bounded w) T s)) ≤
        ENNReal.ofReal (Real.exp (θ * M * A + 2 * (θ * M) * (θ * A) + E + Real.log 2)) := by
  intro ψ A hBridge
  have hS : s < T.val⁻¹ := hShort.trans (half_lt_self (inv_pos.mpr T.property))
  have hψ : Measurable ψ := measurable_coldCoverGaussianProfile b.side center (radiusFactor * r) c t
  exact lintegral_canonicalNativeColdArcScore_le_of_closeKernelGeometric b (.bounded w) T α hs hShort hF hF₀
    h hψ q hBridge (θ * M * A + 2 * (θ * M) * (θ * A) + E)
    (canonicalBoundedColdCloseKernelCoefficient_le_shifted_sparseCover b w T center hs hS hh hc hK ht hr htK
      radiusFactor μ q hθ hθSmall hM hCharge hHeat hCut)

end
end BoseEinstein
