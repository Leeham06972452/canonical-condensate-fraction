import BoseEinstein.CartesianSpatialCutTrace
import BoseEinstein.CanonicalPhysicalWeylData
import BoseEinstein.CanonicalTerminalNeumannTail

/-! # The actual finite-volume periodic-to-local Weyl restriction identity -/

namespace BoseEinstein

open MeasureTheory Set Function Filter
open scoped ENNReal InnerProductSpace Topology
open private gradedSpatialColumns from BoseEinstein.SpatialWeylSectorColumns
open private cartesianCutVolume from BoseEinstein.CanonicalTerminalCoherentProjection
open private canonicalBoundedForm canonicalBoundedForm_wave from BoseEinstein.CanonicalBoundedTranslationCovariance

noncomputable section

variable (b : Box) (A : SideLength) (hAL : A.val ≤ b.side.val)
  {I J : Finset (Fin b.particles) → Type*} [∀ S, Countable (I S)]
  (BI : ∀ S, HilbertBasis (I S) ℂ (Lp ℂ 2 (cutInsideMeasure b S (localHalfOpenCube 0 A.val))))
  (BO : ∀ S, HilbertBasis (J S) ℂ (Lp ℂ 2 (cutOutsideMeasure b S (localHalfOpenCube 0 A.val))))

include BI in
/-- The periodic displacement supported in the cut has exactly the same
expectation as the half-open Weyl displacement after the labelled sharp cut. -/
theorem periodicSectorWeylExpectation_eq_cartesianCutWaveExpectation
    (ψ : BosonicL2 b) (z : CartesianCutOrbital (cartesianTerminalCube b.side.val))
    (hz : cartesianOrbitalRestrict (show cartesianTerminalCube b.side.val \ cartesianTerminalCube A.val ⊆
      cartesianTerminalCube b.side.val from sdiff_subset) z = 0) :
    let u := cartesianOrbitalRestrict (cartesianTerminalCube_subset_of_le hAL) z
    periodicSectorWeylExpectation b ψ z =
      restrictCartesianSymmetricExpectation _ (cartesianCutWaveExpectation b
        (measurableSet_localHalfOpenCube 0 A.val) (localHalfOpenCube_subset_of_le hAL) BO ψ.val)
        (cartesianHalfOpenWeyl A u).toLinearIsometry.toContinuousLinearMap := by
  intro u
  let Q := localHalfOpenCube 0 A.val
  let W := (cartesianHalfOpenWeyl A u).toLinearIsometry.toContinuousLinearMap
  let T := (cartesianSymmetricFock Q).subtypeL
  let M := T.comp (W.comp T.adjoint)
  have hT (x : cartesianSymmetricFock Q) : T.adjoint (T x) = x := by
    change (cartesianSymmetricFock Q).subtypeL.adjoint x.val = x
    rw [← (cartesianSymmetricFock Q).adjoint_orthogonalProjectionOnto,
      ContinuousLinearMap.adjoint_adjoint, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  choose K E _ using fun p : ℕ ↦ exists_hilbertBasis ℂ
    (CartesianCutSector (cartesianTerminalCube b.side.val \ cartesianTerminalCube A.val) p)
  let v := periodicCartesianSectorWave b ψ
  let C := gradedSpatialColumns b.side A hAL E
  have hSplit := inner_weyl_eq_tsum_spatialWeylSplitColumns
    (cartesianOrbitalRestrict (cartesianTerminalCube_subset_of_le hAL))
    (cartesianOrbitalRestrict (show cartesianTerminalCube b.side.val \ cartesianTerminalCube A.val ⊆
      cartesianTerminalCube b.side.val from sdiff_subset))
    (inner_cartesianOrbitalRestrict_add (measurableSet_cartesianTerminalCube A.val)
      (cartesianTerminalCube_subset_of_le hAL))
    (cartesianFockExponential _) (cartesianHalfOpenExponential A) (fun w ↦ (cartesianFockExponential _ w).val)
    (inner_cartesianFockExponential _) (inner_cartesianHalfOpenExponential A)
    (inner_cartesianFockExponential _) (cartesianFockExponential_dense b.side)
    (cartesianHalfOpenExponential_dense A) (hilbertSumGradedBasis E) z hz v v
  change ⟪v, cartesianPositionWeyl b.side z v⟫_ℂ = ∑' j, ⟪C v j, W (C v j)⟫_ℂ at hSplit
  change periodicSectorWeylExpectation b ψ z =
    cartesianCutWaveExpectation b (measurableSet_localHalfOpenCube 0 A.val)
      (localHalfOpenCube_subset_of_le hAL) BO ψ.val M
  rw [cartesianCutWaveExpectation_eq_gradedSpatialColumns b A hAL E BI BO M ψ,
    periodicSectorWeylExpectation_eq_cartesianPosition]
  refine hSplit.trans (tsum_congr fun j ↦ ?_)
  change ⟪C v j, W (C v j)⟫_ℂ = ⟪T (C v j), M (T (C v j))⟫_ℂ
  have hM (x : cartesianSymmetricFock Q) : M (T x) = T (W x) := by
    dsimp only [M, ContinuousLinearMap.comp_apply]
    rw [hT x]
  rw [hM]
  rfl

include BI in
/-- For a compactly supported Cartesian orbital, the actual periodized probe
and the physical half-open cut use the same local Weyl observable. -/
theorem periodicSectorWeylExpectation_eq_physicalCutWeyl (hSmall : A.val < b.side.val / 2)
    (ψ : BosonicL2 b) (u : CartesianCutOrbital (cartesianTerminalCube A.val))
    {f : (Fin 3 → ℝ) → ℂ}
    (hRep : (u : (Fin 3 → ℝ) → ℂ) =ᵐ[cartesianCutVolume (cartesianTerminalCube A.val)] f)
    (hLoc : Function.support f ⊆ terminalCubeInterior A)
    (hf : Measurable (terminalProbeSpatial f))
    (hf₂ : Integrable (fun x ↦ ‖terminalProbeSpatial f x‖ ^ 2)) :
    periodicSectorWeylExpectation b ψ (physicalCartesianWeylProbe b.side hf hf₂) =
      restrictCartesianSymmetricExpectation _ (cartesianCutWaveExpectation b
        (measurableSet_localHalfOpenCube 0 A.val) (localHalfOpenCube_subset_of_le hAL) BO ψ.val)
        (cartesianHalfOpenWeyl A u).toLinearIsometry.toContinuousLinearMap := by
  have hProbe := physicalCartesianWeylProbe_spatialSplit b.side A hSmall u hRep hLoc hf hf₂
  have hW := periodicSectorWeylExpectation_eq_cartesianCutWaveExpectation b A hAL BI BO ψ
    (physicalCartesianWeylProbe b.side hf hf₂) hProbe.2
  dsimp only at hW
  rw [hProbe.1] at hW
  exact hW

include BI in
private theorem periodicTrialWeylExpectation_eq_spectralCutWeyl (hSmall : A.val < b.side.val / 2)
    {v : Interaction} (s : SectorSpectralTrial b v)
    (u : CartesianCutOrbital (cartesianTerminalCube A.val)) {f : (Fin 3 → ℝ) → ℂ}
    (hRep : (u : (Fin 3 → ℝ) → ℂ) =ᵐ[cartesianCutVolume (cartesianTerminalCube A.val)] f)
    (hLoc : Function.support f ⊆ terminalCubeInterior A)
    (hf : Measurable (terminalProbeSpatial f))
    (hf₂ : Integrable (fun x ↦ ‖terminalProbeSpatial f x‖ ^ 2)) :
    s.periodicWeylExpectation (physicalCartesianWeylProbe b.side hf hf₂) =
      restrictCartesianSymmetricExpectation _ (cartesianCutSpectralExpectation b
        (measurableSet_localHalfOpenCube 0 A.val) (localHalfOpenCube_subset_of_le hAL) BO
        s.weight (fun i ↦ (formEmbedding b v (s.state i)).val))
        (cartesianHalfOpenWeyl A u).toLinearIsometry.toContinuousLinearMap := by
  let Q := localHalfOpenCube 0 A.val
  let W := (cartesianHalfOpenWeyl A u).toLinearIsometry.toContinuousLinearMap
  let eval := (ContinuousLinearMap.apply ℂ ℂ W).comp (restrictCartesianSymmetricExpectation Q)
  let ψ (i : s.Index) := formEmbedding b v (s.state i)
  let G (i : s.Index) := cartesianCutWaveExpectation b
    (measurableSet_localHalfOpenCube 0 A.val) (localHalfOpenCube_subset_of_le hAL) BO (ψ i).val
  have hSum : Summable (fun i ↦ (s.weight i : ℂ) • G i) := by
    refine Summable.of_norm_bounded s.weight_sum.summable (fun i ↦ ?_)
    have hNorm : ‖(ψ i).val‖ = 1 := s.orthonormal_state.norm_eq_one i
    have hB := norm_cartesianCutWaveExpectation_le b (measurableSet_localHalfOpenCube 0 A.val)
      (localHalfOpenCube_subset_of_le hAL) BI BO (ψ i).val
    rw [hNorm, one_pow] at hB
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (s.weight_nonneg i)]
    exact (mul_le_mul_of_nonneg_left hB (s.weight_nonneg i)).trans_eq (mul_one _)
  change (∑' i, (s.weight i : ℂ) * periodicSectorWeylExpectation b (ψ i)
    (physicalCartesianWeylProbe b.side hf hf₂)) = eval (∑' i, (s.weight i : ℂ) • G i)
  rw [eval.map_tsum hSum]
  refine tsum_congr fun i ↦ ?_
  rw [eval.map_smul, smul_eq_mul]
  exact congrArg ((s.weight i : ℂ) * ·)
    (periodicSectorWeylExpectation_eq_physicalCutWeyl b A hAL BI BO hSmall (ψ i) u hRep hLoc hf hf₂)

private theorem canonicalCutSpectralExpectation_eq_physicalTrial
    (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) :
    let s := canonicalPhysicalSectorTrial b v T hZ
    cartesianCutSpectralExpectation b (measurableSet_localHalfOpenCube 0 A.val)
      (localHalfOpenCube_subset_of_le hAL) BO s.weight (fun i ↦ (formEmbedding b v (s.state i)).val) =
      canonicalCartesianCutExpectation b (measurableSet_localHalfOpenCube 0 A.val)
        (localHalfOpenCube_subset_of_le hAL) BO v T := by
  cases v with
  | bounded w =>
    intro s
    unfold canonicalCartesianCutExpectation
    have hWave (i : BoundedEigenIndex b w) :
        formEmbedding b (.bounded w) (canonicalBoundedForm b w i) = boundedEigenbasis b w i :=
      canonicalBoundedForm_wave b w i
    change cartesianCutSpectralExpectation b _ _ BO
      (gibbsEnergyWeight (boundedEigenenergy b w) T)
      (fun i ↦ (formEmbedding b (.bounded w) (canonicalBoundedForm b w i)).val) = _
    simp only [hWave]
    rfl
  | hardSphere a =>
    intro s
    unfold canonicalCartesianCutExpectation
    have hWave (i : HardSphereEigenIndex b a) :
        formEmbedding b (.hardSphere a) (hardSphereEigenform b a i) = hardSphereEigenvector b a i :=
      congrArg Subtype.val (hardSphereFormEmbedding_hardSphereEigenform b a i)
    change cartesianCutSpectralExpectation b _ _ BO
      (gibbsEnergyWeight (hardSphereEigenenergy b a) T)
      (fun i ↦ (formEmbedding b (.hardSphere a) (hardSphereEigenform b a i)).val) = _
    simp only [hWave]
    rfl

include BI in
/-- For either actual canonical Gibbs mixture the Weyl observable of the
supported periodized probe equals the physical local sharp-cut Weyl test. -/
theorem canonicalPhysicalWeylExpectation_eq_cartesianCutWeyl
    (hSmall : A.val < b.side.val / 2) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T)
    (u : CartesianCutOrbital (cartesianTerminalCube A.val)) {f : (Fin 3 → ℝ) → ℂ}
    (hRep : (u : (Fin 3 → ℝ) → ℂ) =ᵐ[cartesianCutVolume (cartesianTerminalCube A.val)] f)
    (hLoc : Function.support f ⊆ terminalCubeInterior A)
    (hf : Measurable (terminalProbeSpatial f))
    (hf₂ : Integrable (fun x ↦ ‖terminalProbeSpatial f x‖ ^ 2)) :
    (canonicalPhysicalSectorTrial b v T hZ).periodicWeylExpectation (physicalCartesianWeylProbe b.side hf hf₂) =
      restrictCartesianSymmetricExpectation _ (canonicalCartesianCutExpectation b
        (measurableSet_localHalfOpenCube 0 A.val) (localHalfOpenCube_subset_of_le hAL) BO v T)
        (cartesianHalfOpenWeyl A u).toLinearIsometry.toContinuousLinearMap := by
  have h := periodicTrialWeylExpectation_eq_spectralCutWeyl b A hAL BI BO hSmall
    (canonicalPhysicalSectorTrial b v T hZ) u hRep hLoc hf hf₂
  rw [canonicalCutSpectralExpectation_eq_physicalTrial b A hAL BO v T hZ] at h
  exact h

omit [∀ S, Countable (I S)] in
/-- A thermodynamic periodic Weyl limit for a supported probe is the limit
of the identical local canonical observable. -/
theorem tendsto_cartesianCutWeyl_of_periodic {ι : Type*} {l : Filter ι} (L : SideLength)
    (b : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (hSub : ∀ i, localHalfOpenCube 0 L.val ⊆ localHalfOpenCube 0 (b i).side.val)
    {K : (i : ι) → Finset (Fin (b i).particles) → Type*}
    (B : ∀ i S, HilbertBasis (K i S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b i) S (localHalfOpenCube 0 L.val))))
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) (v i) (T i))
    (hL : Tendsto (fun i ↦ (b i).side.val) l atTop)
    (u : CartesianCutOrbital (cartesianTerminalCube L.val)) {f : (Fin 3 → ℝ) → ℂ}
    (hRep : (u : (Fin 3 → ℝ) → ℂ) =ᵐ[cartesianCutVolume (cartesianTerminalCube L.val)] f)
    (hLoc : Function.support f ⊆ terminalCubeInterior L)
    (hf : Measurable (terminalProbeSpatial f))
    (hf₂ : Integrable (fun x ↦ ‖terminalProbeSpatial f x‖ ^ 2)) {z : ℂ}
    (h : Tendsto (fun i ↦ (canonicalPhysicalSectorTrial (b i) (v i) (T i) (hZ i)).periodicWeylExpectation
      (physicalCartesianWeylProbe (b i).side hf hf₂)) l (𝓝 z)) :
    Tendsto (fun i ↦ restrictCartesianSymmetricExpectation _ (canonicalCartesianCutExpectation (b i)
      (measurableSet_localHalfOpenCube 0 L.val) (hSub i) (B i) (v i) (T i))
      (cartesianHalfOpenWeyl L u).toLinearIsometry.toContinuousLinearMap) l (𝓝 z) := by
  refine h.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop (2 * L.val))] with i hi
  have hSmall : L.val < (b i).side.val / 2 := by linarith
  have hLe : L.val ≤ (b i).side.val := by linarith [(b i).side.property]
  exact canonicalPhysicalWeylExpectation_eq_cartesianCutWeyl (b i) L hLe
    (fun S ↦ physicalCutNeumannBasis (b i) S 0 L.property) (B i) hSmall (v i) (T i) (hZ i)
    u hRep hLoc hf hf₂

end
end BoseEinstein
