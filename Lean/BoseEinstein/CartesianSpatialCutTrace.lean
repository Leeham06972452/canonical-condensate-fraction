import BoseEinstein.CartesianCutBinomialKernel

/-! # The geometric split yields the exact canonical sharp-cut state -/

namespace BoseEinstein

open MeasureTheory Set Function
open scoped ComplexConjugate ENNReal InnerProductSpace
open private gradedSpatialColumns from BoseEinstein.SpatialWeylSectorColumns
open private sharpCube exteriorCube from BoseEinstein.CartesianCutExponentialBranch
open private purePeriodicWave pureLocalSector pureExteriorSector tsum_hilbertBasis_repr_mul
  from BoseEinstein.CartesianCutBinomialKernel
open private eq_of_inner_weylExponential from BoseEinstein.LocalWeylGaussianAverage
open private embedBosonicModalSector from BoseEinstein.CanonicalTerminalModalFock
open private cartesianCutVolume from BoseEinstein.CanonicalTerminalCoherentProjection

noncomputable section

variable (b : Box) (A : SideLength) (hAL : A.val ≤ b.side.val)
  {J : ℕ → Type*} (E : ∀ p, HilbertBasis (J p) ℂ (CartesianCutSector (exteriorCube b A) p))

private abbrev globalQ := cartesianTerminalCube b.side.val
private abbrev localQ := localHalfOpenCube 0 A.val
private abbrev GlobalFock := cartesianSymmetricFock (globalQ b)
private abbrev LocalFock := cartesianSymmetricFock (localQ A)

private abbrev globalExponent (u : CartesianCutOrbital (globalQ b)) :=
  cartesianFockExponential (globalQ b) u

private abbrev projectedExponent (u : CartesianCutOrbital (globalQ b)) :=
  cartesianSymmetricNumberProjection (globalQ b) b.particles (globalExponent b u)

private def ambientLocalOperator (M : CartesianCutFock (localQ A) →L[ℂ] CartesianCutFock (localQ A)) :
    LocalFock A →L[ℂ] LocalFock A :=
  let T := (cartesianSymmetricFock (localQ A)).subtypeL
  T.adjoint.comp (M.comp T)

private theorem inner_ambientLocalOperator
    (M : CartesianCutFock (localQ A) →L[ℂ] CartesianCutFock (localQ A)) (x y : LocalFock A) :
    ⟪x, ambientLocalOperator A M y⟫_ℂ = ⟪x.val, M y.val⟫_ℂ := by
  unfold ambientLocalOperator
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rfl

private theorem gradedSpatialColumns_pure_val
    (u : CartesianCutOrbital (globalQ b)) (p : ℕ) (j : J p) (hp : p ≤ b.particles) :
    let T := gradedSpatialColumns b.side A hAL E
    (T (projectedExponent b u) ⟨p,j⟩).val =
      (E p).repr (pureExteriorSector b A u p) j • pureLocalSector b A hAL u (b.particles-p) := by
  intro T
  apply lp.ext
  funext k
  have hK := gradedSpatialColumns_exponential_sector b.side A hAL E u b.particles k p j
  change (T (projectedExponent b u) ⟨p,j⟩).val k = _ at hK
  rw [hK, lp.coeFn_smul, Pi.smul_apply]
  by_cases hk : k = b.particles-p
  · subst k
    rw [ite_eq_left (Nat.sub_add_cancel hp).symm, lp.single_apply_self]
  · have hneq : b.particles ≠ k + p := by omega
    rw [ite_eq_right hneq, lp.single_apply_ne _ _ _ hk, smul_zero]

private theorem gradedSpatialColumns_pure_val_zero
    (u : CartesianCutOrbital (globalQ b)) (p : ℕ) (j : J p) (hp : b.particles < p) :
    (gradedSpatialColumns b.side A hAL E (projectedExponent b u) ⟨p,j⟩).val = 0 := by
  apply lp.ext
  funext k
  have hK := gradedSpatialColumns_exponential_sector b.side A hAL E u b.particles k p j
  have hneq : b.particles ≠ k + p := by omega
  simpa only [hneq, ite_false, lp.coeFn_zero, Pi.zero_apply] using hK

private def gradedSplitWaveObservable
    (M : CartesianCutFock (localQ A) →L[ℂ] CartesianCutFock (localQ A)) :
    GlobalFock b →L[ℂ] GlobalFock b :=
  let T := (gradedSpatialColumns b.side A hAL E).toContinuousLinearMap
  let W := ambientLocalOperator A M
  T.adjoint.comp ((hilbertSumEffect (fun _ : Σ p, J p ↦ W) (norm_nonneg W) (fun _ ↦ le_rfl)).comp T)

private theorem inner_gradedSplitWaveObservable
    (M : CartesianCutFock (localQ A) →L[ℂ] CartesianCutFock (localQ A))
    (u v : GlobalFock b) :
    let T := gradedSpatialColumns b.side A hAL E
    ⟪u, gradedSplitWaveObservable b A hAL E M v⟫_ℂ =
      ∑' j, ⟪(T u j).val, M (T v j).val⟫_ℂ := by
  intro T
  rw [gradedSplitWaveObservable, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply, lp.inner_eq_tsum]
  refine tsum_congr fun j ↦ ?_
  exact inner_ambientLocalOperator A M (T u j) (T v j)

private theorem gradedSplitWaveObservable_pureMatrix
    (M : CartesianCutFock (localQ A) →L[ℂ] CartesianCutFock (localQ A))
    (u v : CartesianCutOrbital (globalQ b)) :
    ⟪projectedExponent b u, gradedSplitWaveObservable b A hAL E M (projectedExponent b v)⟫_ℂ =
      ∑ k ∈ Finset.range (b.particles + 1),
        ⟪pureExteriorSector b A u (b.particles-k), pureExteriorSector b A v (b.particles-k)⟫_ℂ *
        ⟪pureLocalSector b A hAL u k, M (pureLocalSector b A hAL v k)⟫_ℂ := by
  let T := gradedSpatialColumns b.side A hAL E
  let W := ambientLocalOperator A M
  let M' := hilbertSumEffect (fun _ : Σ p, J p ↦ W) (norm_nonneg W) (fun _ ↦ le_rfl)
  let F (a : Σ p, J p) := ⟪(T (projectedExponent b u) a).val, M (T (projectedExponent b v) a).val⟫_ℂ
  have hS : Summable F := (lp.hasSum_inner (T (projectedExponent b u)) (M' (T (projectedExponent b v)))).summable.congr
    (fun a ↦ inner_ambientLocalOperator A M _ _)
  rw [inner_gradedSplitWaveObservable]
  change ∑' a, F a = _
  rw [hS.tsum_sigma' (fun p ↦ hS.sigma_factor p), tsum_eq_sum (s := Finset.range (b.particles + 1))]
  · let G (k : ℕ) :=
        ⟪pureExteriorSector b A u (b.particles-k), pureExteriorSector b A v (b.particles-k)⟫_ℂ *
        ⟪pureLocalSector b A hAL u k, M (pureLocalSector b A hAL v k)⟫_ℂ
    change (∑ p ∈ Finset.range (b.particles + 1), ∑' j, F ⟨p,j⟩) = ∑ k ∈ Finset.range (b.particles + 1), G k
    rw [← Finset.sum_range_reflect G (b.particles+1)]
    apply Finset.sum_congr rfl
    intro p hp
    have hle : p ≤ b.particles := by have := Finset.mem_range.mp hp; omega
    have hIdx : b.particles + 1 - 1 - p = b.particles - p := by omega
    rw [hIdx]
    have hTerm (j : J p) : F ⟨p,j⟩ =
        (conj ((E p).repr (pureExteriorSector b A u p) j) * (E p).repr (pureExteriorSector b A v p) j) *
          ⟪pureLocalSector b A hAL u (b.particles-p), M (pureLocalSector b A hAL v (b.particles-p))⟫_ℂ := by
      dsimp only [F, T]
      rw [gradedSpatialColumns_pure_val b A hAL E u p j hle,
        gradedSpatialColumns_pure_val b A hAL E v p j hle, map_smul, inner_smul_left, inner_smul_right]
      ring
    simp_rw [hTerm]
    rw [tsum_hilbertBasis_repr_mul]
    dsimp only [G]
    rw [show b.particles - (b.particles - p) = p by omega]
  · intro p hp
    have hp' : b.particles < p := by
      by_contra h
      apply hp
      exact Finset.mem_range.mpr (by omega)
    have hTerm (j : J p) : F ⟨p,j⟩ = 0 := by
      dsimp only [F, T]
      rw [gradedSpatialColumns_pure_val_zero b A hAL E u p j hp', inner_zero_left]
    simp only [hTerm, tsum_zero]

private def periodicWaveReadout : GlobalFock b →L[ℂ] ConfigurationL2 b :=
  (cartesianTorusSectorEquiv b.side b.particles).toLinearIsometry.toContinuousLinearMap.comp
    ((lp.evalCLM ℂ (CartesianCutSector (globalQ b)) 2 b.particles).comp
      (cartesianSymmetricFock (globalQ b)).subtypeL)

private theorem periodicWaveReadout_sectorWave (ψ : BosonicL2 b) :
    periodicWaveReadout b (periodicCartesianSectorWave b ψ) = ψ.val := by
  classical
  change cartesianTorusSectorEquiv b.side b.particles ((lp.single 2 b.particles
    ((cartesianTorusSectorEquiv b.side b.particles).symm ψ.val)) b.particles) = _
  rw [lp.single_apply_self, LinearIsometryEquiv.apply_symm_apply]

private theorem projection_periodicCartesianSectorWave (ψ : BosonicL2 b) :
    cartesianSymmetricNumberProjection (globalQ b) b.particles (periodicCartesianSectorWave b ψ) =
      periodicCartesianSectorWave b ψ := by
  classical
  apply Subtype.ext
  rw [cartesianSymmetricNumberProjection_val]
  change lp.single 2 b.particles ((lp.single 2 b.particles
    ((cartesianTorusSectorEquiv b.side b.particles).symm ψ.val)) b.particles) = _
  rw [lp.single_apply_self]
  rfl

variable {I K : Finset (Fin b.particles) → Type*} [∀ S, Countable (I S)]
  (BI : ∀ S, HilbertBasis (I S) ℂ (Lp ℂ 2 (cutInsideMeasure b S (localQ A))))
  (BO : ∀ S, HilbertBasis (K S) ℂ (Lp ℂ 2 (cutOutsideMeasure b S (localQ A))))

private def gradedSplitWaveCompressed
    (M : CartesianCutFock (localQ A) →L[ℂ] CartesianCutFock (localQ A)) :
    GlobalFock b →L[ℂ] GlobalFock b :=
  let P := cartesianSymmetricNumberProjection (globalQ b) b.particles
  P.adjoint.comp ((gradedSplitWaveObservable b A hAL E M).comp P)

private def canonicalCutWaveCompressed
    (M : CartesianCutFock (localQ A) →L[ℂ] CartesianCutFock (localQ A)) :
    GlobalFock b →L[ℂ] GlobalFock b :=
  let R := periodicWaveReadout b
  R.adjoint.comp ((cartesianCutWaveObservable b (measurableSet_localHalfOpenCube 0 A.val)
    (localHalfOpenCube_subset_of_le hAL) BI BO M).comp R)

private theorem gradedSplitWaveCompressed_eq_canonicalCutWaveCompressed
    (M : CartesianCutFock (localQ A) →L[ℂ] CartesianCutFock (localQ A)) :
    gradedSplitWaveCompressed b A hAL E M = canonicalCutWaveCompressed b A hAL BI BO M := by
  apply ContinuousLinearMap.ext_on (cartesianFockExponential_dense b.side)
  rintro _ ⟨u, rfl⟩
  apply eq_of_inner_weylExponential _ (cartesianFockExponential_dense b.side)
  intro v
  rw [gradedSplitWaveCompressed, canonicalCutWaveCompressed, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply]
  exact (gradedSplitWaveObservable_pureMatrix b A hAL E M v u).trans
    (cartesianCutWaveObservable_pureMatrix b A hAL BI BO M v u).symm

include BI in
/-- The geometric split of a fixed periodic bosonic wave has exactly the
same reduced local expectation as the physical labelled sharp-cut trace. -/
theorem cartesianCutWaveExpectation_eq_gradedSpatialColumns
    (M : CartesianCutFock (localQ A) →L[ℂ] CartesianCutFock (localQ A)) (ψ : BosonicL2 b) :
    let T := gradedSpatialColumns b.side A hAL E
    let x := periodicCartesianSectorWave b ψ
    cartesianCutWaveExpectation b (measurableSet_localHalfOpenCube 0 A.val)
      (localHalfOpenCube_subset_of_le hAL) BO ψ.val M =
      ∑' j, ⟪(T x j).val, M (T x j).val⟫_ℂ := by
  intro T x
  rw [cartesianCutWaveExpectation_eq_inner_observable b _ _ BI BO]
  have h := congrArg (fun C : GlobalFock b →L[ℂ] GlobalFock b ↦ ⟪x, C x⟫_ℂ)
    (gradedSplitWaveCompressed_eq_canonicalCutWaveCompressed b A hAL E BI BO M)
  change ⟪x, gradedSplitWaveCompressed b A hAL E M x⟫_ℂ =
    ⟪x, canonicalCutWaveCompressed b A hAL BI BO M x⟫_ℂ at h
  rw [gradedSplitWaveCompressed, canonicalCutWaveCompressed, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply] at h
  change ⟪cartesianSymmetricNumberProjection (globalQ b) b.particles (periodicCartesianSectorWave b ψ),
    gradedSplitWaveObservable b A hAL E M
      (cartesianSymmetricNumberProjection (globalQ b) b.particles (periodicCartesianSectorWave b ψ))⟫_ℂ =
    ⟪periodicWaveReadout b (periodicCartesianSectorWave b ψ),
      cartesianCutWaveObservable b (measurableSet_localHalfOpenCube 0 A.val)
        (localHalfOpenCube_subset_of_le hAL) BI BO M
        (periodicWaveReadout b (periodicCartesianSectorWave b ψ))⟫_ℂ at h
  rw [projection_periodicCartesianSectorWave, periodicWaveReadout_sectorWave,
    inner_gradedSplitWaveObservable] at h
  exact h.symm

end
end BoseEinstein
