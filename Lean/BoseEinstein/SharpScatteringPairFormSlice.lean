import BoseEinstein.SharpLocalScattering
import BoseEinstein.SharpScatteringPairForm
import BoseEinstein.SharpScatteringPairFormGeometry

/-!
# Euclidean derivatives of the torus scattering slices
-/

namespace BoseEinstein

open Function MeasureTheory Metric
open scoped Classical ContDiff

noncomputable section

/-- The lifted one-position wave centered at a bath particle. -/
def torusScatteringSlice (L : SideLength) {n : ℕ} (i : Fin (n + 1))
    (Y : Fin n → Torus L) (z : Torus L) (ψ : Configuration (localTorusSliceBox L n) → ℂ)
    (x : Position) : ℂ :=
  ψ (i.insertNth (torusProjectLocalPosition L z x) Y)

private theorem torusProjectLocalPosition_eq_positionProject (L : SideLength) (z : Torus L)
    (x : Position) :
    torusProjectLocalPosition L z x =
      localTorusPositionProject L (WithLp.ofLp x + localTorusPositionLift L z) := by
  rw [localTorusPositionProject_add, localTorusPositionProject_lift]
  rfl

private def scatteringEuclideanCoordinates : Position →L[ℝ] (Fin 3 → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap

theorem contDiff_torusScatteringSlice (L : SideLength) {n : ℕ} (i : Fin (n + 1))
    (Y : Fin n → Torus L) (z : Torus L) (ψ : Configuration (localTorusSliceBox L n) → ℂ)
    (hψ : ContDiff ℝ ∞ (fun Z : LiftedConfiguration (localTorusSliceBox L n) ↦
      ψ (projectConfiguration (localTorusSliceBox L n) Z))) :
    ContDiff ℝ ∞ (torusScatteringSlice L i Y z ψ) := by
  change ContDiff ℝ ∞ (fun x : Position ↦ ψ (i.insertNth (torusProjectLocalPosition L z x) Y))
  simp_rw [torusProjectLocalPosition_eq_positionProject]
  exact (contDiff_configuration_insertPosition L i Y ψ hψ).comp
    (scatteringEuclideanCoordinates.contDiff.add contDiff_const)

private theorem iteratedFDeriv_torusScatteringSlice (L : SideLength) {n : ℕ} (i : Fin (n + 1))
    (Y : Fin n → Torus L) (z : Torus L) (ψ : Configuration (localTorusSliceBox L n) → ℂ)
    (hψ : ContDiff ℝ ∞ (fun Z : LiftedConfiguration (localTorusSliceBox L n) ↦
      ψ (projectConfiguration (localTorusSliceBox L n) Z))) (m : ℕ) (x : Position) :
    iteratedFDeriv ℝ m (torusScatteringSlice L i Y z ψ) x =
      (configurationPositionIteratedDerivative (localTorusSliceBox L n) i m ψ
        (i.insertNth (torusProjectLocalPosition L z x) Y)).compContinuousLinearMap
        (fun _ ↦ scatteringEuclideanCoordinates) := by
  let φ := fun y : Fin 3 → ℝ ↦ ψ (i.insertNth (localTorusPositionProject L y) Y)
  let a := localTorusPositionLift L z
  let φ' := fun y : Fin 3 → ℝ ↦ φ (y + a)
  have hEq : torusScatteringSlice L i Y z ψ = φ' ∘ scatteringEuclideanCoordinates := by
    funext y
    exact congrArg (fun t ↦ ψ (i.insertNth t Y)) (torusProjectLocalPosition_eq_positionProject L z y)
  have hφ : ContDiff ℝ ∞ φ := contDiff_configuration_insertPosition L i Y ψ hψ
  have hφ' : ContDiff ℝ ∞ φ' := hφ.comp (contDiff_id.add contDiff_const)
  rw [hEq, scatteringEuclideanCoordinates.iteratedFDeriv_comp_right hφ' x (by simp)]
  congr 1
  change iteratedFDeriv ℝ m (fun y ↦ φ (y + a)) (scatteringEuclideanCoordinates x) = _
  rw [iteratedFDeriv_comp_add_right, torusProjectLocalPosition_eq_positionProject,
    ← iteratedFDeriv_configuration_insertPosition]
  rfl

/-- The Euclidean derivative norms on centered scattering balls are
controlled by the Cartesian derivatives on the torus. -/
theorem norm_iteratedFDeriv_torusScatteringSlice_le (L : SideLength) {n : ℕ} (i : Fin (n + 1))
    (Y : Fin n → Torus L) (z : Torus L) (ψ : Configuration (localTorusSliceBox L n) → ℂ)
    (hψ : ContDiff ℝ ∞ (fun Z : LiftedConfiguration (localTorusSliceBox L n) ↦
      ψ (projectConfiguration (localTorusSliceBox L n) Z))) (m : ℕ) (x : Position) :
    ‖iteratedFDeriv ℝ m (torusScatteringSlice L i Y z ψ) x‖ ≤
      ‖configurationPositionIteratedDerivative (localTorusSliceBox L n) i m ψ
        (i.insertNth (torusProjectLocalPosition L z x) Y)‖ := by
  have hE : ‖scatteringEuclideanCoordinates‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun j ↦ PiLp.norm_apply_le v j)
  rw [iteratedFDeriv_torusScatteringSlice L i Y z ψ hψ]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hE)

/-- Passing to Euclidean coordinates keeps the exact Cartesian derivative
of the wave in the distinguished position. -/
theorem fderiv_torusScatteringSlice_basis (L : SideLength) {n : ℕ} (i : Fin (n + 1))
    (Y : Fin n → Torus L) (z : Torus L) (ψ : Configuration (localTorusSliceBox L n) → ℂ)
    (hψ : ContDiff ℝ ∞ (fun Z : LiftedConfiguration (localTorusSliceBox L n) ↦
      ψ (projectConfiguration (localTorusSliceBox L n) Z))) (x : Position) (d : Fin 3) :
    fderiv ℝ (torusScatteringSlice L i Y z ψ) x (EuclideanSpace.basisFun (Fin 3) ℝ d) =
      scatteringCartesianDerivative (localTorusSliceBox L n) i d ψ
        (i.insertNth (torusProjectLocalPosition L z x) Y) := by
  let u : Fin 1 → Position := fun _ ↦ EuclideanSpace.basisFun (Fin 3) ℝ d
  have hEd : scatteringEuclideanCoordinates (EuclideanSpace.basisFun (Fin 3) ℝ d) =
      Pi.single d (1 : ℝ) := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  change fderiv ℝ (torusScatteringSlice L i Y z ψ) x (u 0) = _
  rw [← iteratedFDeriv_one_apply, iteratedFDeriv_torusScatteringSlice L i Y z ψ hψ]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, u, hEd, scatteringCartesianDerivative]

/-- The cutoff splits the wave in its distinguished position, with `P`
itself included in the low-momentum part. -/
theorem torusScatteringSlice_fourier_split (L : SideLength) {n : ℕ} (i : Fin (n + 1))
    (Y : Fin n → Torus L) (z : Torus L) (P : ℝ)
    (S : Finset (ModeAssignment (n + 1))) (c : ModeAssignment (n + 1) → ℂ) (x : Position) :
    let b := localTorusSliceBox L n
    torusScatteringSlice L i Y z (configurationFourierPolynomial b S c) x =
      torusScatteringSlice L i Y z
        (filteredPositionFourierPolynomial b S c (fun k ↦ P < momentumNorm L k) i) x +
      torusScatteringSlice L i Y z
        (filteredPositionFourierPolynomial b S c (fun k ↦ momentumNorm L k ≤ P) i) x := by
  let b := localTorusSliceBox L n
  simpa only [torusScatteringSlice, localTorusSliceBox, not_lt] using
    configurationFourierPolynomial_filter_add b S c (fun k ↦ P < momentumNorm L k) i
      (i.insertNth (torusProjectLocalPosition L z x) Y)

/-- Freezing the low wave at the partner leaves precisely the high-mode
Cartesian derivative in every position direction. -/
theorem fderiv_torusScatteringSlice_frozenFourier_basis (L : SideLength) {n : ℕ}
    (i : Fin (n + 1)) (Y : Fin n → Torus L) (z : Torus L) (P : ℝ)
    (S : Finset (ModeAssignment (n + 1))) (c : ModeAssignment (n + 1) → ℂ)
    (x : Position) (d : Fin 3) :
    let b := localTorusSliceBox L n
    let H := filteredPositionFourierPolynomial b S c (fun k ↦ P < momentumNorm L k) i
    let F := filteredPositionFourierPolynomial b S c (fun k ↦ momentumNorm L k ≤ P) i
    fderiv ℝ (fun p ↦ torusScatteringSlice L i Y z H p + torusScatteringSlice L i Y z F 0)
      x (EuclideanSpace.basisFun (Fin 3) ℝ d) =
      scatteringCartesianDerivative b i d H (i.insertNth (torusProjectLocalPosition L z x) Y) := by
  dsimp only
  rw [fderiv_add_const]
  exact fderiv_torusScatteringSlice_basis L i Y z _
    (contDiff_configurationFourierPolynomial_lift _ S _) x d

/-- The kinetic integrals in the Euclidean scattering balls can all be
charged to the distinguished-position derivative on the torus. -/
theorem sum_scatteringTorusSlice_ball_kinetic_le (L : SideLength) {n : ℕ}
    (i : Fin (n + 1)) (Y : Fin n → Torus L) (s : Finset (Fin n)) {l : ℝ} (hl : l ≤ L.val / 2)
    (H : Configuration (localTorusSliceBox L n) → ℂ)
    (hH : ContDiff ℝ ∞ (fun Z : LiftedConfiguration (localTorusSliceBox L n) ↦
      H (projectConfiguration (localTorusSliceBox L n) Z)))
    (hK : Integrable (fun x : Torus L ↦ rescaledKineticCoefficient * ∑ d,
      ‖scatteringCartesianDerivative (localTorusSliceBox L n) i d H (i.insertNth x Y)‖ ^ 2)) :
    (∑ j ∈ isolatedTorusScatteringPartners L s Y l,
      ∫ x in ball (0 : Position) l, localScatteringKineticDensity (torusScatteringSlice L i Y (Y j) H) x) ≤
      ∫ x : Torus L, rescaledKineticCoefficient * ∑ d,
        ‖scatteringCartesianDerivative (localTorusSliceBox L n) i d H (i.insertNth x Y)‖ ^ 2 := by
  let K (x : Torus L) := rescaledKineticCoefficient * ∑ d,
    ‖scatteringCartesianDerivative (localTorusSliceBox L n) i d H (i.insertNth x Y)‖ ^ 2
  have hK₀ (x : Torus L) : 0 ≤ K x := mul_nonneg rescaledKineticCoefficient_pos.le
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hLocal (j : Fin n) :
      (∫ x in ball (0 : Position) l, localScatteringKineticDensity (torusScatteringSlice L i Y (Y j) H) x) =
        ∫ x in scatteringTorusBall L (Y j) l, K x := by
    have hp := measurePreserving_torusProjectLocalPosition_scatteringBall L (Y j) hl
    have hK' : AEStronglyMeasurable K (volume.restrict (scatteringTorusBall L (Y j) l)) :=
      hK.integrableOn.aestronglyMeasurable
    simp only [localScatteringKineticDensity, fderiv_torusScatteringSlice_basis L i Y (Y j) H hH]
    change (∫ x in ball (0 : Position) l, K (torusProjectLocalPosition L (Y j) x)) = _
    rw [← hp.map_eq] at hK' ⊢
    exact (integral_map hp.measurable.aemeasurable hK').symm
  simp_rw [hLocal]
  exact sum_setIntegral_scatteringTorusBall_le L s Y l hK hK₀

end
end BoseEinstein
