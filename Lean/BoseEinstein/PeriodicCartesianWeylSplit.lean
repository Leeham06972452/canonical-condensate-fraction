import BoseEinstein.CartesianSpatialWeylOrbitals
import BoseEinstein.SpatialWeylSplit
import BoseEinstein.CartesianHalfOpenWeyl
import BoseEinstein.PeriodicSelectedHusimiCharacteristic

/-! # Periodic fixed-particle Weyl expectations in spatial split coordinates -/

namespace BoseEinstein

open Function MeasureTheory Set
open scoped ENNReal InnerProductSpace
open private embedBosonicModalSector modalCartesianSector
  from BoseEinstein.CanonicalTerminalModalFock
open private cartesianCutVolume from BoseEinstein.CanonicalTerminalCoherentProjection

noncomputable section

/-- The fixed-number periodic wave in the symmetric Cartesian representation
of the full fundamental domain. -/
abbrev periodicCartesianSectorWave (b : Box) (ψ : BosonicL2 b) :
    cartesianSymmetricFock (cartesianTerminalCube b.side.val) :=
  embedBosonicModalSector b.side b.particles ψ

theorem cartesianModalFockEquiv_periodicCartesianSectorWave (b : Box) (ψ : BosonicL2 b) :
    cartesianModalFockEquiv b.side (periodicCartesianSectorWave b ψ) =
      (periodicOccupationBasis b.side).repr (lp.single 2 b.particles ψ) := by
  classical
  apply lp.ext
  funext p
  rw [cartesianModalFockEquiv_apply, HilbertBasis.repr_apply_apply,
    HilbertBasis.repr_apply_apply, periodicOccupationBasis_apply, lp.inner_single_left]
  congr 1
  rcases p with ⟨n, p⟩
  by_cases hn : n = b.particles
  · subst n
    apply Subtype.ext
    change cartesianTorusSectorEquiv b.side b.particles ((lp.single 2 b.particles
      ((cartesianTorusSectorEquiv b.side b.particles).symm ψ.val)) b.particles) =
      ((lp.single 2 b.particles ψ : PeriodicBosonicFock b.side) b.particles).val
    rw [lp.single_apply_self, LinearIsometryEquiv.apply_symm_apply, lp.single_apply_self]
  · apply Subtype.ext
    change cartesianTorusSectorEquiv b.side n ((lp.single 2 b.particles
      ((cartesianTorusSectorEquiv b.side b.particles).symm ψ.val)) n) =
      ((lp.single 2 b.particles ψ : PeriodicBosonicFock b.side) n).val
    rw [lp.single_apply_ne _ _ _ hn, lp.single_apply_ne _ _ _ hn, map_zero]
    rfl

/-- The position-space Weyl displacement on the large Cartesian cube. -/
abbrev cartesianPositionWeyl (L : SideLength)
    (u : CartesianCutOrbital (cartesianTerminalCube L.val)) :=
  weylDisplacement (cartesianFockExponential (cartesianTerminalCube L.val))
    (inner_cartesianFockExponential _) (cartesianFockExponential_dense L) u

theorem cartesianModalFockEquiv_cartesianPositionWeyl (L : SideLength)
    (z : CartesianCutOrbital (cartesianTerminalCube L.val))
    (x : cartesianSymmetricFock (cartesianTerminalCube L.val)) :
    cartesianModalFockEquiv L (cartesianPositionWeyl L z x) =
      cartesianModalWeyl L z (cartesianModalFockEquiv L x) := by
  let e := cartesianFockExponential (cartesianTerminalCube L.val)
  let U := (cartesianModalFockEquiv L).toLinearIsometry.toContinuousLinearMap
  let V := (cartesianPositionWeyl L z).toLinearIsometry.toContinuousLinearMap
  let W := (cartesianModalWeyl L z).toLinearIsometry.toContinuousLinearMap
  have h : U.comp V = W.comp U := by
    apply ContinuousLinearMap.ext_on (cartesianFockExponential_dense L)
    rintro _ ⟨u, rfl⟩
    change cartesianModalFockEquiv L (cartesianPositionWeyl L z (e u)) =
      cartesianModalWeyl L z (cartesianModalExponential L u)
    rw [cartesianPositionWeyl, cartesianModalWeyl, weylDisplacement_apply_exponential,
      weylDisplacement_apply_exponential, map_smul]
    rfl
  exact DFunLike.congr_fun h x

theorem periodicSectorWeylExpectation_eq_cartesianPosition (b : Box)
    (ψ : BosonicL2 b) (z : CartesianCutOrbital (cartesianTerminalCube b.side.val)) :
    periodicSectorWeylExpectation b ψ z =
      ⟪periodicCartesianSectorWave b ψ, cartesianPositionWeyl b.side z
        (periodicCartesianSectorWave b ψ)⟫_ℂ := by
  rw [periodicSectorWeylExpectation, ← cartesianModalFockEquiv_periodicCartesianSectorWave,
    ← cartesianModalFockEquiv_cartesianPositionWeyl, (cartesianModalFockEquiv b.side).inner_map_map]

variable {J : Type*}

/-- The geometric Fock split into the small half-open cube and its exterior
inside the periodic fundamental domain. -/
def periodicCartesianSpatialColumns (L A : SideLength) (hAL : A.val ≤ L.val)
    (B : HilbertBasis J ℂ (cartesianSymmetricFock
      (cartesianTerminalCube L.val \ cartesianTerminalCube A.val))) :
    cartesianSymmetricFock (cartesianTerminalCube L.val) →ₗᵢ[ℂ]
      lp (fun _ : J ↦ cartesianSymmetricFock (localHalfOpenCube 0 A.val)) 2 :=
  spatialWeylSplitColumns (cartesianOrbitalRestrict (cartesianTerminalCube_subset_of_le hAL))
    (cartesianOrbitalRestrict sdiff_subset)
    (inner_cartesianOrbitalRestrict_add (measurableSet_cartesianTerminalCube A.val)
      (cartesianTerminalCube_subset_of_le hAL))
    (cartesianFockExponential _) (cartesianHalfOpenExponential A) (cartesianFockExponential _)
    (inner_cartesianFockExponential _) (inner_cartesianHalfOpenExponential A)
    (inner_cartesianFockExponential _) (cartesianFockExponential_dense L) B

/-- A physical periodic Weyl expectation of a supported probe equals the sum
of local Weyl expectations in the spatially split columns of its wave. -/
theorem periodicSectorWeylExpectation_eq_spatialColumns (b : Box) (A : SideLength)
    (hAL : A.val < b.side.val / 2)
    (B : HilbertBasis J ℂ (cartesianSymmetricFock
      (cartesianTerminalCube b.side.val \ cartesianTerminalCube A.val)))
    (ψ : BosonicL2 b) (u : CartesianCutOrbital (cartesianTerminalCube A.val))
    {f : (Fin 3 → ℝ) → ℂ}
    (hRep : (u : (Fin 3 → ℝ) → ℂ) =ᵐ[cartesianCutVolume (cartesianTerminalCube A.val)] f)
    (hLoc : Function.support f ⊆ terminalCubeInterior A)
    (hf : Measurable (terminalProbeSpatial f))
    (hf₂ : MeasureTheory.Integrable (fun x ↦ ‖terminalProbeSpatial f x‖ ^ 2)) :
    let h := show A.val ≤ b.side.val by linarith [b.side.property]
    let v := periodicCartesianSpatialColumns b.side A h B (periodicCartesianSectorWave b ψ)
    periodicSectorWeylExpectation b ψ (physicalCartesianWeylProbe b.side hf hf₂) =
      ∑' j, ⟪v j, cartesianHalfOpenWeyl A u (v j)⟫_ℂ := by
  intro h v
  let I := cartesianOrbitalRestrict (cartesianTerminalCube_subset_of_le h)
  let O : CartesianCutOrbital (cartesianTerminalCube b.side.val) →ₗ[ℂ]
      CartesianCutOrbital (cartesianTerminalCube b.side.val \ cartesianTerminalCube A.val) :=
    cartesianOrbitalRestrict sdiff_subset
  let z := physicalCartesianWeylProbe b.side hf hf₂
  have hProbe : I z = u ∧ O z = 0 :=
    physicalCartesianWeylProbe_spatialSplit b.side A hAL u hRep hLoc hf hf₂
  rw [periodicSectorWeylExpectation_eq_cartesianPosition]
  have hW := inner_weyl_eq_tsum_spatialWeylSplitColumns I O
    (inner_cartesianOrbitalRestrict_add (measurableSet_cartesianTerminalCube A.val)
      (cartesianTerminalCube_subset_of_le h))
    (cartesianFockExponential _) (cartesianHalfOpenExponential A) (cartesianFockExponential _)
    (inner_cartesianFockExponential _) (inner_cartesianHalfOpenExponential A)
    (inner_cartesianFockExponential _) (cartesianFockExponential_dense b.side)
    (cartesianHalfOpenExponential_dense A) B z hProbe.2
    (periodicCartesianSectorWave b ψ) (periodicCartesianSectorWave b ψ)
  rw [hProbe.1] at hW
  exact hW

end
end BoseEinstein
