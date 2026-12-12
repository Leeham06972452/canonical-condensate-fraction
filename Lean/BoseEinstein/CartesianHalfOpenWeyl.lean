import BoseEinstein.CartesianFockExponential
import BoseEinstein.CanonicalTerminalNeumannOccupationLimit

/-!
# Physical Weyl displacements on the half-open Cartesian cut
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal InnerProductSpace
open private cartesianCutVolume from BoseEinstein.CanonicalTerminalCoherentProjection
open private cartesianCutRelabel from BoseEinstein.CanonicalTerminalSymmetricCut
open private localHalfOpenCube_ae_eq_terminalCube from BoseEinstein.CanonicalTerminalNeumannOccupationLimit
open private eq_of_inner_weylExponential from BoseEinstein.LocalWeylGaussianAverage

noncomputable section

private abbrev measuredCartesianSector (μ : Measure (Fin 3 → ℝ)) (n : ℕ) : Type :=
  Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ μ)

private abbrev measuredCartesianFock (μ : Measure (Fin 3 → ℝ)) : Type := lp (measuredCartesianSector μ) 2

private def measuredCartesianRelabel (μ : Measure (Fin 3 → ℝ)) [SigmaFinite μ] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    measuredCartesianSector μ n →ₗᵢ[ℂ] measuredCartesianSector μ n :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm)

private def measuredCartesianSymmetricFock (μ : Measure (Fin 3 → ℝ)) [SigmaFinite μ] :
    Submodule ℂ (measuredCartesianFock μ) :=
  ⨅ n : ℕ, ⨅ σ : Equiv.Perm (Fin n),
    (((measuredCartesianRelabel μ n σ).toContinuousLinearMap - ContinuousLinearMap.id ℂ _).comp
      (lp.evalCLM ℂ (measuredCartesianSector μ) 2 n)).ker

private theorem exists_measuredCartesianSymmetricCongr {μ ν : Measure (Fin 3 → ℝ)}
    [SigmaFinite μ] [SigmaFinite ν] (h : μ = ν) :
    ∃ E : measuredCartesianSymmetricFock μ ≃ₗᵢ[ℂ] measuredCartesianSymmetricFock ν,
      (∀ (u : measuredCartesianSymmetricFock μ) (n : ℕ),
        (E u).val n =ᵐ[Measure.pi fun _ : Fin n ↦ ν] u.val n) ∧
      (∀ (u : measuredCartesianSymmetricFock ν) (n : ℕ),
        (E.symm u).val n =ᵐ[Measure.pi fun _ : Fin n ↦ μ] u.val n) := by
  subst ν
  refine ⟨LinearIsometryEquiv.refl ℂ _, ?_, ?_⟩ <;> exact fun _ _ ↦ Filter.EventuallyEq.rfl

/-- The strict restriction used by the canonical sharp cut and the
terminal cube agree in the physical one-particle measure. -/
theorem cartesianCutVolume_halfOpen_eq_terminal (l : ℝ) :
    cartesianCutVolume (localHalfOpenCube 0 l) = cartesianCutVolume (cartesianTerminalCube l) :=
  Measure.restrict_congr_set (localHalfOpenCube_ae_eq_terminalCube l)

private theorem exists_cartesianHalfOpenSymmetricEquiv (l : ℝ) :
    ∃ E : cartesianSymmetricFock (localHalfOpenCube 0 l) ≃ₗᵢ[ℂ]
          cartesianSymmetricFock (cartesianTerminalCube l),
      (∀ (u : cartesianSymmetricFock (localHalfOpenCube 0 l)) (n : ℕ),
        (E u).val n =ᵐ[Measure.pi fun _ : Fin n ↦ cartesianCutVolume (cartesianTerminalCube l)] u.val n) ∧
      (∀ (u : cartesianSymmetricFock (cartesianTerminalCube l)) (n : ℕ),
        (E.symm u).val n =ᵐ[Measure.pi fun _ : Fin n ↦ cartesianCutVolume (localHalfOpenCube 0 l)] u.val n) :=
  exists_measuredCartesianSymmetricCongr (cartesianCutVolume_halfOpen_eq_terminal l)

/-- The exact symmetric Fock identification across the two null boundary
conventions, on the same Cartesian coordinates in every sector. -/
def cartesianHalfOpenSymmetricEquiv (l : ℝ) :
    cartesianSymmetricFock (localHalfOpenCube 0 l) ≃ₗᵢ[ℂ] cartesianSymmetricFock (cartesianTerminalCube l) :=
  Classical.choose (exists_cartesianHalfOpenSymmetricEquiv l)

/-- The boundary isometry leaves every sector wave unchanged almost everywhere
in the original Cartesian coordinates. -/
theorem cartesianHalfOpenSymmetricEquiv_apply_sector_ae (l : ℝ)
    (u : cartesianSymmetricFock (localHalfOpenCube 0 l)) (n : ℕ) :
    (cartesianHalfOpenSymmetricEquiv l u).val n =ᵐ[
      Measure.pi fun _ : Fin n ↦ cartesianCutVolume (cartesianTerminalCube l)] u.val n :=
  (Classical.choose_spec (exists_cartesianHalfOpenSymmetricEquiv l)).1 u n

/-- The inverse boundary isometry also preserves every sector wave in the
original Cartesian coordinates. -/
theorem cartesianHalfOpenSymmetricEquiv_symm_apply_sector_ae (l : ℝ)
    (u : cartesianSymmetricFock (cartesianTerminalCube l)) (n : ℕ) :
    ((cartesianHalfOpenSymmetricEquiv l).symm u).val n =ᵐ[
      Measure.pi fun _ : Fin n ↦ cartesianCutVolume (localHalfOpenCube 0 l)] u.val n :=
  (Classical.choose_spec (exists_cartesianHalfOpenSymmetricEquiv l)).2 u n

/-- Physical exponential vectors pulled back to the canonical half-open cut. -/
abbrev cartesianHalfOpenExponential (L : SideLength) (u : CartesianCutOrbital (cartesianTerminalCube L.val)) :
    cartesianSymmetricFock (localHalfOpenCube 0 L.val) :=
  (cartesianHalfOpenSymmetricEquiv L.val).symm (cartesianFockExponential _ u)

private theorem inner_equiv_pullback {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (U : F ≃ₗᵢ[ℂ] G) (e : E → G) (gram : ∀ x y, ⟪e x, e y⟫_ℂ = Complex.exp ⟪x, y⟫_ℂ) (x y : E) :
    ⟪U.symm (e x), U.symm (e y)⟫_ℂ = Complex.exp ⟪x, y⟫_ℂ :=
  (U.symm.inner_map_map _ _).trans (gram x y)

private theorem dense_span_equiv_pullback {E F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (U : F ≃ₗᵢ[ℂ] G) (e : E → G) (h : Dense (Submodule.span ℂ (range e) : Set G)) :
    Dense (Submodule.span ℂ (range (fun x ↦ U.symm (e x))) : Set F) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure]
  have hOrtho : (Submodule.span ℂ (range (fun x ↦ U.symm (e x))))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    apply U.injective
    rw [map_zero]
    apply eq_of_inner_weylExponential _ h
    intro x
    rw [inner_zero_right, ← U.apply_symm_apply (e x), U.inner_map_map]
    exact (Submodule.mem_orthogonal _ _).mp hv _ (Submodule.subset_span (mem_range_self x))
  rw [hOrtho, Submodule.bot_orthogonal_eq_top]

theorem inner_cartesianHalfOpenExponential (L : SideLength) (u v : CartesianCutOrbital (cartesianTerminalCube L.val)) :
    ⟪cartesianHalfOpenExponential L u, cartesianHalfOpenExponential L v⟫_ℂ = Complex.exp ⟪u, v⟫_ℂ :=
  inner_equiv_pullback (cartesianHalfOpenSymmetricEquiv L.val) _
    (inner_cartesianFockExponential _) u v

theorem cartesianHalfOpenExponential_dense (L : SideLength) :
    Dense (Submodule.span ℂ (range (cartesianHalfOpenExponential L)) :
      Set (cartesianSymmetricFock (localHalfOpenCube 0 L.val))) :=
  dense_span_equiv_pullback (cartesianHalfOpenSymmetricEquiv L.val) _ (cartesianFockExponential_dense L)

/-- The Weyl operator on the physical symmetric half-open sharp-cut Fock. -/
def cartesianHalfOpenWeyl (L : SideLength) (u : CartesianCutOrbital (cartesianTerminalCube L.val)) :
    cartesianSymmetricFock (localHalfOpenCube 0 L.val) ≃ₗᵢ[ℂ] cartesianSymmetricFock (localHalfOpenCube 0 L.val) :=
  weylDisplacement (cartesianHalfOpenExponential L) (inner_cartesianHalfOpenExponential L)
    (cartesianHalfOpenExponential_dense L) u

/-- The physical half-open Weyl tests separate the actual sharp-cut
symmetric normal expectations on the ambient Cartesian Fock. -/
theorem cartesianHalfOpen_normalExpectation_ext_of_weyl (L : SideLength)
    (η ξ : LocalExpectation (CartesianCutFock (localHalfOpenCube 0 L.val)))
    (hη : η ∈ cartesianSymmetricNormalExpectations _) (hξ : ξ ∈ cartesianSymmetricNormalExpectations _)
    (hW : ∀ u, restrictCartesianSymmetricExpectation _ η
      (cartesianHalfOpenWeyl L u).toLinearIsometry.toContinuousLinearMap =
      restrictCartesianSymmetricExpectation _ ξ (cartesianHalfOpenWeyl L u).toLinearIsometry.toContinuousLinearMap) :
    η = ξ := by
  let Q := localHalfOpenCube 0 L.val
  have hEq : restrictCartesianSymmetricExpectation Q η = restrictCartesianSymmetricExpectation Q ξ :=
    localNormalExpectation_ext_of_weyl (cartesianHalfOpenExponential L) (inner_cartesianHalfOpenExponential L)
      (cartesianHalfOpenExponential_dense L) _ _
      (restrictCartesianSymmetricExpectation_mem_traceClassSubspace _ _
        (cartesianSymmetricNormalExpectations_le_traceClassSubspace _ hη))
      (restrictCartesianSymmetricExpectation_mem_traceClassSubspace _ _
        (cartesianSymmetricNormalExpectations_le_traceClassSubspace _ hξ)) hW
  rw [← lift_restrictCartesianSymmetricExpectation _ η hη, hEq,
    lift_restrictCartesianSymmetricExpectation _ ξ hξ]

end
end BoseEinstein





