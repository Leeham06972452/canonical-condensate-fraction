import BoseEinstein.CartesianHalfOpenWeyl
import BoseEinstein.CanonicalTerminalNeumannEventuallyCompact
import BoseEinstein.LocalEquilibriumOrbitalMeasurability
import Mathlib.Analysis.Convex.Integral

/-! # Coherent-state limits of the physical symmetric sharp-cut states -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology
open private tendsto_localExpectation_of_compact_tests from BoseEinstein.CanonicalTerminalOccupationProjection
open private vectorExpectation_mem_cartesianSymmetricNormalExpectations from BoseEinstein.CanonicalTerminalSymmetricCut
open private cartesianCutVolume memLp_cartesianCoherentAmplitude from BoseEinstein.CanonicalTerminalCoherentProjection

noncomputable section

set_option maxHeartbeats 1000000

private abbrev halfOpenCut (L : SideLength) := localHalfOpenCube 0 L.val

private abbrev halfOpenOrbital (L : SideLength) :=
  CartesianCutOrbital (cartesianTerminalCube L.val)

private def halfOpenCoherentVector (L : SideLength) (u : halfOpenOrbital L) :
    cartesianSymmetricFock (halfOpenCut L) :=
  weylCoherentVector (cartesianHalfOpenExponential L) u

private theorem norm_halfOpenCoherentVector (L : SideLength) (u : halfOpenOrbital L) :
    ‖halfOpenCoherentVector L u‖ = 1 := by
  have h := inner_weylCoherentVector_self (cartesianHalfOpenExponential L)
    (inner_cartesianHalfOpenExponential L) u
  rw [inner_self_eq_norm_sq_to_K] at h
  change (‖halfOpenCoherentVector L u‖ : ℂ) ^ 2 = 1 at h
  have hre : ‖halfOpenCoherentVector L u‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg (halfOpenCoherentVector L u)]

private theorem continuous_halfOpenCoherentVector (L : SideLength) :
    Continuous (halfOpenCoherentVector L) := by
  unfold halfOpenCoherentVector weylCoherentVector
  have hc : Continuous (fun u : halfOpenOrbital L ↦ Complex.exp (-⟪u, u⟫_ℂ / 2)) := by
    fun_prop
  exact hc.smul (continuous_weylExponential _ (inner_cartesianHalfOpenExponential L))

private def halfOpenCoherentExpectation (L : SideLength) (u : halfOpenOrbital L) :
    LocalExpectation (CartesianCutFock (halfOpenCut L)) :=
  vectorExpectation ((halfOpenCoherentVector L u : cartesianSymmetricFock (halfOpenCut L)) :
    CartesianCutFock (halfOpenCut L))

private theorem continuous_halfOpenCoherentExpectation (L : SideLength) :
    Continuous (halfOpenCoherentExpectation L) :=
  continuous_vectorExpectation.comp (continuous_subtype_val.comp (continuous_halfOpenCoherentVector L))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Bochner average of the coherent states carried by the symmetric sectors of
the physical half-open Cartesian cut. -/
def halfOpenCoherentMixture (L : SideLength) (μ : Measure Ω) (φ : Ω → halfOpenOrbital L) :
    LocalExpectation (CartesianCutFock (halfOpenCut L)) :=
  ∫ x, halfOpenCoherentExpectation L (φ x) ∂μ

private theorem integrable_halfOpenCoherentExpectation (L : SideLength)
    (μ : Measure Ω) [IsFiniteMeasure μ] {φ : Ω → halfOpenOrbital L}
    (hφ : AEStronglyMeasurable φ μ) :
    Integrable (fun x ↦ halfOpenCoherentExpectation L (φ x)) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    ((continuous_halfOpenCoherentExpectation L).comp_aestronglyMeasurable hφ) (.of_forall fun x ↦ ?_)
  exact (norm_vectorExpectation_le _).trans
    (by change ‖halfOpenCoherentVector L (φ x)‖ ^ 2 ≤ 1; rw [norm_halfOpenCoherentVector, one_pow])

/-- An averaged coherent state remains normal and supported on the symmetric
Fock space, even for an amplitude law with unbounded support. -/
theorem halfOpenCoherentMixture_mem_symmetricNormal (L : SideLength)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {φ : Ω → halfOpenOrbital L}
    (hφ : AEStronglyMeasurable φ μ) :
    halfOpenCoherentMixture L μ φ ∈ cartesianSymmetricNormalExpectations (halfOpenCut L) := by
  let S := cartesianSymmetricNormalExpectations (halfOpenCut L)
  change (∫ x, halfOpenCoherentExpectation L (φ x) ∂μ) ∈ (S : Set _)
  refine (S.restrictScalars ℝ).convex.integral_mem
    (Submodule.isClosed_topologicalClosure _) (.of_forall fun x ↦ ?_)
    (integrable_halfOpenCoherentExpectation L μ hφ)
  exact vectorExpectation_mem_cartesianSymmetricNormalExpectations (halfOpenCut L)
    (halfOpenCoherentVector L (φ x)).val (halfOpenCoherentVector L (φ x)).property

private def halfOpenWeylObservable (L : SideLength) (z : halfOpenOrbital L) :
    CartesianCutFock (halfOpenCut L) →L[ℂ] CartesianCutFock (halfOpenCut L) :=
  compressLocalObservable (cartesianSymmetricFock (halfOpenCut L)).subtypeL
    (cartesianHalfOpenWeyl L z).toLinearIsometry.toContinuousLinearMap

private theorem halfOpenCoherentExpectation_weyl (L : SideLength)
    (z u : halfOpenOrbital L) :
    halfOpenCoherentExpectation L u (halfOpenWeylObservable L z) =
      Complex.exp (-⟪z, z⟫_ℂ / 2 + (⟪u, z⟫_ℂ - ⟪z, u⟫_ℂ)) := by
  let S := cartesianSymmetricFock (halfOpenCut L)
  let w := halfOpenCoherentVector L u
  let W := (cartesianHalfOpenWeyl L z).toLinearIsometry.toContinuousLinearMap
  change vectorExpectation (w : CartesianCutFock (halfOpenCut L))
    (compressLocalObservable S.subtypeL W) = _
  have hAdj : S.subtypeL.adjoint (w : CartesianCutFock (halfOpenCut L)) = w := by
    rw [← S.adjoint_orthogonalProjectionOnto, ContinuousLinearMap.adjoint_adjoint]
    apply Subtype.ext
    exact S.starProjection_eq_self_iff.mpr w.property
  change liftLocalExpectation S.subtypeL (vectorExpectation (w : CartesianCutFock (halfOpenCut L))) W = _
  rw [liftLocalExpectation_vector, hAdj, vectorExpectation_apply]
  exact inner_weylDisplacement_coherent _ (inner_cartesianHalfOpenExponential L)
    (cartesianHalfOpenExponential_dense L) z u

/-- The coherent mixture has the classical amplitude characteristic function
times the local Weyl vacuum factor. -/
theorem halfOpenCoherentMixture_weyl (L : SideLength)
    (μ : Measure Ω) [IsFiniteMeasure μ] {φ : Ω → halfOpenOrbital L}
    (hφ : AEStronglyMeasurable φ μ) (z : halfOpenOrbital L) :
    restrictCartesianSymmetricExpectation _ (halfOpenCoherentMixture L μ φ)
      (cartesianHalfOpenWeyl L z).toLinearIsometry.toContinuousLinearMap =
      Complex.exp (-⟪z, z⟫_ℂ / 2) *
        ∫ x, Complex.exp (⟪φ x, z⟫_ℂ - ⟪z, φ x⟫_ℂ) ∂μ := by
  let eval : LocalExpectation (CartesianCutFock (halfOpenCut L)) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ (halfOpenWeylObservable L z)
  change eval (∫ x, halfOpenCoherentExpectation L (φ x) ∂μ) = _
  rw [← eval.integral_comp_comm (integrable_halfOpenCoherentExpectation L μ hφ)]
  change (∫ x, halfOpenCoherentExpectation L (φ x) (halfOpenWeylObservable L z) ∂μ) = _
  simp_rw [halfOpenCoherentExpectation_weyl, Complex.exp_add, integral_const_mul]

section SpatialAmplitude

variable (L : SideLength) {φ : Ω → (Fin 3 → ℝ) → ℂ}
  (hφ : Measurable (fun p : Ω × (Fin 3 → ℝ) ↦ φ p.1 p.2))
  (h₂ : ∀ a, Integrable (fun x ↦ ‖φ a x‖ ^ 2) (cartesianCutVolume (halfOpenCut L)))

include h₂ in
omit [MeasurableSpace Ω] in
private theorem integrable_terminalField (a : Ω) :
    Integrable (fun x ↦ ‖φ a x‖ ^ 2) (cartesianCutVolume (cartesianTerminalCube L.val)) := by
  rw [← cartesianCutVolume_halfOpen_eq_terminal]
  exact h₂ a

include hφ h₂ in
private theorem memLp_terminalField (a : Ω) :
    MemLp (φ a) 2 (cartesianCutVolume (cartesianTerminalCube L.val)) :=
  (memLp_two_iff_integrable_sq_norm (hφ.comp measurable_prodMk_left).aestronglyMeasurable).mpr
    (integrable_terminalField L h₂ a)

/-- The (L^2) orbitals of a spatial random field on the physical cube. -/
def halfOpenFieldOrbital : Ω → halfOpenOrbital L :=
  squareIntegrableAmplitude φ (memLp_terminalField L hφ h₂)

theorem stronglyMeasurable_halfOpenFieldOrbital :
    StronglyMeasurable (halfOpenFieldOrbital L hφ h₂) :=
  stronglyMeasurable_squareIntegrableAmplitude hφ _

private theorem halfOpenCoherentVector_eq_spatial (a : Ω) :
    halfOpenCoherentVector L (halfOpenFieldOrbital L hφ h₂ a) =
      cartesianSymmetricCoherentVector (halfOpenCut L) (hφ.comp measurable_prodMk_left) (h₂ a) := by
  let Q := cartesianTerminalCube L.val
  let F := cartesianSymmetricCoherentVector Q (hφ.comp measurable_prodMk_left)
    (integrable_terminalField L h₂ a)
  let E := cartesianHalfOpenSymmetricEquiv L.val
  let u := halfOpenFieldOrbital L hφ h₂ a
  have hU : weylCoherentVector (cartesianFockExponential Q) u = F :=
    weylCoherentVector_cartesianFockExponential_eq Q _ _
      (memLp_terminalField L hφ h₂ a).coeFn_toLp
  have hPull : halfOpenCoherentVector L u = E.symm F := by
    rw [← hU, halfOpenCoherentVector, weylCoherentVector, weylCoherentVector, map_smul]
  rw [hPull]
  apply Subtype.ext
  apply lp.ext
  funext n
  apply Lp.ext
  let ν := cartesianCutVolume (halfOpenCut L)
  let ν' := cartesianCutVolume Q
  have hν : ν = ν' := cartesianCutVolume_halfOpen_eq_terminal L.val
  have he := cartesianHalfOpenSymmetricEquiv_symm_apply_sector_ae L.val F n
  have hf : (F.val n : (Fin n → Fin 3 → ℝ) → ℂ) =ᵐ[Measure.pi fun _ : Fin n ↦ ν]
      coherentSectorAmplitude ν' (φ a) n := by
    rw [hν]
    exact (memLp_cartesianCoherentAmplitude (hφ.comp measurable_prodMk_left)
      (integrable_terminalField L h₂ a) n).coeFn_toLp
  have hg : (cartesianCoherentSector (hφ.comp measurable_prodMk_left) (h₂ a) n :
      (Fin n → Fin 3 → ℝ) → ℂ) =ᵐ[Measure.pi fun _ : Fin n ↦ ν]
      coherentSectorAmplitude ν (φ a) n :=
    (memLp_cartesianCoherentAmplitude (hφ.comp measurable_prodMk_left) (h₂ a) n).coeFn_toLp
  refine he.trans (hf.trans ?_)
  rw [← hν]
  exact hg.symm

/-- The orbital mixture is exactly the mixture of physical position
coherent vectors, so both descriptions give the same local observables. -/
theorem halfOpenCoherentMixture_eq_spatial (μ : Measure Ω) :
    halfOpenCoherentMixture L μ (halfOpenFieldOrbital L hφ h₂) =
      ∫ a, vectorExpectation (cartesianCoherentFockVector
        (hφ.comp measurable_prodMk_left) (h₂ a)) ∂μ := by
  unfold halfOpenCoherentMixture
  apply integral_congr_ae
  refine .of_forall fun a ↦ ?_
  change vectorExpectation (halfOpenCoherentVector L (halfOpenFieldOrbital L hφ h₂ a)).val = _
  rw [halfOpenCoherentVector_eq_spatial L hφ h₂ a]
  rfl

end SpatialAmplitude

private theorem continuous_symmetricExpectation_halfOpenWeyl (L : SideLength)
    (η : LocalExpectation (CartesianCutFock (halfOpenCut L)))
    (hη : η ∈ cartesianSymmetricNormalExpectations (halfOpenCut L)) :
    Continuous (fun z ↦ η (halfOpenWeylObservable L z)) := by
  let θ := restrictCartesianSymmetricExpectation (halfOpenCut L) η
  have hθ : θ ∈ localTraceClassSubspace :=
    restrictCartesianSymmetricExpectation_mem_traceClassSubspace _ _
      (cartesianSymmetricNormalExpectations_le_traceClassSubspace _ hη)
  let W (z : halfOpenOrbital L) := (cartesianHalfOpenWeyl L z).toLinearIsometry.toContinuousLinearMap
  change Continuous (fun z ↦ θ (W z))
  refine continuous_iff_continuousAt.mpr fun z ↦
    tendsto_normalLocalExpectation_of_matrix (C := 1) (.of_forall fun w ↦ ?_)
      (fun x y ↦ ?_) θ hθ
  · exact (cartesianHalfOpenWeyl L _).toLinearIsometry.norm_toContinuousLinearMap_le
  · exact ((innerSL ℂ x).continuous.tendsto (W z y)).comp
      ((continuous_weylDisplacement_vector _ (inner_cartesianHalfOpenExponential L)
        (cartesianHalfOpenExponential_dense L) y).tendsto z)

/-- Under the physical bulk caps, convergence of the half-open Weyl tests on
a dense family of local orbitals implies norm convergence of the physical
canonical Gibbs reductions to the specified coherent mixture. -/
theorem tendsto_canonicalCartesianCutExpectation_of_dense_halfOpenWeyl
    {α : Type*} {ι : Filter α} (L : SideLength)
    (b : α → Box) (v : α → Interaction) (T : α → Temperature)
    (hSub : ∀ a, halfOpenCut L ⊆ localHalfOpenCube 0 (b a).side.val)
    {J : (a : α) → Finset (Fin (b a).particles) → Type*}
    (B : ∀ a S, HilbertBasis (J a S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b a) S (halfOpenCut L))))
    (hZ : ∀ᶠ a in ι, 0 < interactionPartitionFunction (b a) (v a) (T a))
    {R C : ℝ} (hC : 0 ≤ C) (hDensity : ∀ᶠ a in ι, (b a).density ≤ R)
    (hBulk : ∀ᶠ a in ι, (2 * canonicalFreeEnergy (b a) (v a) (T a) -
      canonicalFreeEnergy (b a) (v a) (doubleTemperature (T a))) / (b a).volume ≤ C)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {φ : Ω → halfOpenOrbital L}
    (hφ : AEStronglyMeasurable φ μ) {D : Set (halfOpenOrbital L)} (hD : Dense D)
    (hW : ∀ z ∈ D, Tendsto (fun a ↦
      restrictCartesianSymmetricExpectation (halfOpenCut L)
        (canonicalCartesianCutExpectation (b a) (measurableSet_localHalfOpenCube 0 L.val)
          (hSub a) (B a) (v a) (T a))
        (cartesianHalfOpenWeyl L z).toLinearIsometry.toContinuousLinearMap) ι
      (𝓝 (Complex.exp (-⟪z, z⟫_ℂ / 2) *
        ∫ x, Complex.exp (⟪φ x, z⟫_ℂ - ⟪z, φ x⟫_ℂ) ∂μ))) :
    Tendsto (fun a ↦ canonicalCartesianCutExpectation (b a)
      (measurableSet_localHalfOpenCube 0 L.val) (hSub a) (B a) (v a) (T a))
        ι (𝓝 (halfOpenCoherentMixture L μ φ)) := by
  let S (a : α) := canonicalCartesianCutExpectation (b a)
    (measurableSet_localHalfOpenCube 0 L.val) (hSub a) (B a) (v a) (T a)
  let ω := halfOpenCoherentMixture L μ φ
  obtain ⟨K, hK, hN, hS⟩ := eventually_mem_compact_canonicalCartesianCutExpectation_of_bulkCaps
    0 L.property b v T hSub B hZ hC hDensity hBulk
  have hNormal : insert ω K ⊆ (cartesianSymmetricNormalExpectations (halfOpenCut L) :
      Set (LocalExpectation (CartesianCutFock (halfOpenCut L)))) := by
    exact insert_subset_iff.mpr ⟨halfOpenCoherentMixture_mem_symmetricNormal L μ hφ, hN⟩
  refine tendsto_localExpectation_of_compact_tests
    (fun z : D ↦ halfOpenWeylObservable L z) S ω (hK.insert ω) (mem_insert _ _)
    (hS.mono fun _ ha ↦ mem_insert_of_mem _ ha) ?_ ?_
  · intro η hη ξ hξ hEq
    apply cartesianHalfOpen_normalExpectation_ext_of_weyl L η ξ (hNormal hη) (hNormal hξ)
    have hClosed : IsClosed {z | η (halfOpenWeylObservable L z) = ξ (halfOpenWeylObservable L z)} :=
      isClosed_eq (continuous_symmetricExpectation_halfOpenWeyl L η (hNormal hη))
        (continuous_symmetricExpectation_halfOpenWeyl L ξ (hNormal hξ))
    have hInc : D ⊆ {z | η (halfOpenWeylObservable L z) = ξ (halfOpenWeylObservable L z)} :=
      fun z hz ↦ congrFun hEq ⟨z, hz⟩
    exact fun z ↦ closure_minimal hInc hClosed (hD z)
  · intro z
    have h := hW z z.property
    rwa [← halfOpenCoherentMixture_weyl L μ hφ z] at h

end
end BoseEinstein
