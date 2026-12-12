import BoseEinstein.CartesianHalfOpenWeyl
import BoseEinstein.CanonicalTerminalNeumannEventuallyCompact
import Mathlib.Analysis.Convex.Integral

/-!
# Physical half-open Weyl tests identify the terminal occupation law
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Topology
open private tendsto_localExpectation_of_compact_tests from BoseEinstein.CanonicalTerminalOccupationProjection
open private cartesianCutVolume from BoseEinstein.CanonicalTerminalCoherentProjection
open private vectorExpectation_mem_cartesianSymmetricNormalExpectations
  from BoseEinstein.CanonicalTerminalSymmetricCut
open private finite_cutNeumannCell finite_cutNeumannOutside from BoseEinstein.CanonicalTerminalNeumannColumns

noncomputable section

/-- The actual cut Gibbs expectations converge in trace norm when their
physical symmetric Weyl coefficients converge and the bulk caps hold. -/
theorem tendsto_canonicalCartesianCutExpectation_of_physicalWeyl
    {α : Type*} {ι : Filter α} (L : SideLength)
    (b : α → Box) (v : α → Interaction) (T : α → Temperature)
    (hSub : ∀ a, localHalfOpenCube 0 L.val ⊆ localHalfOpenCube 0 (b a).side.val)
    {J : (a : α) → Finset (Fin (b a).particles) → Type*}
    (B : ∀ a S, HilbertBasis (J a S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b a) S (localHalfOpenCube 0 L.val))))
    (hZ : ∀ᶠ a in ι, 0 < interactionPartitionFunction (b a) (v a) (T a))
    {R C : ℝ} (hC : 0 ≤ C) (hDensity : ∀ᶠ a in ι, (b a).density ≤ R)
    (hBulk : ∀ᶠ a in ι, (2 * canonicalFreeEnergy (b a) (v a) (T a) -
      canonicalFreeEnergy (b a) (v a) (doubleTemperature (T a))) / (b a).volume ≤ C)
    (ω : LocalExpectation (CartesianCutFock (localHalfOpenCube 0 L.val)))
    (hω : ω ∈ cartesianSymmetricNormalExpectations (localHalfOpenCube 0 L.val))
    (hWeyl : ∀ u : CartesianCutOrbital (cartesianTerminalCube L.val),
      Tendsto (fun a ↦ restrictCartesianSymmetricExpectation (localHalfOpenCube 0 L.val)
        (canonicalCartesianCutExpectation (b a) (measurableSet_localHalfOpenCube 0 L.val)
          (hSub a) (B a) (v a) (T a)) (cartesianHalfOpenWeyl L u).toLinearIsometry.toContinuousLinearMap)
        ι (𝓝 (restrictCartesianSymmetricExpectation (localHalfOpenCube 0 L.val) ω
          (cartesianHalfOpenWeyl L u).toLinearIsometry.toContinuousLinearMap))) :
    Tendsto (fun a ↦ canonicalCartesianCutExpectation (b a)
      (measurableSet_localHalfOpenCube 0 L.val) (hSub a) (B a) (v a) (T a)) ι (𝓝 ω) := by
  let Q := localHalfOpenCube 0 L.val
  let f (a : α) := canonicalCartesianCutExpectation (b a) (measurableSet_localHalfOpenCube 0 L.val)
    (hSub a) (B a) (v a) (T a)
  obtain ⟨K, hK, hNormal, hf⟩ :=
    eventually_mem_compact_canonicalCartesianCutExpectation_of_bulkCaps 0 L.property b v T hSub B hZ hC hDensity hBulk
  have hN : insert ω K ⊆ (cartesianSymmetricNormalExpectations Q : Set _) :=
    insert_subset_iff.mpr ⟨hω, hNormal⟩
  let W (u : CartesianCutOrbital (cartesianTerminalCube L.val)) : CartesianCutFock Q →L[ℂ] CartesianCutFock Q :=
    compressLocalObservable (cartesianSymmetricFock Q).subtypeL
      (cartesianHalfOpenWeyl L u).toLinearIsometry.toContinuousLinearMap
  refine tendsto_localExpectation_of_compact_tests W f ω (hK.insert ω) (mem_insert _ _)
    (hf.mono (fun _ h ↦ mem_insert_of_mem _ h)) ?_ hWeyl
  intro η hη ξ hξ hEq
  exact cartesianHalfOpen_normalExpectation_ext_of_weyl L η ξ (hN hη) (hN hξ) (congrFun hEq)

/-- The physical terminal count converges to the coherent mixed Poisson
count when the actual local Weyl coefficients converge to that coherent
mixture. All observables and states use the same half-open sharp cut. -/
theorem tendsto_canonicalTerminalNumberLaw_of_physicalWeyl_coherentMixture
    {α A : Type*} [MeasurableSpace A] {ι : Filter α} (L : SideLength)
    (b : α → Box) (v : α → Interaction) (T : α → Temperature)
    (hSub : ∀ a, localHalfOpenCube 0 L.val ⊆ localHalfOpenCube 0 (b a).side.val)
    {J : (a : α) → Finset (Fin (b a).particles) → Type*}
    (B : ∀ a S, HilbertBasis (J a S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b a) S (localHalfOpenCube 0 L.val))))
    (hZ : ∀ a, 0 < interactionPartitionFunction (b a) (v a) (T a))
    {R C : ℝ} (hC : 0 ≤ C) (hDensity : ∀ᶠ a in ι, (b a).density ≤ R)
    (hBulk : ∀ᶠ a in ι, (2 * canonicalFreeEnergy (b a) (v a) (T a) -
      canonicalFreeEnergy (b a) (v a) (doubleTemperature (T a))) / (b a).volume ≤ C)
    (ρ : Measure A) [IsProbabilityMeasure ρ] {φ : A → (Fin 3 → ℝ) → ℂ}
    (hφ : Measurable (fun z : A × (Fin 3 → ℝ) ↦ φ z.1 z.2))
    (hφ₂ : ∀ u, Integrable (fun x ↦ ‖φ u x‖ ^ 2) (cartesianCutVolume (localHalfOpenCube 0 L.val))) :
    let Q := localHalfOpenCube 0 L.val
    let s (u : A) := vectorExpectation (cartesianCoherentFockVector (hφ.comp measurable_prodMk_left) (hφ₂ u))
    let ω := ∫ u, s u ∂ρ
    Integrable s ρ →
    (∀ u : CartesianCutOrbital (cartesianTerminalCube L.val),
      Tendsto (fun a ↦ restrictCartesianSymmetricExpectation Q
        (canonicalCartesianCutExpectation (b a) (measurableSet_localHalfOpenCube 0 L.val)
          (hSub a) (B a) (v a) (T a)) (cartesianHalfOpenWeyl L u).toLinearIsometry.toContinuousLinearMap)
        ι (𝓝 (restrictCartesianSymmetricExpectation Q ω
          (cartesianHalfOpenWeyl L u).toLinearIsometry.toContinuousLinearMap))) →
    ∀ k : ℕ, Tendsto (fun a ↦ (canonicalTerminalNumberLaw (b a) (v a) (T a)
      (localTorusPositionLift (b a).side ⁻¹' cartesianTerminalCube L.val)).real {k})
      ι (𝓝 ((cartesianCoherentCountMixture Q ρ φ).real {k})) := by
  intro Q s ω hs hWeyl k
  let N := cartesianSymmetricNormalExpectations Q
  have hω : ω ∈ N := by
    apply (N.restrictScalars ℝ).convex.integral_mem (Submodule.isClosed_topologicalClosure _)
    · exact Eventually.of_forall (fun u ↦ vectorExpectation_mem_cartesianSymmetricNormalExpectations Q _
        (cartesianSymmetricCoherentVector Q (hφ.comp measurable_prodMk_left) (hφ₂ u)).property)
    · exact hs
  have hState := tendsto_canonicalCartesianCutExpectation_of_physicalWeyl L b v T hSub B
    (Eventually.of_forall hZ) hC hDensity hBulk ω hω hWeyl
  have hOcc := tendsto_canonicalTerminalNumberLaw_terminalCube_of_neumann_state L.property b v T hSub B hZ ω hState k
  rw [cartesianCoherentCountMixture_eq_integral_projection ρ hφ hφ₂ k hs] at hOcc
  exact hOcc

end
end BoseEinstein
