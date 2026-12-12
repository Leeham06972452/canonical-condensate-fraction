import BoseEinstein.CanonicalTerminalNeumannCompactness
import BoseEinstein.LocalWeylGaussianAverage

/-! # Weyl-to-trace-norm convergence for canonical sharp-cut states -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology
open private tendsto_localExpectation_of_compact_tests from BoseEinstein.CanonicalTerminalOccupationProjection
open private finite_cutNeumannCell finite_cutNeumannOutside from BoseEinstein.CanonicalTerminalNeumannColumns

noncomputable section

set_option maxHeartbeats 950000 in
/-- When all local Weyl coefficients converge to a normal state, the physical
sharp-cut canonical Gibbs states converge in the expectation norm under the
density and bulk free-energy caps. -/
theorem tendsto_canonicalCartesianCutExpectation_of_weyl_of_bulkCaps
    {α E : Type*} {ι : Filter α} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l)
    (b : α → Box) (v : α → Interaction) (T : α → Temperature)
    (hSub : ∀ a, localHalfOpenCube o l ⊆ localHalfOpenCube 0 (b a).side.val)
    {J : (a : α) → Finset (Fin (b a).particles) → Type*}
    (B : ∀ a S, HilbertBasis (J a S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b a) S (localHalfOpenCube o l))))
    (hZ : ∀ a, 0 < interactionPartitionFunction (b a) (v a) (T a))
    {R C : ℝ} (hC : 0 ≤ C) (hDensity : ∀ a, (b a).density ≤ R)
    (hBulk : ∀ a, (2 * canonicalFreeEnergy (b a) (v a) (T a) -
      canonicalFreeEnergy (b a) (v a) (doubleTemperature (T a))) / (b a).volume ≤ C)
    (e : E → CartesianCutFock (localHalfOpenCube o l))
    (gram : ∀ x y, ⟪e x, e y⟫_ℂ = Complex.exp ⟪x, y⟫_ℂ)
    (dense : Dense (Submodule.span ℂ (range e) : Set (CartesianCutFock (localHalfOpenCube o l))))
    (ω : LocalExpectation (CartesianCutFock (localHalfOpenCube o l))) (hω : ω ∈ localTraceClassSubspace)
    (hWeyl : ∀ z, Tendsto (fun a ↦ canonicalCartesianCutExpectation (b a)
      (measurableSet_localHalfOpenCube o l) (hSub a) (B a) (v a) (T a)
      (weylDisplacement e gram dense z).toLinearIsometry.toContinuousLinearMap) ι
      (𝓝 (ω (weylDisplacement e gram dense z).toLinearIsometry.toContinuousLinearMap))) :
    Tendsto (fun a ↦ canonicalCartesianCutExpectation (b a)
      (measurableSet_localHalfOpenCube o l) (hSub a) (B a) (v a) (T a)) ι (𝓝 ω) := by
  let S (a : α) := canonicalCartesianCutExpectation (b a) (measurableSet_localHalfOpenCube o l)
    (hSub a) (B a) (v a) (T a)
  let K := insert ω (closure (range S))
  have hCpt : IsCompact K :=
    (isCompact_closure_range_canonicalCartesianCutExpectation_of_bulkCaps o hl b v T hSub B hZ hC hDensity hBulk).insert ω
  have hNormal : K ⊆ (↑(localTraceClassSubspace (H := CartesianCutFock (localHalfOpenCube o l))) :
      Set (LocalExpectation (CartesianCutFock (localHalfOpenCube o l)))) := by
    change insert ω (closure (range S)) ⊆ _
    rw [insert_subset_iff]
    refine ⟨hω, closure_minimal ?_ (Submodule.isClosed_topologicalClosure _)⟩
    rintro _ ⟨a, rfl⟩
    exact cartesianSymmetricNormalExpectations_le_traceClassSubspace _
      (canonicalCartesianCutExpectation_mem_symmetricNormal (b a) (measurableSet_localHalfOpenCube o l)
        (hSub a) (fun S ↦ physicalCutNeumannBasis (b a) S o hl) (B a) (v a) (T a) (hZ a))
  refine tendsto_localExpectation_of_compact_tests
    (fun z ↦ (weylDisplacement e gram dense z).toLinearIsometry.toContinuousLinearMap)
    S ω hCpt (mem_insert _ _) (.of_forall fun a ↦ mem_insert_of_mem _ (subset_closure (mem_range_self a)))
    (fun η hη ξ hξ hEq ↦ localNormalExpectation_ext_of_weyl e gram dense η ξ (hNormal hη) (hNormal hξ)
      (congrFun hEq)) hWeyl

end
end BoseEinstein
