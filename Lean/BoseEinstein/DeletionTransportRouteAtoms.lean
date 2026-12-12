import BoseEinstein.WarmTransportSigmaAcceptedDraw

/-! # Exact atom decomposition for a finite route kernel -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

noncomputable section

variable {E D Y : Type*} [MeasurableSpace E] [MeasurableSpace D] [MeasurableSpace Y]
  [Fintype D] [MeasurableSingletonClass D]

/-- Select the route-specific conditional while keeping its original source. -/
def deletionRouteKernel (K : D → Kernel E Y) : Kernel (E × D) Y where
  toFun p := K p.2 p.1
  measurable' := measurable_from_prod_countable_left fun d ↦ (K d).measurable

@[simp] theorem deletionRouteKernel_apply (K : D → Kernel E Y) (e : E) (d : D) :
    deletionRouteKernel K (e, d) = K d e := rfl

instance isMarkovKernel_deletionRouteKernel (K : D → Kernel E Y) [∀ d, IsMarkovKernel (K d)] :
    IsMarkovKernel (deletionRouteKernel K) :=
  ⟨fun p ↦ inferInstanceAs (IsProbabilityMeasure (K p.2 p.1))⟩

/-- The exact conditional atom of a route that passes the acceptance test. -/
def deletionAcceptedRouteAtom (R : Kernel E D) (A : Set (E × D)) (d : D) : E → ℝ≥0∞ :=
  {e | (e, d) ∈ A}.indicator (fun e ↦ R e {d})

omit [Fintype D] in
theorem measurable_deletionAcceptedRouteAtom (R : Kernel E D) {A : Set (E × D)} (hA : MeasurableSet A)
    (d : D) : Measurable (deletionAcceptedRouteAtom R A d) :=
  (R.measurable_coe (measurableSet_singleton d)).indicator (measurable_prodMk_right hA)

omit [Fintype D] in
/-- The route atom has its original weight and its acceptance restriction,
both evaluated in the same held environment. -/
theorem restrict_compProd_routeAtom (μ : Measure E) [SFinite μ] (R : Kernel E D) [IsSFiniteKernel R]
    {A : Set (E × D)} (hA : MeasurableSet A) (d : D) :
    ((μ ⊗ₘ R).restrict A).restrict (Prod.snd ⁻¹' {d}) =
      (μ.withDensity (deletionAcceptedRouteAtom R A d)).map (fun e ↦ (e, d)) := by
  ext S hS
  let C : Set (E × D) := Prod.snd ⁻¹' {d}
  have hC : MeasurableSet C := measurable_snd (measurableSet_singleton d)
  have hSd : MeasurableSet ((fun e : E ↦ (e, d)) ⁻¹' S) := measurable_prodMk_right hS
  rw [Measure.restrict_apply hS, Measure.restrict_apply (hS.inter hC),
    Measure.compProd_apply ((hS.inter hC).inter hA),
    Measure.map_apply measurable_prodMk_right hS,
    withDensity_apply (deletionAcceptedRouteAtom R A d) hSd, ← lintegral_indicator hSd]
  apply lintegral_congr
  intro e
  have hSection : (fun t : D ↦ (e, t)) ⁻¹' (S ∩ C ∩ A) =
      if (e, d) ∈ S ∧ (e, d) ∈ A then {d} else ∅ := by
    ext t
    have hMem : (e, t) ∈ C ↔ t = d := Iff.rfl
    by_cases ht : t = d
    · subst t
      simp [hMem]
    · simp [ht, C]
  rw [hSection]
  by_cases he : (e, d) ∈ S <;> by_cases ha : (e, d) ∈ A <;>
    simp [deletionAcceptedRouteAtom, he, ha]

end
end BoseEinstein
