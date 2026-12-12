import BoseEinstein.DeletionTransportRouteAtoms

/-! # Assembly of finite accepted route laws -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

noncomputable section

variable {E D Y : Type*} [MeasurableSpace E] [MeasurableSpace D] [MeasurableSpace Y]
  [Fintype D] [MeasurableSingletonClass D]

/-- The accepted joint measure is the sum of its original route atom measures,
embedded at their respective labels. -/
theorem restrict_compProd_eq_sum_routeAtoms (μ : Measure E) [SFinite μ]
    (R : Kernel E D) [IsSFiniteKernel R] {A : Set (E × D)} (hA : MeasurableSet A) :
    (μ ⊗ₘ R).restrict A = ∑ d,
      (μ.withDensity (deletionAcceptedRouteAtom R A d)).map (fun e ↦ (e, d)) := by
  let C (d : D) : Set (E × D) := Prod.snd ⁻¹' {d}
  have hC (d : D) : MeasurableSet (C d) := measurable_snd (measurableSet_singleton d)
  have hDisjoint : Pairwise (fun d d' ↦ Disjoint (C d) (C d')) := by
    intro d d' hne
    exact disjoint_left.mpr fun _ hp hq ↦ hne (hp.symm.trans hq)
  have hCover : (⋃ d, C d) = univ := by
    ext p
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨p.2, rfl⟩
  calc
    (μ ⊗ₘ R).restrict A = ∑ d, ((μ ⊗ₘ R).restrict A).restrict (C d) := by
      rw [← Measure.sum_fintype, ← Measure.restrict_iUnion hDisjoint hC, hCover,
        Measure.restrict_univ]
    _ = _ := Finset.sum_congr rfl fun d _ ↦ restrict_compProd_routeAtom μ R hA d

/-- Applying a route-specific readout to the accepted joint law gives the
mixture with the original accepted route atoms as weights. -/
theorem deletionRouteKernel_comp_accepted_eq_sum (μ : Measure E) [SFinite μ]
    (R : Kernel E D) [IsSFiniteKernel R] {A : Set (E × D)} (hA : MeasurableSet A)
    (K : D → Kernel E Y) :
    deletionRouteKernel K ∘ₘ ((μ ⊗ₘ R).restrict A) =
      ∑ d, K d ∘ₘ μ.withDensity (deletionAcceptedRouteAtom R A d) := by
  ext S hS
  rw [restrict_compProd_eq_sum_routeAtoms μ R hA,
    Measure.bind_apply hS (deletionRouteKernel K).aemeasurable,
    lintegral_finsetSum_measure, Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro d _
  rw [lintegral_map ((deletionRouteKernel K).measurable_coe hS) measurable_prodMk_right,
    Measure.bind_apply hS (K d).aemeasurable]
  rfl

/-- An integral on the accepted draws splits into integrals on the held
environment with the original route atom densities. -/
theorem lintegral_restrict_compProd_eq_sum_routeAtoms (μ : Measure E) [SFinite μ]
    (R : Kernel E D) [IsSFiniteKernel R] {A : Set (E × D)} (hA : MeasurableSet A)
    (f : E × D → ℝ≥0∞) :
    (∫⁻ p, f p ∂((μ ⊗ₘ R).restrict A)) =
      ∑ d, ∫⁻ e, f (e, d) ∂μ.withDensity (deletionAcceptedRouteAtom R A d) := by
  rw [restrict_compProd_eq_sum_routeAtoms μ R hA, lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun d _ ↦ (measurableEmbedding_prod_mk_right d).lintegral_map f

/-- Local route comparison bounds average against the original accepted
route atoms. The local hypotheses are needed only almost everywhere for
the corresponding atom measure. -/
theorem deletionRouteKernel_comp_accepted_totalVariation_le (μ : Measure E) [IsFiniteMeasure μ]
    (R : Kernel E D) [IsFiniteKernel R] {A : Set (E × D)} (hA : MeasurableSet A)
    (K L : D → Kernel E Y) [∀ d, IsMarkovKernel (K d)] [∀ d, IsMarkovKernel (L d)]
    (ε : D → E → ℝ≥0∞)
    (hLocal : ∀ d, ∀ᵐ e ∂μ.withDensity (deletionAcceptedRouteAtom R A d),
      ((K d e).toSignedMeasure - (L d e).toSignedMeasure).totalVariation univ ≤ ε d e) :
    ((deletionRouteKernel K ∘ₘ ((μ ⊗ₘ R).restrict A)).toSignedMeasure -
      (deletionRouteKernel L ∘ₘ ((μ ⊗ₘ R).restrict A)).toSignedMeasure).totalVariation univ ≤
        ∑ d, ∫⁻ e, ε d e ∂μ.withDensity (deletionAcceptedRouteAtom R A d) := by
  let f (p : E × D) := ε p.2 p.1
  have hJoint : ∀ᵐ p ∂((μ ⊗ₘ R).restrict A),
      ((deletionRouteKernel K p).toSignedMeasure -
        (deletionRouteKernel L p).toSignedMeasure).totalVariation univ ≤ f p := by
    rw [restrict_compProd_eq_sum_routeAtoms μ R hA, ae_finsetSum_measure_iff]
    intro d _
    exact (measurableEmbedding_prod_mk_right d).ae_map_iff.mpr (hLocal d)
  exact (deletionKernelMixture_totalVariation_le_lintegral ((μ ⊗ₘ R).restrict A)
    (deletionRouteKernel K) (deletionRouteKernel L) f hJoint).trans_eq
      (lintegral_restrict_compProd_eq_sum_routeAtoms μ R hA f)

end
end BoseEinstein
