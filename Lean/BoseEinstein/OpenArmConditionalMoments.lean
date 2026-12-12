import BoseEinstein.ArmDeficitMoment

/-!
# Factorization of moments on disjoint arm supports

A connected interaction component and the remaining components depend
on disjoint sets of arm trajectories. Their joint moment is the product
of their separate moments, even when the edges inside a component share
arm labels.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

variable {V E Ω : Type*} [DecidableEq V] [DecidableEq E] [MeasurableSpace Ω]
  {A : V → Type*} [∀ i, MeasurableSpace (A i)] {μ : Measure Ω}

/-- Two edge families with disjoint arm supports have multiplicative
interaction deficit moments. -/
theorem integral_armDeficit_prod_union_eq_of_disjoint_supports (ends : E → Finset V)
    (d : (e : E) → ((i : ends e) → A i.val) → ℝ) (hd : ∀ e, Measurable (d e))
    (X : (i : V) → Ω → A i) (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (F G : Finset E) (hEdges : Disjoint F G)
    (hSupports : Disjoint (F.biUnion ends) (G.biUnion ends)) :
    (∫ ω, ∏ e ∈ F ∪ G, armDeficit ends d X e ω ∂μ) =
      (∫ ω, ∏ e ∈ F, armDeficit ends d X e ω ∂μ) *
        (∫ ω, ∏ e ∈ G, armDeficit ends d X e ω ∂μ) := by
  classical
  let D := armDeficit ends d X
  let restrictArms (S : Finset E) (ω : Ω) (i : S.biUnion ends) := X i.val ω
  let weight (S : Finset E) (w : (i : S.biUnion ends) → A i.val) :=
    ∏ e : S, d e.val (fun i : ends e.val ↦
      w ⟨i.val, Finset.mem_biUnion.mpr ⟨e.val, e.property, i.property⟩⟩)
  have hWeight (S : Finset E) : Measurable (weight S) :=
    Finset.measurable_fun_prod _ (fun e _ ↦ (hd e.val).comp
      (measurable_pi_iff.mpr (fun _ ↦ measurable_pi_apply _)))
  have hRestrict (S : Finset E) : Measurable (restrictArms S) :=
    measurable_pi_iff.mpr fun i ↦ hX i.val
  have hProd (S : Finset E) :
      weight S ∘ restrictArms S = fun ω ↦ ∏ e ∈ S, D e ω :=
    funext fun ω ↦ Finset.prod_attach S (fun e ↦ D e ω)
  have h := (hIndep.indepFun_finset (F.biUnion ends) (G.biUnion ends) hSupports hX).comp
    (hWeight F) (hWeight G)
  change IndepFun (weight F ∘ restrictArms F) (weight G ∘ restrictArms G) μ at h
  rw [hProd F, hProd G] at h
  simp_rw [Finset.prod_union hEdges]
  apply h.integral_fun_mul_eq_mul_integral
  · rw [← hProd F]
    exact ((hWeight F).comp (hRestrict F)).aestronglyMeasurable
  · rw [← hProd G]
    exact ((hWeight G).comp (hRestrict G)).aestronglyMeasurable

end
end BoseEinstein
