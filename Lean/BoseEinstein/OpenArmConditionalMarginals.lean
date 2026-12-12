import BoseEinstein.OpenArmConditionalCoefficients

/-!
# Dependence of the expansion on selected arm laws

Only edge families supported on selected arms enter an expansion
coefficient. Independence makes the joint law on each such support a
product of its marginals, so the coefficient is unchanged by replacing
the unselected arms.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

variable {V E Ω Ξ : Type*} [DecidableEq V] [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {A : V → Type*} [∀ i, MeasurableSpace (A i)] {μ : Measure Ω} {ν : Measure Ξ}

private theorem openArm_moment_eq_of_support_marginals
    (ends : E → Finset V) (F : Finset E)
    (d : (e : E) → ((i : ends e) → A i.val) → ℝ) (hd : ∀ e, Measurable (d e))
    (X : (i : V) → Ω → A i) (Y : (i : V) → Ξ → A i)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hIX : iIndepFun X μ) (hIY : iIndepFun Y ν)
    (hMarginal : ∀ i ∈ openArmSupport ends F, μ.map (X i) = ν.map (Y i)) :
    (∫ ω, ∏ e ∈ F, armDeficit ends d X e ω ∂μ) =
      ∫ ξ, ∏ e ∈ F, armDeficit ends d Y e ξ ∂ν := by
  let S := openArmSupport ends F
  let projX (ω : Ω) (i : S) := X i.val ω
  let projY (ξ : Ξ) (i : S) := Y i.val ξ
  let weight (u : (i : S) → A i.val) :=
    ∏ e : F, d e.val (fun i : ends e.val ↦
      u ⟨i.val, Finset.mem_biUnion.mpr ⟨e.val, e.property, i.property⟩⟩)
  have hWeight : Measurable weight :=
    Finset.measurable_fun_prod _ (fun e _ ↦ (hd e.val).comp
      (measurable_pi_iff.mpr (fun _ ↦ measurable_pi_apply _)))
  have hProjX : Measurable projX := measurable_pi_iff.mpr fun i ↦ hX i.val
  have hProjY : Measurable projY := measurable_pi_iff.mpr fun i ↦ hY i.val
  have hIndX : iIndepFun (fun i : S ↦ X i.val) μ :=
    iIndepFun.precomp (g := Subtype.val) Subtype.val_injective hIX
  have hIndY : iIndepFun (fun i : S ↦ Y i.val) ν :=
    iIndepFun.precomp (g := Subtype.val) Subtype.val_injective hIY
  have hMap : μ.map projX = ν.map projY := calc
    _ = Measure.pi (fun i : S ↦ μ.map (X i.val)) :=
      iIndepFun.map_fun_eq_pi_map (fun i ↦ (hX i.val).aemeasurable) hIndX
    _ = Measure.pi (fun i : S ↦ ν.map (Y i.val)) := by
      congr 1
      exact funext fun i ↦ hMarginal i.val i.property
    _ = _ := (iIndepFun.map_fun_eq_pi_map (fun i ↦ (hY i.val).aemeasurable) hIndY).symm
  calc
    _ = ∫ u, weight u ∂μ.map projX := by
      rw [integral_map hProjX.aemeasurable hWeight.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards with ω
      exact (Finset.prod_attach F (fun e ↦ armDeficit ends d X e ω)).symm
    _ = ∫ u, weight u ∂ν.map projY := by rw [hMap]
    _ = _ := by
      rw [integral_map hProjY.aemeasurable hWeight.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards with ξ
      exact Finset.prod_attach F (fun e ↦ armDeficit ends d Y e ξ)

/-- The expansion coefficient depends only on the marginal laws of
the selected arms when the arm families are independent. -/
theorem openArmInteractionExpansion_eq_of_selected_marginals [Fintype V]
    (ends : E → Finset V) (edges : Finset E)
    (d : (e : E) → ((i : ends e) → A i.val) → ℝ) (hd : ∀ e, Measurable (d e))
    (X : (i : V) → Ω → A i) (Y : (i : V) → Ξ → A i)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hIX : iIndepFun X μ) (hIY : iIndepFun Y ν)
    (q : ℝ) (s : V → Bool)
    (hMarginal : ∀ i, s i = true → μ.map (X i) = ν.map (Y i)) :
    armInteractionExpansion edges (openArmSupport ends) q
      (fun F ↦ ∫ ω, ∏ e ∈ F, armDeficit ends d X e ω ∂μ) s =
      armInteractionExpansion edges (openArmSupport ends) q
        (fun F ↦ ∫ ξ, ∏ e ∈ F, armDeficit ends d Y e ξ ∂ν) s := by
  unfold armInteractionExpansion
  apply Finset.sum_congr rfl
  intro F _
  by_cases hSelected : ∀ i ∈ openArmSupport ends F, s i = true
  · simp only [ite_eq_left hSelected]
    rw [openArm_moment_eq_of_support_marginals ends F d hd X Y hX hY hIX hIY
      (fun i hi ↦ hMarginal i (hSelected i hi))]
  · simp only [ite_eq_right hSelected]

end
end BoseEinstein
