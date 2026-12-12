import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Single-site sections of a finite product law

Separate a selected coordinate from its exterior coordinates and integrate
the selected site first under the finite product law.
-/

namespace BoseEinstein

open MeasureTheory

noncomputable section

variable {I X : Type*} [DecidableEq I]

/-- Reassemble a configuration by inserting a value at the selected site. -/
def deletionSiteInsert (i : I) (rest : {j : I // j ≠ i} → X) (x : X) (j : I) : X :=
  if hj : j ≠ i then rest ⟨j, hj⟩ else x

@[simp] theorem deletionSiteInsert_self (i : I) (rest : {j : I // j ≠ i} → X) (x : X) :
    deletionSiteInsert i rest x i = x := by
  simp [deletionSiteInsert]

@[simp] theorem deletionSiteInsert_of_ne (i : I) (rest : {j : I // j ≠ i} → X) (x : X)
    {j : I} (hj : j ≠ i) :
    deletionSiteInsert i rest x j = rest ⟨j, hj⟩ := by
  simp [deletionSiteInsert, hj]

theorem deletionSiteInsert_update (i : I) (rest : {j : I // j ≠ i} → X) (x y : X) :
    Function.update (deletionSiteInsert i rest x) i y = deletionSiteInsert i rest y := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [hj]

variable [MeasurableSpace X]

/-- An exterior configuration together with the selected value describes
the full configuration. -/
def deletionSiteSplit (i : I) : (I → X) ≃ᵐ (({j : I // j ≠ i} → X) × X) where
  toFun v := (fun j ↦ v j, v i)
  invFun p := deletionSiteInsert i p.1 p.2
  left_inv v := by
    funext j
    by_cases hj : j = i
    · subst j
      exact deletionSiteInsert_self i (fun j ↦ v j) (v i)
    · exact deletionSiteInsert_of_ne i (fun j ↦ v j) (v i) hj
  right_inv p := Prod.ext
    (funext fun j ↦ deletionSiteInsert_of_ne i p.1 p.2 j.property)
    (deletionSiteInsert_self i p.1 p.2)
  measurable_toFun := (Measurable.of_eval
    (fun j : {j : I // j ≠ i} ↦ measurable_pi_apply (X := fun _ : I ↦ X) j.val)).prodMk
    (measurable_pi_apply i)
  measurable_invFun := Measurable.of_eval fun j ↦ by
    change Measurable (fun p : ({k : I // k ≠ i} → X) × X ↦ deletionSiteInsert i p.1 p.2 j)
    by_cases hj : j = i
    · subst j
      simpa only [deletionSiteInsert_self] using
        (measurable_snd : Measurable (Prod.snd : (({j : I // j ≠ i} → X) × X) → X))
    · simp only [deletionSiteInsert_of_ne i _ _ hj]
      exact (measurable_pi_apply (X := fun _ : {k : I // k ≠ i} ↦ X) ⟨j, hj⟩).comp
        (measurable_fst (β := X))

variable [Fintype I]

/-- The exterior and selected site retain their product law after splitting. -/
theorem measurePreserving_deletionSiteSplit (μ : Measure X) [IsFiniteMeasure μ] (i : I) :
    MeasurePreserving (deletionSiteSplit (X := X) i) (Measure.pi fun _ : I ↦ μ)
      ((Measure.pi fun _ : {j : I // j ≠ i} ↦ μ).prod μ) := by
  let site : Unique {j : I // j = i} :=
    ⟨⟨⟨i, rfl⟩⟩, fun j ↦ Subtype.ext j.property⟩
  have hSplit := measurePreserving_piEquivPiSubtypeProd (fun _ : I ↦ μ) (fun j ↦ j = i)
  have hSite := @measurePreserving_funUnique X _ μ {j : I // j = i} site
  have hFintype : Subtype.fintype (fun j : I ↦ j = i) =
      @Unique.fintype {j : I // j = i} site := Subsingleton.elim _ _
  rw [hFintype] at hSplit
  have hSwap := Measure.measurePreserving_swap
    (μ := μ) (ν := Measure.pi fun _ : {j : I // j ≠ i} ↦ μ)
  exact hSwap.comp ((hSite.prod (MeasurePreserving.id
    (Measure.pi fun _ : {j : I // j ≠ i} ↦ μ))).comp hSplit)

/-- Integrate over the selected site at fixed exterior positions before
integrating over the exterior. -/
theorem integral_deletionSiteInsert (μ : Measure X) [IsFiniteMeasure μ] (i : I)
    {F : (I → X) → ℝ} (hF : Integrable F (Measure.pi fun _ : I ↦ μ)) :
    (∫ v, F v ∂(Measure.pi fun _ : I ↦ μ)) =
      ∫ rest, (∫ x, F (deletionSiteInsert i rest x) ∂μ)
        ∂(Measure.pi fun _ : {j : I // j ≠ i} ↦ μ) := by
  let split := deletionSiteSplit (X := X) i
  have hInv := (measurePreserving_deletionSiteSplit μ i).symm split
  rw [← hInv.integral_comp' F]
  exact integral_prod (F ∘ split.symm) (hInv.integrable_comp_of_integrable hF)

end
end BoseEinstein
