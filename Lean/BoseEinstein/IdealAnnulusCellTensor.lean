import BoseEinstein.IdealAnnulusPeriodicCell
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Tensor products over groups of labelled particles

Regrouping the labelled coordinates by their cells preserves product
volume. The tensor wave and each Cartesian derivative have the
corresponding factored integrals.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped BigOperators

noncomputable section

private theorem measurePreserving_piCurry {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] {X : Type*} [MeasurableSpace X] (μ : ∀ i, κ i → Measure X)
    [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun i (_ : κ i) ↦ X))
      (Measure.pi (fun p : Σ i, κ i ↦ μ p.1 p.2))
      (Measure.pi (fun i ↦ Measure.pi (μ i))) := by
  let e := MeasurableEquiv.piCurry (fun i (_ : κ i) ↦ X)
  have h : MeasurePreserving e.symm (Measure.pi (fun i ↦ Measure.pi (μ i)))
      (Measure.pi (fun p : Σ i, κ i ↦ μ p.1 p.2)) := by
    refine ⟨e.symm.measurable, (Measure.pi_eq (μ := fun p : Σ i, κ i ↦ μ p.1 p.2) (fun s _ ↦ ?_)).symm⟩
    rw [MeasurableEquiv.map_apply]
    have heq : e.symm ⁻¹' univ.pi s =
        univ.pi (fun i ↦ univ.pi (fun j ↦ s ⟨i, j⟩)) := by
      ext f
      simp only [mem_preimage, mem_univ_pi, e, MeasurableEquiv.coe_piCurry_symm, Sigma.uncurry]
      exact ⟨fun h i j ↦ h ⟨i, j⟩, fun h ⟨i, j⟩ ↦ h i j⟩
    rw [heq, Measure.pi_pi]
    simp only [Measure.pi_pi, Fintype.prod_sigma]
  exact h.symm

/-- Regroup the positions of individual labels as local configurations
in each occupied cell. -/
def cellGroupedCoordinates {ι α : Type*} {κ : α → Type*} (e : ι ≃ Σ j, κ j)
    (X : Type*) [MeasurableSpace X] : (ι → X) ≃ᵐ (∀ j, κ j → X) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Σ j, κ j ↦ X) e).trans
    (MeasurableEquiv.piCurry (fun j (_ : κ j) ↦ X))

@[simp]
theorem cellGroupedCoordinates_apply {ι α : Type*} {κ : α → Type*} (e : ι ≃ Σ j, κ j)
    {X : Type*} [MeasurableSpace X] (x : ι → X) (j : α) (i : κ j) :
    cellGroupedCoordinates e X x j i = x (e.symm ⟨j, i⟩) := by
  simp only [cellGroupedCoordinates, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCurry,
    Sigma.curry, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]

theorem measurePreserving_cellGroupedCoordinates {ι α : Type*} [Fintype ι] [Fintype α]
    {κ : α → Type*} [∀ j, Fintype (κ j)] (e : ι ≃ Σ j, κ j)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (cellGroupedCoordinates e X) (Measure.pi (fun _ : ι ↦ μ))
      (Measure.pi (fun j : α ↦ Measure.pi (fun _ : κ j ↦ μ))) :=
  (measurePreserving_piCurry (fun _ _ ↦ μ)).comp (measurePreserving_piCongrLeft (fun _ : Σ j, κ j ↦ μ) e)

/-- Product integration over the cells agrees with integration in the
original labelled coordinates. -/
theorem integral_cellGrouped_mul {ι α : Type*} [Fintype ι] [Fintype α]
    {κ : α → Type*} [∀ j, Fintype (κ j)] (e : ι ≃ Σ j, κ j)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (f : ∀ j, (κ j → X) → ℝ) :
    (∫ x : ι → X, ∏ j, f j (fun i ↦ x (e.symm ⟨j, i⟩)) ∂Measure.pi (fun _ ↦ μ)) =
      ∏ j, ∫ y : κ j → X, f j y ∂Measure.pi (fun _ ↦ μ) := by
  have hp := measurePreserving_cellGroupedCoordinates e μ
  have h := hp.integral_comp' (fun x : ∀ j, κ j → X ↦ ∏ j, f j (x j))
  simpa only [Function.comp_apply, funext (cellGroupedCoordinates_apply e _ _),
    integral_fintype_prod_eq_prod] using h

/-- Restricting each label to the region of its assigned cell does not
change product integration in the grouped coordinates. -/
theorem integral_cellGrouped_mul_restrict {ι α : Type*} [Fintype ι] [Fintype α]
    {κ : α → Type*} [∀ j, Fintype (κ j)] (e : ι ≃ Σ j, κ j)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (C : α → Set X) (f : ∀ j, (κ j → X) → ℝ) :
    (∫ x in univ.pi (fun i ↦ C (e i).1),
      ∏ j, f j (fun i ↦ x (e.symm ⟨j, i⟩)) ∂Measure.pi (fun _ ↦ μ)) =
      ∏ j, ∫ y in univ.pi (fun _ : κ j ↦ C j), f j y ∂Measure.pi (fun _ ↦ μ) := by
  let μj (j : α) := μ.restrict (C j)
  let T := cellGroupedCoordinates e X
  have hp : MeasurePreserving T (Measure.pi (fun i ↦ μj (e i).1))
      (Measure.pi (fun j ↦ Measure.pi (fun _ : κ j ↦ μj j))) :=
    (measurePreserving_piCurry (fun j (_ : κ j) ↦ μj j)).comp
      (measurePreserving_piCongrLeft (fun p : Σ j, κ j ↦ μj p.1) e)
  have h := hp.integral_comp' (fun x : ∀ j, κ j → X ↦ ∏ j, f j (x j))
  simp_rw [Measure.restrict_pi_pi]
  simpa only [T, Function.comp_apply, funext (cellGroupedCoordinates_apply e _ _),
    integral_fintype_prod_eq_prod, μj] using h

end
end BoseEinstein
