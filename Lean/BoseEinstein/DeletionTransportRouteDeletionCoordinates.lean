import BoseEinstein.DeletionTransportSiteFubini
import BoseEinstein.HalfPeriodBranchMarginal

/-!
# Coordinates for endpoint deletion of a route

Store the surviving coordinates first and the deleted endpoint second. The
reference product measure in these coordinates permits integration over the
deleted endpoint at each fixed surviving route.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- Split off the first entry of a route, keeping the surviving entries in order. -/
def deletionRouteSplitFirst (m : ℕ) : (Fin (m + 1) → X) ≃ᵐ ((Fin m → X) × X) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) 0).trans MeasurableEquiv.prodComm

/-- Split off the last entry of a route, keeping the surviving entries in order. -/
def deletionRouteSplitLast (m : ℕ) : (Fin (m + 1) → X) ≃ᵐ ((Fin m → X) × X) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) (Fin.last m)).trans
    MeasurableEquiv.prodComm

@[simp] theorem deletionRouteSplitFirst_apply (m : ℕ) (v : Fin (m + 1) → X) :
    deletionRouteSplitFirst m v = (Fin.tail v, v 0) := rfl

@[simp] theorem deletionRouteSplitLast_apply (m : ℕ) (v : Fin (m + 1) → X) :
    deletionRouteSplitLast m v = (Fin.init v, v (Fin.last m)) := by
  change ((fun j : Fin m ↦ v ((Fin.last m).succAbove j)), v (Fin.last m)) = _
  rw [Fin.succAbove_last]
  rfl

@[simp] theorem deletionRouteSplitFirst_symm_apply (m : ℕ) (p : (Fin m → X) × X) :
    (deletionRouteSplitFirst m).symm p = Fin.cons (α := fun _ ↦ X) p.2 p.1 :=
  Fin.insertNth_zero' p.2 p.1

@[simp] theorem deletionRouteSplitLast_symm_apply (m : ℕ) (p : (Fin m → X) × X) :
    (deletionRouteSplitLast m).symm p = Fin.snoc (α := fun _ ↦ X) p.1 p.2 :=
  Fin.insertNth_last' p.2 p.1

theorem measurable_deletionRouteCons (m : ℕ) :
    Measurable (fun p : (Fin m → X) × X ↦ Fin.cons (α := fun _ ↦ X) p.2 p.1) := by
  have h : (fun p : (Fin m → X) × X ↦ Fin.cons (α := fun _ ↦ X) p.2 p.1) =
      ⇑(deletionRouteSplitFirst m).symm := funext fun p ↦ (deletionRouteSplitFirst_symm_apply m p).symm
  rw [h]
  exact (deletionRouteSplitFirst m).symm.measurable

theorem measurable_deletionRouteSnoc (m : ℕ) :
    Measurable (fun p : (Fin m → X) × X ↦ Fin.snoc (α := fun _ ↦ X) p.1 p.2) := by
  have h : (fun p : (Fin m → X) × X ↦ Fin.snoc (α := fun _ ↦ X) p.1 p.2) =
      ⇑(deletionRouteSplitLast m).symm := funext fun p ↦ (deletionRouteSplitLast_symm_apply m p).symm
  rw [h]
  exact (deletionRouteSplitLast m).symm.measurable

variable (μ : Measure X) [SigmaFinite μ]

theorem measurePreserving_deletionRouteSplitFirst (m : ℕ) :
    MeasurePreserving (deletionRouteSplitFirst m) (Measure.pi fun _ : Fin (m + 1) ↦ μ)
      ((Measure.pi fun _ : Fin m ↦ μ).prod μ) :=
  (Measure.measurePreserving_swap (μ := μ) (ν := Measure.pi fun _ : Fin m ↦ μ)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0)

theorem measurePreserving_deletionRouteSplitLast (m : ℕ) :
    MeasurePreserving (deletionRouteSplitLast m) (Measure.pi fun _ : Fin (m + 1) ↦ μ)
      ((Measure.pi fun _ : Fin m ↦ μ).prod μ) :=
  (Measure.measurePreserving_swap (μ := μ) (ν := Measure.pi fun _ : Fin m ↦ μ)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) (Fin.last m))

/-- Integrate the deleted first endpoint at each fixed surviving route. -/
theorem integral_deletionRouteCons (m : ℕ) {F : (Fin (m + 1) → X) → ℝ}
    (hF : Integrable F (Measure.pi fun _ : Fin (m + 1) ↦ μ)) :
    (∫ w, F w ∂(Measure.pi fun _ : Fin (m + 1) ↦ μ)) =
      ∫ v, (∫ z, F (Fin.cons (α := fun _ ↦ X) z v) ∂μ) ∂(Measure.pi fun _ : Fin m ↦ μ) := by
  let split := deletionRouteSplitFirst (X := X) m
  have hInv := (measurePreserving_deletionRouteSplitFirst μ m).symm split
  rw [← hInv.integral_comp' F]
  simpa only [Function.comp_apply, split, deletionRouteSplitFirst_symm_apply] using
    integral_prod (F ∘ split.symm) (hInv.integrable_comp_of_integrable hF)

/-- Integrate the deleted last endpoint at each fixed surviving route. -/
theorem integral_deletionRouteSnoc (m : ℕ) {F : (Fin (m + 1) → X) → ℝ}
    (hF : Integrable F (Measure.pi fun _ : Fin (m + 1) ↦ μ)) :
    (∫ w, F w ∂(Measure.pi fun _ : Fin (m + 1) ↦ μ)) =
      ∫ v, (∫ z, F (Fin.snoc (α := fun _ ↦ X) v z) ∂μ) ∂(Measure.pi fun _ : Fin m ↦ μ) := by
  let split := deletionRouteSplitLast (X := X) m
  have hInv := (measurePreserving_deletionRouteSplitLast μ m).symm split
  rw [← hInv.integral_comp' F]
  simpa only [Function.comp_apply, split, deletionRouteSplitLast_symm_apply] using
    integral_prod (F ∘ split.symm) (hInv.integrable_comp_of_integrable hF)

private theorem map_deletionRouteSurvivor_withDensity (m : ℕ)
    (split : (Fin (m + 1) → X) ≃ᵐ ((Fin m → X) × X))
    (hSplit : MeasurePreserving split (Measure.pi fun _ : Fin (m + 1) ↦ μ)
      ((Measure.pi fun _ : Fin m ↦ μ).prod μ))
    {f : (Fin (m + 1) → X) → ℝ≥0∞} (hf : Measurable f) :
    ((Measure.pi fun _ : Fin (m + 1) ↦ μ).withDensity f).map (Prod.fst ∘ split) =
      (Measure.pi fun _ : Fin m ↦ μ).withDensity (fun v ↦ ∫⁻ z, f (split.symm (v, z)) ∂μ) := by
  have hMeas := hf.comp split.symm.measurable
  have hMap := map_withDensity_comp_of_preserving hSplit hMeas
  have hPull : (f ∘ split.symm) ∘ split = f := by
    funext x
    simp
  rw [hPull] at hMap
  rw [← Measure.map_map measurable_fst split.measurable, hMap, map_fst_withDensity_prod hMeas]
  rfl

/-- Deleting the first endpoint of a weighted route integrates its density over that endpoint. -/
theorem map_finTail_withDensity (m : ℕ) {f : (Fin (m + 1) → X) → ℝ≥0∞} (hf : Measurable f) :
    ((Measure.pi fun _ : Fin (m + 1) ↦ μ).withDensity f).map Fin.tail =
      (Measure.pi fun _ : Fin m ↦ μ).withDensity
        (fun v ↦ ∫⁻ z, f (Fin.cons (α := fun _ ↦ X) z v) ∂μ) := by
  simpa only [Function.comp_def, deletionRouteSplitFirst_apply, deletionRouteSplitFirst_symm_apply] using
    map_deletionRouteSurvivor_withDensity μ m (deletionRouteSplitFirst m)
      (measurePreserving_deletionRouteSplitFirst μ m) hf

/-- Deleting the last endpoint of a weighted route integrates its density over that endpoint. -/
theorem map_finInit_withDensity (m : ℕ) {f : (Fin (m + 1) → X) → ℝ≥0∞} (hf : Measurable f) :
    ((Measure.pi fun _ : Fin (m + 1) ↦ μ).withDensity f).map Fin.init =
      (Measure.pi fun _ : Fin m ↦ μ).withDensity
        (fun v ↦ ∫⁻ z, f (Fin.snoc (α := fun _ ↦ X) v z) ∂μ) := by
  simpa only [Function.comp_def, deletionRouteSplitLast_apply, deletionRouteSplitLast_symm_apply] using
    map_deletionRouteSurvivor_withDensity μ m (deletionRouteSplitLast m)
      (measurePreserving_deletionRouteSplitLast μ m) hf

end
end BoseEinstein
