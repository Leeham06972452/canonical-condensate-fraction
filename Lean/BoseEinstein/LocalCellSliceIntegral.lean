import BoseEinstein.LocalCellSelection
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrating a selected partner over the distinguished coordinate
-/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped Classical

noncomputable section

/-- Removing one coordinate gives the ordinary product integral over the
remaining coordinates and the distinguished coordinate. -/
theorem localCell_integral_insertNth {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {n : ℕ} (i : Fin (n + 1))
    (F : (Fin (n + 1) → X) → ℝ) (hF : Integrable F (Measure.pi (fun _ ↦ μ))) :
    ((∫ z, F z ∂Measure.pi (fun _ ↦ μ)) =
      ∫ R, (∫ x, F (i.insertNth x R) ∂μ) ∂Measure.pi (fun _ : Fin n ↦ μ)) ∧
      Integrable (fun R ↦ ∫ x, F (i.insertNth x R) ∂μ) (Measure.pi (fun _ : Fin n ↦ μ)) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) i).symm
  let ν : Measure (Fin n → X) := Measure.pi (fun _ ↦ μ)
  have hE : MeasurePreserving e (μ.prod ν) (Measure.pi (fun _ ↦ μ)) :=
    (measurePreserving_piFinSuccAbove (fun _ ↦ μ) i).symm e.symm
  have hComp : Integrable (fun z : X × (Fin n → X) ↦ F (e z)) (μ.prod ν) :=
    hE.integrable_comp_of_integrable hF
  have hIns (x : X) (R : Fin n → X) : e (x, R) = i.insertNth x R := by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
  constructor
  · rw [← hE.integral_comp' F, integral_prod_symm _ hComp]
    simp only [hIns, ν]
  · simpa only [hIns] using hComp.integral_prod_right

/-- A cell restriction on the distinguished coordinate becomes the set
integral over that cell for each remaining configuration. -/
theorem localCell_setIntegral_insertNth {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {n : ℕ} (i : Fin (n + 1))
    {Q : Set X} (hQ : MeasurableSet Q)
    (F : (Fin (n + 1) → X) → ℝ) (hF : Integrable F (Measure.pi (fun _ ↦ μ))) :
    ((∫ z, if z i ∈ Q then F z else 0 ∂Measure.pi (fun _ ↦ μ)) =
      ∫ R, (∫ x in Q, F (i.insertNth x R) ∂μ) ∂Measure.pi (fun _ : Fin n ↦ μ)) ∧
      Integrable (fun R ↦ ∫ x in Q, F (i.insertNth x R) ∂μ) (Measure.pi (fun _ : Fin n ↦ μ)) := by
  let S := {z : Fin (n + 1) → X | z i ∈ Q}
  have hS : MeasurableSet S := (measurable_pi_apply i) hQ
  have h := localCell_integral_insertNth i (S.indicator F) (hF.indicator hS)
  have hInt (R : Fin n → X) :
      (∫ x, S.indicator F (i.insertNth x R) ∂μ) = ∫ x in Q, F (i.insertNth x R) ∂μ := by
    rw [← integral_indicator hQ]
    refine integral_congr_ae (Eventually.of_forall (fun x ↦ ?_))
    simp only [Set.indicator, S, mem_ofPred_eq, Fin.insertNth_apply_same]
  have h' : ((∫ z, S.indicator F z ∂Measure.pi (fun _ ↦ μ)) =
      ∫ R, (∫ x in Q, F (i.insertNth x R) ∂μ) ∂Measure.pi (fun _ : Fin n ↦ μ)) ∧
      Integrable (fun R ↦ ∫ x in Q, F (i.insertNth x R) ∂μ) (Measure.pi (fun _ : Fin n ↦ μ)) := by
    simpa only [hInt] using h
  simpa only [Set.indicator, S, mem_ofPred_eq] using h'

/-- The selected partner is determined by the other particles. Selecting it
commutes with integration of the distinguished coordinate over the cell. -/
theorem localCell_partnerChargeIntegral_eq_slice {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {n : ℕ} (i : Fin (n + 1))
    (x₀ : X) {Q : Set X} (hQ : MeasurableSet Q)
    (W : Fin (n + 1) → (Fin (n + 1) → X) → ℝ) (hW : ∀ j, Integrable (W j) (Measure.pi (fun _ ↦ μ))) :
    let F (z : Fin (n + 1) → X) := if z i ∈ Q then
      (selectedCellPartner (localCellLabels Q z) i).elim 0 (fun j ↦ W j z) else 0
    let G (R : Fin n → X) := (selectedCellPartner (localCellLabels Q (i.insertNth x₀ R)) i).elim 0
      (fun j ↦ ∫ x in Q, W j (i.insertNth x R) ∂μ)
    ((∫ z, F z ∂Measure.pi (fun _ ↦ μ)) = ∫ R, G R ∂Measure.pi (fun _ : Fin n ↦ μ)) ∧
      Integrable G (Measure.pi (fun _ : Fin n ↦ μ)) := by
  let F (z : Fin (n + 1) → X) := if z i ∈ Q then
      (selectedCellPartner (localCellLabels Q z) i).elim 0 (fun j ↦ W j z) else 0
  let G (R : Fin n → X) := (selectedCellPartner (localCellLabels Q (i.insertNth x₀ R)) i).elim 0
      (fun j ↦ ∫ x in Q, W j (i.insertNth x R) ∂μ)
  have hF : Integrable F (Measure.pi (fun _ ↦ μ)) := integrable_localCellPartnerCharge hQ i W hW
  have h := localCell_integral_insertNth i F hF
  have hSection (R : Fin n → X) : (∫ x, F (i.insertNth x R) ∂μ) = G R := by
    simp only [F, Fin.insertNth_apply_same, localCellPartner_insertNth_eq Q i R _ x₀, G]
    cases hSel : selectedCellPartner (localCellLabels Q (i.insertNth x₀ R)) i with
    | none => simp
    | some j =>
      change (∫ x, if x ∈ Q then W j (i.insertNth x R) else 0 ∂μ) =
        ∫ x in Q, W j (i.insertNth x R) ∂μ
      simpa only [Set.indicator] using integral_indicator (μ := μ) (f := fun x ↦ W j (i.insertNth x R)) hQ
  simpa only [hSection] using h

end
end BoseEinstein
