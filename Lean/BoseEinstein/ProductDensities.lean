import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Products of nonnegative densities

The lower integral of a product of one-coordinate functions factors.
This identifies product Gaussian densities and lets winding sums
factor over the finitely many directions.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem lintegral_fin_prod {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ : Fin n → Measure X) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin n → X, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, Measure.pi_empty_univ, mul_one]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0
    have hE := (measurePreserving_piFinSuccAbove μ 0).symm e
    let F (z : Fin (n + 1) → X) := ∏ i, f i (z i)
    calc
      _ = ∫⁻ p : X × (Fin n → X), f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)
          ∂(μ 0).prod (Measure.pi (fun j : Fin n ↦ μ j.succ)) := by
        have h := hE.lintegral_map_equiv F e.symm
        change (∫⁻ z, F z ∂Measure.pi μ) =
          ∫⁻ p : X × (Fin n → X), f 0 p.1 * (∏ j : Fin n, f j.succ (p.2 j))
            ∂(μ 0).prod (Measure.pi (fun j : Fin n ↦ μ j.succ))
        rw [h]
        apply lintegral_congr
        intro p
        simp only [F, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.prod_univ_succ,
          Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ, Fin.cons_zero, cast_eq]
      _ = (∫⁻ x, f 0 x ∂μ 0) * (∏ j : Fin n, ∫⁻ x, f j.succ x ∂μ j.succ) := by
        have hG : Measurable (fun y : Fin n → X ↦ ∏ j : Fin n, f j.succ (y j)) :=
          Finset.measurable_fun_prod _ (fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j))
        rw [lintegral_prod_mul (hf 0).aemeasurable hG.aemeasurable,
          ih (fun j ↦ μ j.succ) (fun j ↦ f j.succ) (fun j ↦ hf j.succ)]
      _ = _ := (Fin.prod_univ_succ (fun i : Fin (n + 1) ↦ ∫⁻ x, f i x ∂μ i)).symm

theorem lintegral_fintype_prod_ennreal {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μ : ι → Measure X) [∀ i, SigmaFinite (μ i)] (f : ι → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : ι → X, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂μ i := by
  let e := (Fintype.equivFin ι).symm
  let E := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ X) e
  let F (z : ι → X) := ∏ i, f i (z i)
  have h := (measurePreserving_piCongrLeft μ e).lintegral_map_equiv F E
  calc
    _ = ∫⁻ z : Fin (Fintype.card ι) → X, F (E z) ∂Measure.pi (fun j ↦ μ (e j)) := h
    _ = ∫⁻ z : Fin (Fintype.card ι) → X, ∏ j, f (e j) (z j) ∂Measure.pi (fun j ↦ μ (e j)) := by
      apply lintegral_congr
      intro z
      simp only [F, E, ← e.prod_comp, MeasurableEquiv.coe_piCongrLeft,
        Equiv.piCongrLeft_apply_apply]
    _ = ∏ j : Fin (Fintype.card ι), ∫⁻ x, f (e j) x ∂μ (e j) :=
      lintegral_fin_prod (fun j ↦ μ (e j)) (fun j ↦ f (e j)) (fun j ↦ hf (e j))
    _ = _ := e.prod_comp (fun i ↦ ∫⁻ x, f i x ∂μ i)

theorem prodMeasure_withDensity_eq {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μ : ι → Measure X) [∀ i, SigmaFinite (μ i)] (f : ι → X → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i ↦ (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun x ↦ ∏ i, f i (x i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  simp_rw [withDensity_apply _ (hs _)]
  exact lintegral_fintype_prod_ennreal (fun i ↦ (μ i).restrict (s i)) f hf

theorem tsum_fintype_prod_ennreal {ι X : Type*} [Fintype ι] [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (f : ι → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∑' x : ι → X, ∏ i, f i (x i)) = ∏ i, ∑' x, f i x := by
  have h : Measure.pi (fun _ : ι ↦ (Measure.count : Measure X)) =
      (Measure.count : Measure (ι → X)) := by
    apply Measure.ext_of_singleton
    intro x
    simp
  have hh := lintegral_fintype_prod_ennreal (fun _ : ι ↦ (Measure.count : Measure X)) f hf
  simpa only [h, lintegral_count] using hh

end
end BoseEinstein
