import BoseEinstein.ProductDensities

/-! # Product-volume Fubini for components with varying numbers of vertices -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem lintegral_depFin_prod {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (f : ∀ i, X i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : (∀ i, X i), ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, Measure.pi_empty_univ, mul_one]
  | succ n ih =>
    let E := MeasurableEquiv.piFinSuccAbove X 0
    let ν := Measure.pi (fun j : Fin n ↦ μ j.succ)
    have hE : MeasurePreserving E.symm ((μ 0).prod ν) (Measure.pi μ) :=
      (measurePreserving_piFinSuccAbove μ 0).symm E
    let F (z : ∀ i, X i) := ∏ i, f i (z i)
    have hG : Measurable (fun y : ∀ j : Fin n, X j.succ ↦ ∏ j : Fin n, f j.succ (y j)) :=
      Finset.measurable_fun_prod _ (fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j))
    calc
      _ = ∫⁻ p : X 0 × (∀ j : Fin n, X j.succ), F (E.symm p) ∂(μ 0).prod ν :=
        (hE.lintegral_comp_emb E.symm.measurableEmbedding F).symm
      _ = ∫⁻ p : X 0 × (∀ j : Fin n, X j.succ), f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) ∂(μ 0).prod ν := by
        apply lintegral_congr
        intro p
        simp only [F, E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.prod_univ_succ,
          Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ, Fin.cons_zero]
        rfl
      _ = (∫⁻ x, f 0 x ∂μ 0) * (∏ j : Fin n, ∫⁻ x, f j.succ x ∂μ j.succ) := by
        rw [lintegral_prod_mul (hf 0).aemeasurable hG.aemeasurable,
          ih (fun j ↦ μ j.succ) (fun j ↦ f j.succ) (fun j ↦ hf j.succ)]
      _ = _ := (Fin.prod_univ_succ (fun i : Fin (n + 1) ↦ ∫⁻ x, f i x ∂μ i)).symm

/-- A finite product of component densities factors even when the
underlying component coordinate types depend on the index. -/
theorem lintegral_depFintype_prod {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (f : ∀ i, X i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : (∀ i, X i), ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂μ i := by
  let e := (Fintype.equivFin ι).symm
  let E := MeasurableEquiv.piCongrLeft X e
  let F (z : ∀ i, X i) := ∏ i, f i (z i)
  have h := (measurePreserving_piCongrLeft μ e).lintegral_map_equiv F E
  calc
    _ = ∫⁻ z : (∀ j : Fin (Fintype.card ι), X (e j)), F (E z) ∂Measure.pi (fun j ↦ μ (e j)) := h
    _ = ∫⁻ z : (∀ j : Fin (Fintype.card ι), X (e j)), ∏ j, f (e j) (z j) ∂Measure.pi (fun j ↦ μ (e j)) := by
      apply lintegral_congr
      intro z
      simp only [F, E, ← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    _ = ∏ j : Fin (Fintype.card ι), ∫⁻ x, f (e j) x ∂μ (e j) :=
      lintegral_depFin_prod (fun j ↦ μ (e j)) (fun j ↦ f (e j)) (fun j ↦ hf (e j))
    _ = _ := e.prod_comp (fun i ↦ ∫⁻ x, f i x ∂μ i)

set_option maxHeartbeats 1500000 in
/-- The product law on component blocks is the original flat product
law on their disjoint vertex labels. -/
theorem measurePreserving_piCurry_symm {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (_ : ι) (_ : κ _) ↦ X)).symm
      (Measure.pi fun i : ι ↦ Measure.pi (fun _ : κ i ↦ μ))
      (Measure.pi fun _ : Sigma κ ↦ μ) := by
  let E := MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) ↦ X)
  refine ⟨E.symm.measurable, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  have hmeas : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi hs
  rw [Measure.map_apply E.symm.measurable hmeas]
  have hPre : E.symm ⁻¹' univ.pi s = univ.pi (fun i : ι ↦ univ.pi (fun j : κ i ↦ s ⟨i, j⟩)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, E, MeasurableEquiv.coe_piCurry_symm, Sigma.uncurry]
    exact ⟨fun h i j ↦ h ⟨i,j⟩, fun h ⟨i,j⟩ ↦ h i j⟩
  rw [hPre, Measure.pi_pi]
  simp only [Measure.pi_pi, Fintype.prod_sigma]

/-- The product law tilted by separate component weights is the product
of the component laws tilted by their own weights. -/
theorem withDensity_depPi_prod {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (f : ∀ i, X i → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    (Measure.pi μ).withDensity (fun x ↦ ∏ i, f i (x i)) = Measure.pi (fun i ↦ (μ i).withDensity (f i)) := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  simp_rw [withDensity_apply _ (hs _)]
  exact lintegral_depFintype_prod (fun i ↦ (μ i).restrict (s i)) f hf

end
end BoseEinstein.MarkedSegment
