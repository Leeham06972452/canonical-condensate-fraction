import BoseEinstein.CanonicalColdGramComponents

/-! # Joint endpoint marginals of strings on their original vertex arrays -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {X : Type*} [MeasurableSpace X]

private def gramStringSplit (n : ℕ) :
    (Fin (n + 2) → X) ≃ᵐ (X × X) × (Fin n → X) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ X) 0).trans
    (((MeasurableEquiv.refl X).prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) (Fin.last n))).trans
      MeasurableEquiv.prodAssoc.symm)

private theorem gramStringSplit_symm_apply (n : ℕ) (p : (X × X) × (Fin n → X)) :
    (gramStringSplit n).symm p = gramStringVertices p.1.1 p.2 p.1.2 := by
  let A := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ X) 0
  let B := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) (Fin.last n)
  have hA (q : X × (Fin (n + 1) → X)) : A.symm q = Fin.cons (α := fun _ ↦ X) q.1 q.2 := by
    simp only [A, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
      Fin.insertNth_zero, cast_eq]
  have hB (q : X × (Fin n → X)) : B.symm q = Fin.snoc (α := fun _ ↦ X) q.2 q.1 := by
    simp only [B, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
      Fin.insertNth_last, cast_eq]
  change A.symm (p.1.1, B.symm (p.1.2, p.2)) = _
  rw [hA, hB]
  rfl

private theorem measurePreserving_gramStringSplit (μ : Measure X) [SigmaFinite μ] (n : ℕ) :
    MeasurePreserving (gramStringSplit n)
      (Measure.pi fun _ : Fin (n + 2) ↦ μ) ((μ.prod μ).prod (Measure.pi fun _ : Fin n ↦ μ)) := by
  exact ((measurePreserving_prodAssoc μ μ (Measure.pi fun _ : Fin n ↦ μ)).symm).comp
    (((MeasurePreserving.id μ).prod (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (Fin.last n))).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) ↦ μ) 0))

set_option maxHeartbeats 1600000 in
/-- Jointly retaining the first and last vertex integrates the string
to its true two-ended kernel. No independent replacement of the end
positions is required. -/
theorem lintegral_gramStringWeight_endpoint_test (μ : Measure X) [SigmaFinite μ]
    (U : X × X → ℝ≥0∞) (hU : Measurable U) (n : ℕ)
    {F : X × X → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z : Fin (n + 2) → X, F (z 0, z (Fin.last (n + 1))) *
      (∏ i : Fin (n + 1), U (z i.castSucc, z i.succ)) ∂Measure.pi (fun _ : Fin (n + 2) ↦ μ)) =
      ∫⁻ p, F p * kernelPower μ U n p ∂μ.prod μ := by
  let E := gramStringSplit n (X := X)
  let ν := Measure.pi (fun _ : Fin n ↦ μ)
  let J (z : Fin (n + 2) → X) :=
    F (z 0, z (Fin.last (n + 1))) * (∏ i : Fin (n + 1), U (z i.castSucc, z i.succ))
  let G (p : (X × X) × (Fin n → X)) := gramStringWeight U n p.1.1 p.2 p.1.2
  have hG : Measurable G := (measurable_gramStringWeight U hU n).comp
    (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
  have hJ (p : (X × X) × (Fin n → X)) : J (E.symm p) = F p.1 * G p := by
    have hE : E.symm p = gramStringVertices p.1.1 p.2 p.1.2 := gramStringSplit_symm_apply n p
    rw [hE]
    simp only [J, G, gramStringWeight, gramStringVertices, Fin.cons_zero, ← Fin.succ_last,
      Fin.cons_succ, Fin.snoc_last]
  have hE := (measurePreserving_gramStringSplit μ n).symm E
  calc
    _ = ∫⁻ p, J (E.symm p) ∂(μ.prod μ).prod ν := (hE.lintegral_comp_emb E.symm.measurableEmbedding J).symm
    _ = ∫⁻ p : X × X, ∫⁻ z, F p * G (p, z) ∂ν ∂μ.prod μ := by
      simp_rw [hJ]
      exact lintegral_prod _ ((hF.comp measurable_fst).mul hG).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro p
      have hGp : Measurable (fun z : Fin n → X ↦ G (p, z)) := hG.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul _ hGp]
      exact congrArg (F p * ·) (lintegral_gramStringWeight_eq_kernelPower μ U hU n p.1 p.2)

/-- The push-forward of the weighted flat string volume to its two
physical endpoint positions. -/
theorem map_gramStringWeight_endpoints (μ : Measure X) [SigmaFinite μ]
    (U : X × X → ℝ≥0∞) (hU : Measurable U) (n : ℕ) :
    ((Measure.pi (fun _ : Fin (n + 2) ↦ μ)).withDensity
      (fun z ↦ ∏ i : Fin (n + 1), U (z i.castSucc, z i.succ))).map
        (fun z ↦ (z 0, z (Fin.last (n + 1)))) =
      (μ.prod μ).withDensity (kernelPower μ U n) := by
  let E (z : Fin (n + 2) → X) := (z 0, z (Fin.last (n + 1)))
  let G (z : Fin (n + 2) → X) := ∏ i : Fin (n + 1), U (z i.castSucc, z i.succ)
  have hE : Measurable E := (measurable_pi_apply 0).prodMk (measurable_pi_apply (Fin.last (n + 1)))
  have hG : Measurable G := Finset.measurable_fun_prod _ fun i _ ↦
    hU.comp ((measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ))
  apply Measure.ext
  intro s hs
  let F : X × X → ℝ≥0∞ := s.indicator fun _ ↦ 1
  have hF : Measurable F := measurable_const.indicator hs
  change (((Measure.pi (fun _ : Fin (n + 2) ↦ μ)).withDensity G).map E) s =
    ((μ.prod μ).withDensity (kernelPower μ U n)) s
  rw [Measure.map_apply hE hs, withDensity_apply _ (hE hs), withDensity_apply _ hs,
    ← lintegral_indicator (hE hs), ← lintegral_indicator hs]
  have hL (x : Fin (n + 2) → X) : (E ⁻¹' s).indicator G x = F (E x) * G x := by
    by_cases hx : E x ∈ s <;> simp [F, hx, Set.indicator]
  have hR (p : X × X) : s.indicator (kernelPower μ U n) p = F p * kernelPower μ U n p := by
    by_cases hp : p ∈ s <;> simp [F, hp, Set.indicator]
  simp_rw [hL, hR]
  exact lintegral_gramStringWeight_endpoint_test μ U hU n hF

end
end BoseEinstein.MarkedSegment
