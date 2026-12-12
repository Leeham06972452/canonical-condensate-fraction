import BoseEinstein.WindingHeatSquare

/-!
# Endpoint density after finitely many independent Euclidean steps
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

private theorem measurable_heatStepProduct {α : Type*} [MeasurableSpace α] [AddCommGroup α]
    [MeasurableAdd₂ α] [MeasurableSub₂ α] {K : α → ℝ≥0∞} (hK : Measurable K) (n : ℕ) :
    Measurable (fun p : α × (Fin n → α) ↦
      (∏ i : Fin n, K (p.2 i)) * K (p.1 - ∑ i : Fin n, p.2 i)) := by
  have hP (i : Fin n) : Measurable (fun p : α × (Fin n → α) ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact (Finset.measurable_fun_prod _ (fun i _ ↦ hK.comp (hP i))).mul
    (hK.comp (measurable_fst.sub (Finset.measurable_fun_sum _ (fun i _ ↦ hP i))))

private theorem lintegral_heatStepProduct {α : Type*} [MeasurableSpace α] [AddCommGroup α]
    [MeasurableAdd₂ α] [MeasurableSub₂ α] (μ : Measure α) [SigmaFinite μ]
    {K : ℝ → α → ℝ≥0∞} (hK : ∀ t, Measurable (K t))
    (hConv : ∀ s t : ℝ, 0 < s → 0 < t → ∀ w : α,
      (∫⁻ z, K s z * K t (w - z) ∂μ) = K (s + t) w)
    {t : ℝ} (ht : 0 < t) (n : ℕ) (w : α) :
    (∫⁻ z : Fin n → α, (∏ i : Fin n, K t (z i)) * K t (w - ∑ i : Fin n, z i)
      ∂Measure.pi (fun _ : Fin n ↦ μ)) = K ((n + 1 : ℕ) * t) w := by
  induction n generalizing w with
  | zero => simp [Measure.pi_empty_univ]
  | succ n ih =>
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    let ν := Measure.pi (fun _ : Fin n ↦ μ)
    have hE := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm E
    let F (z : Fin (n + 1) → α) := (∏ i : Fin (n + 1), K t (z i)) * K t (w - ∑ i : Fin (n + 1), z i)
    let G (v : α) (z : Fin n → α) := (∏ i : Fin n, K t (z i)) * K t ((w - v) - ∑ i : Fin n, z i)
    have hG : Measurable (Function.uncurry G) :=
      (measurable_heatStepProduct (hK t) n).comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
    have hF (p : α × (Fin n → α)) : F (E.symm p) = K t p.1 * G p.1 p.2 := by
      have hC : E.symm p = Fin.cons (α := fun _ : Fin (n + 1) ↦ α) p.1 p.2 := by
        simp only [E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
          Fin.insertNth_zero, cast_eq]
      rw [hC]
      dsimp only [F, G]
      rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, sub_add_eq_sub_sub, mul_assoc]
    calc
      _ = ∫⁻ p : α × (Fin n → α), F (E.symm p) ∂μ.prod ν :=
        (hE.lintegral_comp_emb E.symm.measurableEmbedding F).symm
      _ = ∫⁻ a, ∫⁻ z, K t a * G a z ∂ν ∂μ := by
        simp_rw [hF]
        exact lintegral_prod _ (((hK t).comp measurable_fst).mul hG).aemeasurable
      _ = ∫⁻ a, K t a * K ((n + 1 : ℕ) * t) (w - a) ∂μ := by
        apply lintegral_congr
        intro a
        have hGa : Measurable (G a) := hG.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_const_mul _ hGa]
        exact congrArg (fun v ↦ K t a * v) (ih (w - a))
      _ = K (t + (n + 1 : ℕ) * t) w :=
        hConv _ _ ht (mul_pos (Nat.cast_pos.mpr (Nat.zero_lt_succ n)) ht) w
      _ = _ := by
        congr 1
        push_cast
        ring

/-- The free displacement kernel evaluated at the accumulated time of the chain. -/
theorem lintegral_displacementPDF_chain (b : Box) {t : ℝ} (ht : 0 < t) (n : ℕ)
    (w : ConfigurationDisplacement b) :
    (∫⁻ z : Fin n → ConfigurationDisplacement b,
      (∏ i : Fin n, displacementPDF b t (z i)) * displacementPDF b t (w - ∑ i : Fin n, z i)) =
      displacementPDF b ((n + 1 : ℕ) * t) w :=
  lintegral_heatStepProduct volume (measurable_displacementPDF b)
    (fun _ _ hs hu ↦ lintegral_displacementPDF_convolution b hs hu) ht n w

end
end BoseEinstein
