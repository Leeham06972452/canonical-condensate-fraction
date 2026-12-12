import BoseEinstein.ProductDensities

/-!
# Integrating an open chain of transition kernels

An open chain of normalized kernels has mass one when its start is
fixed. Integrating its start as well leaves one copy of the volume.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The product of transition kernels along a chain starting at one fixed vertex. -/
def openChainWeight {α : Type*} (K : α × α → ℝ≥0∞) {n : ℕ} (x : α) (z : Fin n → α) : ℝ≥0∞ :=
  ∏ i : Fin n, K (Fin.cons (α := fun _ : Fin (n + 1) ↦ α) x z i.castSucc, z i)

theorem measurable_openChainWeight {α : Type*} [MeasurableSpace α]
    {K : α × α → ℝ≥0∞} (hK : Measurable K) (n : ℕ) :
    Measurable (fun p : α × (Fin n → α) ↦ openChainWeight K p.1 p.2) := by
  have hC (j : Fin (n + 1)) :
      Measurable (fun p : α × (Fin n → α) ↦ Fin.cons (α := fun _ : Fin (n + 1) ↦ α) p.1 p.2 j) := by
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simpa only [Fin.cons_zero] using (measurable_fst : Measurable (Prod.fst : α × (Fin n → α) → α))
    · simpa only [Fin.cons_succ, Function.comp_def] using (measurable_pi_apply i).comp
        (measurable_snd : Measurable (Prod.snd : α × (Fin n → α) → Fin n → α))
  exact Finset.measurable_fun_prod _ (fun i _ ↦ hK.comp
    ((hC i.castSucc).prodMk ((measurable_pi_apply i).comp measurable_snd)))

private theorem openChainWeight_succ {α : Type*} (K : α × α → ℝ≥0∞) (n : ℕ) (x : α)
    (z : Fin (n + 1) → α) :
    openChainWeight K x z =
      K (x, z 0) * openChainWeight K (z 0) (fun j : Fin n ↦ z j.succ) := by
  have h : Fin.cons (α := fun _ : Fin (n + 1) ↦ α) (z 0) (fun j : Fin n ↦ z j.succ) = z := Fin.cons_self_tail z
  rw [openChainWeight, Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.castSucc_succ, Fin.cons_succ]
  unfold openChainWeight
  simp only [h]

private theorem lintegral_openChainWeight_first {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] {K : α × α → ℝ≥0∞} (hK : Measurable K) (n : ℕ) (x : α) :
    (∫⁻ z : Fin (n + 1) → α, openChainWeight K x z ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ)) =
      ∫⁻ a, K (x, a) * (∫⁻ z : Fin n → α, openChainWeight K a z ∂Measure.pi (fun _ : Fin n ↦ μ)) ∂μ := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
  have hE := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm E
  let ν : Measure (Fin n → α) := Measure.pi (fun _ : Fin n ↦ μ)
  let F (p : α × (Fin n → α)) := K (x, p.1) * openChainWeight K p.1 p.2
  have hF : Measurable F :=
    (hK.comp (measurable_const.prodMk measurable_fst)).mul (measurable_openChainWeight hK n)
  calc
    _ = ∫⁻ p : α × (Fin n → α), openChainWeight K x (E.symm p) ∂μ.prod ν :=
      (hE.lintegral_comp_emb E.symm.measurableEmbedding (openChainWeight K x)).symm
    _ = ∫⁻ p, F p ∂μ.prod ν := by
      apply lintegral_congr
      intro p
      rw [openChainWeight_succ]
      simp only [F, E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq]
    _ = ∫⁻ a, ∫⁻ z, F (a, z) ∂ν ∂μ := lintegral_prod F hF.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro a
      have hA : Measurable (fun z : Fin n → α ↦ openChainWeight K a z) :=
        (measurable_openChainWeight hK n).comp (measurable_const.prodMk measurable_id)
      change (∫⁻ z, K (x, a) * openChainWeight K a z ∂ν) = _
      exact lintegral_const_mul (K (x, a)) hA

theorem lintegral_openChainWeight {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    {K : α × α → ℝ≥0∞} (hK : Measurable K) (hnorm : ∀ x, (∫⁻ y, K (x, y) ∂μ) = 1)
    (n : ℕ) (x : α) :
    (∫⁻ z : Fin n → α, openChainWeight K x z ∂Measure.pi (fun _ : Fin n ↦ μ)) = 1 := by
  induction n generalizing x with
  | zero =>
    simp only [openChainWeight, Finset.univ_eq_empty, Finset.prod_empty, lintegral_const,
      Measure.pi_empty_univ, mul_one]
  | succ n ih => rw [lintegral_openChainWeight_first μ hK]; simp only [ih, mul_one, hnorm]

/-- A uniform upper bound on the integral of each one-step weight multiplies along a chain. -/
theorem lintegral_openChainWeight_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    {K : α × α → ℝ≥0∞} (hK : Measurable K) {C : ℝ≥0∞}
    (hRow : ∀ x, (∫⁻ y, K (x, y) ∂μ) ≤ C) (n : ℕ) (x : α) :
    (∫⁻ z : Fin n → α, openChainWeight K x z ∂Measure.pi (fun _ : Fin n ↦ μ)) ≤ C ^ n := by
  induction n generalizing x with
  | zero =>
    simp only [openChainWeight, Finset.univ_eq_empty, Finset.prod_empty, lintegral_const,
      Measure.pi_empty_univ, mul_one, pow_zero, le_rfl]
  | succ n ih =>
    rw [lintegral_openChainWeight_first μ hK, pow_succ']
    calc
      _ ≤ ∫⁻ a, K (x, a) * C ^ n ∂μ :=
        lintegral_mono fun a ↦ mul_le_mul_of_nonneg_left (ih a) zero_le
      _ = (∫⁻ a, K (x, a) ∂μ) * C ^ n :=
        lintegral_mul_const _ (hK.comp (measurable_const.prodMk measurable_id))
      _ ≤ _ := mul_le_mul_of_nonneg_right (hRow x) zero_le


private theorem measurable_snoc_const {α : Type*} [MeasurableSpace α] (n : ℕ) (y : α) :
    Measurable (fun z : Fin n → α ↦ Fin.snoc (α := fun _ : Fin (n + 1) ↦ α) z y) := by
  refine measurable_pi_iff.mpr (fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i)
  · simpa only [Fin.snoc_last] using
      (measurable_const : Measurable (fun _ : Fin n → α ↦ y))
  · simpa only [Fin.snoc_castSucc] using (measurable_pi_apply j : Measurable (fun z : Fin n → α ↦ z j))

/-- Integrating the internal vertices of a chain applies the kernel at the sum of the step times. -/
theorem lintegral_openChainWeight_snoc {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] {K : ℝ → α × α → ℝ≥0∞}
    (hK : ∀ t, Measurable (K t))
    (hcomp : ∀ s t : ℝ, 0 < s → 0 < t → ∀ x y,
      (∫⁻ a, K s (x, a) * K t (a, y) ∂μ) = K (s + t) (x, y))
    {t : ℝ} (ht : 0 < t) (n : ℕ) (x y : α) :
    (∫⁻ z : Fin n → α, openChainWeight (K t) x
        (Fin.snoc (α := fun _ : Fin (n + 1) ↦ α) z y) ∂Measure.pi (fun _ : Fin n ↦ μ)) =
      K ((n + 1 : ℕ) * t) (x, y) := by
  induction n generalizing x with
  | zero =>
    simp [openChainWeight, Fin.snoc_zero]
  | succ n ih =>
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    have hE := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm E
    let ν : Measure (Fin n → α) := Measure.pi (fun _ ↦ μ)
    let F (a : α) (w : Fin n → α) := openChainWeight (K t) a
      (Fin.snoc (α := fun _ : Fin (n + 1) ↦ α) w y)
    have hF : Measurable (Function.uncurry F) := (measurable_openChainWeight (hK t) (n + 1)).comp
      (measurable_fst.prodMk ((measurable_snoc_const n y).comp measurable_snd))
    let G (z : Fin (n + 1) → α) := openChainWeight (K t) x
      (Fin.snoc (α := fun _ : Fin (n + 2) ↦ α) z y)
    have hG (p : α × (Fin n → α)) : G (E.symm p) = K t (x, p.1) * F p.1 p.2 := by
      change openChainWeight (K t) x (Fin.snoc (α := fun _ : Fin (n + 2) ↦ α) (E.symm p) y) = _
      rw [openChainWeight_succ]
      have h₀ : E.symm p = Fin.cons (α := fun _ : Fin (n + 1) ↦ α) p.1 p.2 := by
        simp only [E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, Fin.insertNth_zero, cast_eq]
      rw [h₀, Fin.snoc_apply_zero, Fin.cons_zero]
      have hS : (fun j : Fin (n + 1) ↦ Fin.snoc
          (α := fun _ : Fin (n + 2) ↦ α) (Fin.cons (α := fun _ : Fin (n + 1) ↦ α) p.1 p.2) y j.succ) =
          Fin.snoc (α := fun _ : Fin (n + 1) ↦ α) p.2 y := by
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
        · rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.cons_succ, Fin.snoc_castSucc]
      rw [hS]
    have hH : Measurable (fun p : α × (Fin n → α) ↦ K t (x, p.1) * F p.1 p.2) :=
      ((hK t).comp (measurable_const.prodMk measurable_fst)).mul hF
    calc
      _ = ∫⁻ p : α × (Fin n → α), G (E.symm p) ∂μ.prod ν :=
        (hE.lintegral_comp_emb E.symm.measurableEmbedding G).symm
      _ = ∫⁻ a, ∫⁻ w, K t (x, a) * F a w ∂ν ∂μ := by
        simp_rw [hG]
        exact lintegral_prod _ hH.aemeasurable
      _ = ∫⁻ a, K t (x, a) * K ((n + 1 : ℕ) * t) (a, y) ∂μ := by
        apply lintegral_congr
        intro a
        have hA : Measurable (F a) := hF.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_const_mul _ hA]
        exact congrArg (fun w ↦ K t (x, a) * w) (ih a)
      _ = K (t + (n + 1 : ℕ) * t) (x, y) :=
        hcomp _ _ ht (mul_pos (Nat.cast_pos.mpr (Nat.zero_lt_succ n)) ht) x y
      _ = _ := by
        congr 1
        push_cast
        ring

end
end BoseEinstein
