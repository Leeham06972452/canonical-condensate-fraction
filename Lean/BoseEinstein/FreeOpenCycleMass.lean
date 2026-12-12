import BoseEinstein.FreeEndpointKernel
import BoseEinstein.OpenChainIntegral
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The total mass of a free cycle with a cut at one root

Integration over the half-period midpoints replaces pairs of kernels
by their convolution. After cutting the cycle, the product is an open
chain of normalized transitions. Its total mass is one torus volume.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]

def joinedKernel (K : α × α → ℝ≥0∞) (p : α × α) : ℝ≥0∞ :=
  ∫⁻ m, K (m, p.1) * K (m, p.2) ∂μ

private theorem measurable_joinedKernel {K : α × α → ℝ≥0∞} (hK : Measurable K) :
    Measurable (joinedKernel μ K) := by
  have h₁ : Measurable (fun q : (α × α) × α ↦ K (q.2, q.1.1)) :=
    hK.comp (measurable_snd.prodMk measurable_fst.fst)
  have h₂ : Measurable (fun q : (α × α) × α ↦ K (q.2, q.1.2)) :=
    hK.comp (measurable_snd.prodMk measurable_fst.snd)
  exact (h₁.mul h₂).lintegral_prod_right'

private theorem lintegral_joinedKernel {K : α × α → ℝ≥0∞} (hK : Measurable K)
    (hL : ∀ y, (∫⁻ x, K (x, y) ∂μ) = 1) (hR : ∀ x, (∫⁻ y, K (x, y) ∂μ) = 1) (x : α) :
    ∫⁻ y, joinedKernel μ K (x, y) ∂μ = 1 := by
  let F (y m : α) := K (m, x) * K (m, y)
  have hf : Measurable (Function.uncurry F) :=
    (hK.comp (measurable_snd.prodMk measurable_const)).mul
      (hK.comp (measurable_snd.prodMk measurable_fst))
  calc
    _ = ∫⁻ m, ∫⁻ y, F y m ∂μ ∂μ := lintegral_lintegral_swap hf.aemeasurable
    _ = ∫⁻ m, K (m, x) ∂μ := by
      apply lintegral_congr
      intro m
      have hm : Measurable (fun y : α ↦ K (m, y)) :=
        hK.comp (measurable_const.prodMk measurable_id)
      change (∫⁻ y, K (m, x) * K (m, y) ∂μ) = K (m, x)
      rw [lintegral_const_mul _ hm, hR m, mul_one]
    _ = 1 := hL x

private theorem lintegral_snoc (n : ℕ) {f : (Fin (n + 1) → α) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ Y : Fin n → α, ∫⁻ y : α, f (Fin.snoc (α := fun _ ↦ α) Y y) ∂μ
      ∂Measure.pi (fun _ : Fin n ↦ μ)) =
      ∫⁻ Z : Fin (n + 1) → α, f Z ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ) := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) (Fin.last n)
  have hE := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (Fin.last n)).symm E
  let ν : Measure (Fin n → α) := Measure.pi (fun _ ↦ μ)
  let F (p : α × (Fin n → α)) := f (E.symm p)
  have hF : Measurable F := hf.comp E.symm.measurable
  have hS (p : α × (Fin n → α)) : E.symm p = Fin.snoc (α := fun _ ↦ α) p.2 p.1 := by
    simp only [E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_last']
  calc
    _ = ∫⁻ Y, ∫⁻ y, F (y, Y) ∂μ ∂ν := by simp only [F, hS, ν]
    _ = ∫⁻ p, F p ∂μ.prod ν := (lintegral_prod_symm _ hF.aemeasurable).symm
    _ = _ := hE.lintegral_comp_emb E.symm.measurableEmbedding f

/-- Integrating the midpoints joins the two half-period steps at each label. -/
theorem lintegral_openCycle_midpoints {K : α × α → ℝ≥0∞} (hK : Measurable K)
    (n : ℕ) (x : α) (Y : Fin n → α) (y : α) :
    (∫⁻ M : Fin (n + 1) → α, ∏ i : Fin (n + 1),
      K (M i, Fin.cons (α := fun _ ↦ α) x Y i) *
        K (M i, Fin.cons (α := fun _ ↦ α) y Y (finRotate (n + 1) i))
      ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ)) =
      openChainWeight (joinedKernel μ K) x (Fin.snoc (α := fun _ ↦ α) Y y) := by
  let W := joinedKernel μ K
  let G (i : Fin (n + 1)) (m : α) := K (m, Fin.cons (α := fun _ ↦ α) x Y i) *
    K (m, Fin.cons (α := fun _ ↦ α) y Y (finRotate (n + 1) i))
  have hG (i : Fin (n + 1)) : Measurable (G i) :=
    (hK.comp (measurable_id.prodMk measurable_const)).mul (hK.comp (measurable_id.prodMk measurable_const))
  change (∫⁻ M : Fin (n + 1) → α, ∏ i : Fin (n + 1), G i (M i)
    ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ)) = _
  rw [lintegral_fintype_prod_ennreal (fun _ ↦ μ) G hG]
  apply Finset.prod_congr rfl
  intro i _
  have hi :
      Fin.cons (α := fun _ : Fin (n + 2) ↦ α) x (Fin.snoc (α := fun _ ↦ α) Y y) i.castSucc =
        Fin.cons (α := fun _ : Fin (n + 1) ↦ α) x Y i := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc]
  change W (Fin.cons (α := fun _ ↦ α) x Y i,
    Fin.cons (α := fun _ ↦ α) y Y (finRotate (n + 1) i)) =
      W (Fin.cons (α := fun _ : Fin (n + 2) ↦ α) x (Fin.snoc (α := fun _ ↦ α) Y y) i.castSucc,
        Fin.snoc (α := fun _ ↦ α) Y y i)
  rw [hi, Fin.snoc_eq_cons_rotate]

private theorem lintegral_openCycle_normalized {K : α × α → ℝ≥0∞} (hK : Measurable K)
    (hL : ∀ y, (∫⁻ x, K (x, y) ∂μ) = 1) (hR : ∀ x, (∫⁻ y, K (x, y) ∂μ) = 1) (n : ℕ) :
    (∫⁻ x : α, ∫⁻ Y : Fin n → α, ∫⁻ y : α, ∫⁻ M : Fin (n + 1) → α,
      ∏ i : Fin (n + 1),
        K (M i, Fin.cons (α := fun _ ↦ α) x Y i) *
        K (M i, Fin.cons (α := fun _ ↦ α) y Y (finRotate (n + 1) i))
        ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ) ∂μ ∂Measure.pi (fun _ : Fin n ↦ μ) ∂μ) =
      μ univ := by
  let W := joinedKernel μ K
  simp_rw [lintegral_openCycle_midpoints μ hK]
  calc
    _ = ∫⁻ _ : α, (1 : ℝ≥0∞) ∂μ := by
      apply lintegral_congr
      intro x
      have hW : Measurable W := measurable_joinedKernel μ hK
      have hh : Measurable (openChainWeight W (n := n + 1) x) :=
        (measurable_openChainWeight hW (n + 1)).comp (measurable_const.prodMk measurable_id)
      rw [lintegral_snoc μ n hh]
      exact lintegral_openChainWeight μ hW (lintegral_joinedKernel μ hK hL hR) (n + 1) x
    _ = _ := by simp

/-- Removing all interactions from a cycle with a distinguished cut
gives one volume after all its vertices are integrated. -/
theorem lintegral_freeOpenCycle (L : SideLength) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (∫⁻ x : Torus L, ∫⁻ Y : Fin n → Torus L, ∫⁻ y : Torus L, ∫⁻ M : Fin (n + 1) → Torus L,
      ∏ i : Fin (n + 1),
        freeTorusHeatKernel L t (M i) (Fin.cons (α := fun _ ↦ Torus L) x Y i) *
        freeTorusHeatKernel L t (M i) (Fin.cons (α := fun _ ↦ Torus L) y Y (finRotate (n + 1) i))) =
      (volume : Measure (Torus L)) univ :=
  lintegral_openCycle_normalized (volume : Measure (Torus L)) (measurable_freeTorusHeatKernel L t)
    (lintegral_freeTorusHeatKernel_left L ht) (lintegral_freeTorusHeatKernel_right L ht) n

end
end BoseEinstein
