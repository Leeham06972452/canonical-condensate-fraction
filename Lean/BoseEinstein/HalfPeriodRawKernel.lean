import BoseEinstein.HalfPeriodSymmetrizedKernel

/-!
# Symmetry of the labelled heat kernel

The endpoint pair seen by the first branch uses both the labelled kernel
and its bosonic average. The labelled kernel also has an almost-everywhere
symmetric representative.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

noncomputable section

private theorem heatKernelRow_add_ae (b : Box) (v : Interaction) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    ∀ᵐ X ∂(volume : Measure (Configuration b)),
      heatKernelRow b v (add_pos hs ht) X = labelledHeat b v t ht (heatKernelRow b v hs X) := by
  let B := configurationFourierBasis b
  let A := labelledHeat b v t ht
  have h1 : ∀ᵐ X ∂(volume : Measure (Configuration b)), ∀ n : ModeAssignment b.particles,
      labelledHeat b v (s+t) (add_pos hs ht) (B n) X =
        ⟪heatKernelRow b v (add_pos hs ht) X, B n⟫_ℂ :=
    ae_all_iff.mpr (fun n ↦ labelledHeat_ae_inner_heatKernelRow b v (add_pos hs ht) (B n))
  have h2 : ∀ᵐ X ∂(volume : Measure (Configuration b)), ∀ n : ModeAssignment b.particles,
      labelledHeat b v s hs (A (B n)) X = ⟪heatKernelRow b v hs X, A (B n)⟫_ℂ :=
    ae_all_iff.mpr (fun n ↦ labelledHeat_ae_inner_heatKernelRow b v hs (A (B n)))
  filter_upwards [h1, h2] with X h1X h2X
  let f := heatKernelRow b v hs X
  have hsA := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_labelledHeat b v ht)
  have he (n : ModeAssignment b.particles) :
      ⟪heatKernelRow b v (add_pos hs ht) X, B n⟫_ℂ = ⟪A f, B n⟫_ℂ := by
    calc
      _ = labelledHeat b v (s+t) (add_pos hs ht) (B n) X := (h1X n).symm
      _ = labelledHeat b v s hs (A (B n)) X := by rw [labelledHeat_add b v hs ht]; rfl
      _ = ⟪f, A (B n)⟫_ℂ := h2X n
      _ = _ := (hsA f (B n)).symm
  apply B.repr.injective
  apply lp.ext
  funext n
  simp only [HilbertBasis.repr_apply_apply]
  calc
    _ = conj ⟪heatKernelRow b v (add_pos hs ht) X, B n⟫_ℂ := (inner_conj_symm (B n) _).symm
    _ = conj ⟪A f, B n⟫_ℂ := congrArg conj (he n)
    _ = _ := inner_conj_symm (B n) (A f)

theorem interactionKernel_symmetric_ae (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ p ∂EndpointVolume b, interactionKernel b v t p = interactionKernel b v t (p.2, p.1) := by
  let h := t/2
  have hh : 0 < h := half_pos ht
  have he : h+h = t := by dsimp only [h]; ring
  let F (p : LabelledEndpoints b) := ∫ Z : Configuration b,
    interactionKernel b v h (p.1, Z) * interactionKernel b v h (p.2, Z)
  have hF : Measurable F := by
    have m₁ := (measurable_interactionKernel b v h).comp
      ((measurable_fst.fst : Measurable (fun p : LabelledEndpoints b × Configuration b ↦ p.1.1)).prodMk
        measurable_snd)
    have m₂ := (measurable_interactionKernel b v h).comp
      ((measurable_fst.snd : Measurable (fun p : LabelledEndpoints b × Configuration b ↦ p.1.2)).prodMk
        measurable_snd)
    exact (m₁.mul m₂).stronglyMeasurable.integral_prod_right'.measurable
  have hd : interactionKernel b v t =ᵐ[EndpointVolume b] F := by
    rw [← he]
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (measurable_interactionKernel b v (h+h)) hF)).mpr
    filter_upwards [heatKernelRow_add_ae b v hh hh] with X hX
    have hY := labelledHeat_ae_inner_heatKernelRow b v hh (heatKernelRow b v hh X)
    filter_upwards [heatKernelRow_ae b v (add_pos hh hh) X, hY] with Y hraw hY
    apply Complex.ofReal_injective
    rw [← hraw, hX, hY]
    change _ = Complex.ofReal (∫ Z : Configuration b, interactionKernel b v h (X, Z) *
      interactionKernel b v h (Y, Z))
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [heatKernelRow_ae b v hh X, heatKernelRow_ae b v hh Y] with Z hX hY
    rw [RCLike.inner_apply, hX, hY, Complex.conj_ofReal, Complex.ofReal_mul]
  have hswap := (Measure.measurePreserving_swap (μ := volume) (ν := volume) (α := Configuration b)
    (β := Configuration b)).quasiMeasurePreserving.ae hd
  filter_upwards [hd, hswap] with p h₁ h₂
  change interactionKernel b v t (p.2, p.1) = F (p.2, p.1) at h₂
  rw [h₁, h₂]
  simp only [F, mul_comm]

end
end BoseEinstein
