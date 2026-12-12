import BoseEinstein.HalfPeriodExchangeability

/-!
# Inserting two labelled heat buffers into a bosonic endpoint kernel
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1000000 in
private theorem symmetrizedKernelProduct_eq_labelled_left (b : Box) (v : Interaction) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (X Y : Configuration b) :
    symmetrizedKernelProduct b v s t (X, Y) =
      ∫ Z, interactionKernel b v s (X, Z) * symmetrizedHeatKernel b v t (Y, Z) := by
  let P := Equiv.Perm (Fin b.particles)
  let μ := (volume : Measure (Configuration b))
  let F (σ : P) (Z : Configuration b) :=
    interactionKernel b v s (X, relabelConfiguration b σ Z) * symmetrizedHeatKernel b v t (Y, Z)
  let G (Z : Configuration b) := interactionKernel b v s (X, Z) * symmetrizedHeatKernel b v t (Y, Z)
  obtain ⟨M, hM, hBound⟩ := interactionKernel_bounded b v hs
  obtain ⟨N, hN, hSym⟩ := symmetrizedHeatKernel_bounded b v ht
  have hF (σ : P) : Measurable (F σ) :=
    ((measurable_interactionKernel b v s).comp
      (measurable_const.prodMk (relabelConfiguration b σ).measurable)).mul
        ((measurable_symmetrizedHeatKernel b v t).comp (measurable_const.prodMk measurable_id))
  have hInt (σ : P) : Integrable (F σ) μ := by
    apply (integrable_const (M * N)).mono' (hF σ).aestronglyMeasurable
    refine Eventually.of_forall (fun Z ↦ ?_)
    have h₁ := interactionKernel_nonneg b v s (X, relabelConfiguration b σ Z)
    have h₂ := symmetrizedHeatKernel_nonneg b v t (Y, Z)
    change ‖interactionKernel b v s (X, relabelConfiguration b σ Z) *
      symmetrizedHeatKernel b v t (Y, Z)‖ ≤ M * N
    rw [Real.norm_of_nonneg (mul_nonneg h₁ h₂)]
    exact mul_le_mul (hBound _) (hSym _) h₂ hM
  have hPerm (σ : P) : ∫ Z, F σ Z ∂μ = ∫ Z, G Z ∂μ := by
    have h := (measurePreserving_relabelConfiguration b σ).integral_comp
      (relabelConfiguration b σ).measurableEmbedding G
    calc
      _ = ∫ Z, G (relabelConfiguration b σ Z) ∂μ := by
        apply integral_congr_ae
        refine Eventually.of_forall (fun Z ↦ ?_)
        dsimp only [F, G]
        rw [symmetrizedHeatKernel_relabel_right]
      _ = _ := h
  have hMul (Z : Configuration b) :
      symmetrizedHeatKernel b v s (X, Z) * symmetrizedHeatKernel b v t (Y, Z) =
        (b.particles.factorial : ℝ)⁻¹ * ∑ σ : P, F σ Z := by
    rw [show symmetrizedHeatKernel b v s (X, Z) =
      (b.particles.factorial : ℝ)⁻¹ * ∑ σ : P, interactionKernel b v s (X, relabelConfiguration b σ Z) from rfl,
      mul_assoc, Finset.sum_mul]
  have hFac : (b.particles.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  change (∫ Z, symmetrizedHeatKernel b v s (X, Z) * symmetrizedHeatKernel b v t (Y, Z) ∂μ) = _
  simp_rw [hMul]
  rw [integral_const_mul, integral_finsetSum _ (fun σ _ ↦ hInt σ)]
  simp_rw [hPerm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hFac, one_mul]

set_option maxHeartbeats 1000000 in
/-- A bosonic heat kernel can be composed with a labelled time slice
at the left endpoint. -/
theorem ofReal_symmetrizedHeatKernel_add_ae_labelled_left (b : Box) (v : Interaction) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    ∀ᵐ p ∂EndpointVolume b, ENNReal.ofReal (symmetrizedHeatKernel b v (s + t) p) =
      ∫⁻ Z, bridgeEndpointKernel b s (interactionPathWeight b v s) (p.1, Z) *
        ENNReal.ofReal (symmetrizedHeatKernel b v t (p.2, Z)) := by
  obtain ⟨M, hM, hB⟩ := interactionKernel_bounded b v hs
  obtain ⟨N, hN, hS⟩ := symmetrizedHeatKernel_bounded b v ht
  obtain ⟨C, hC, hK⟩ := bridgeEndpointKernel_bounded b hs (interactionPathWeight_le_one b v hs.le)
  filter_upwards [symmetrizedHeatKernel_add_ae b v hs ht] with p hp
  rcases p with ⟨X, Y⟩
  rw [hp, symmetrizedKernelProduct_eq_labelled_left b v hs ht]
  let f (Z : Configuration b) := interactionKernel b v s (X, Z) * symmetrizedHeatKernel b v t (Y, Z)
  have hF : Measurable f := ((measurable_interactionKernel b v s).comp
    (measurable_const.prodMk measurable_id)).mul ((measurable_symmetrizedHeatKernel b v t).comp
    (measurable_const.prodMk measurable_id))
  have hF₀ (Z : Configuration b) : 0 ≤ f Z :=
    mul_nonneg (interactionKernel_nonneg b v s _) (symmetrizedHeatKernel_nonneg b v t _)
  have hInt : Integrable f (volume : Measure (Configuration b)) := by
    apply (integrable_const (M * N)).mono' hF.aestronglyMeasurable
    refine Eventually.of_forall (fun Z ↦ ?_)
    rw [Real.norm_of_nonneg (hF₀ Z)]
    exact mul_le_mul (hB _) (hS _) (symmetrizedHeatKernel_nonneg b v t _) hM
  rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hF₀)]
  apply lintegral_congr
  intro Z
  have hFin := ((hK (X, Z)).trans_lt hC.lt_top).ne
  change ENNReal.ofReal (interactionKernel b v s (X, Z) * symmetrizedHeatKernel b v t (Y, Z)) = _
  rw [ENNReal.ofReal_mul (interactionKernel_nonneg b v s _), interactionKernel, ENNReal.ofReal_toReal hFin]

set_option maxHeartbeats 1000000 in
/-- Two labelled buffers can be placed on either side of the
complementary bosonic kernel. -/
theorem ofReal_symmetrizedHeatKernel_twoBuffers_ae (b : Box) (v : Interaction) {h c : ℝ}
    (hh : 0 < h) (hc : 0 < c) :
    ∀ᵐ p ∂EndpointVolume b, ENNReal.ofReal (symmetrizedHeatKernel b v (h + (h + c)) p) =
      ∫⁻ U, ∫⁻ V, bridgeEndpointKernel b h (interactionPathWeight b v h) (p.1, U) *
        (bridgeEndpointKernel b h (interactionPathWeight b v h) (p.2, V) *
          ENNReal.ofReal (symmetrizedHeatKernel b v c (U, V))) := by
  let μ := (volume : Measure (Configuration b))
  let K := bridgeEndpointKernel b h (interactionPathWeight b v h)
  have hK := measurable_bridgeEndpointKernel b h (measurable_interactionPathWeight b v h)
  have hS := (measurable_symmetrizedHeatKernel b v c).ennreal_ofReal
  have hNext := Measure.ae_ae_of_ae_prod (ofReal_symmetrizedHeatKernel_add_ae_labelled_left b v hh hc)
  have hPull := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hNext
  filter_upwards [ofReal_symmetrizedHeatKernel_add_ae_labelled_left b v hh (add_pos hh hc), hPull] with p hp hq
  rw [hp]
  apply lintegral_congr_ae
  filter_upwards [hq] with U hU
  rw [hU]
  have hM : Measurable (fun V ↦ K (p.2, V) * ENNReal.ofReal (symmetrizedHeatKernel b v c (U, V))) :=
    (hK.comp (measurable_const.prodMk measurable_id)).mul
      (hS.comp (measurable_const.prodMk measurable_id))
  exact (lintegral_const_mul (K (p.1, U)) hM).symm

end
end BoseEinstein
