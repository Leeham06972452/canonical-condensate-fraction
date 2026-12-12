import BoseEinstein.OccupationKernelTrace
import BoseEinstein.BosonicProjection
import BoseEinstein.CanonicalLoopLaw

/-!
# The symmetrized heat kernel for a half-period

The endpoint kernel with the permutation average is the row of the
bosonic heat operator. Its convolution is obtained from the operator
semigroup and the countable occupation basis.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

/-- The weighted endpoint kernel averaged over closing permutations. -/
def symmetrizedHeatKernel (b : Box) (v : Interaction) (t : ℝ) (p : LabelledEndpoints b) : ℝ :=
  (b.particles.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin b.particles),
    interactionKernel b v t (p.1, relabelConfiguration b σ p.2)

theorem measurable_symmetrizedHeatKernel (b : Box) (v : Interaction) (t : ℝ) :
    Measurable (symmetrizedHeatKernel b v t) := by
  unfold symmetrizedHeatKernel
  exact (Finset.measurable_fun_sum _ fun σ _ ↦ (measurable_interactionKernel b v t).comp
    (measurable_fst.prodMk ((relabelConfiguration b σ).measurable.comp measurable_snd))).const_mul _

theorem symmetrizedHeatKernel_nonneg (b : Box) (v : Interaction) (t : ℝ) (p : LabelledEndpoints b) :
    0 ≤ symmetrizedHeatKernel b v t p :=
  mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ ↦ interactionKernel_nonneg b v t _))

theorem symmetrizedHeatKernel_bounded (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, symmetrizedHeatKernel b v t p ≤ C := by
  obtain ⟨C, hC, hB⟩ := interactionKernel_bounded b v ht
  let M := (b.particles.factorial : ℝ)⁻¹ * ((Fintype.card (Equiv.Perm (Fin b.particles)) : ℝ) * C)
  refine ⟨M, by dsimp only [M]; positivity, ?_⟩
  intro p
  unfold symmetrizedHeatKernel
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin b.particles), C := Finset.sum_le_sum (fun _ _ ↦ hB _)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

theorem projectedHeatKernelRow_ae_symmetrizedKernel (b : Box) (v : Interaction) {t : ℝ}
    (ht : 0 < t) (X : Configuration b) :
    (projectedHeatKernelRow b v ht X).val =ᵐ[volume]
      fun Y ↦ (symmetrizedHeatKernel b v t (X, Y) : ℂ) := by
  let r := heatKernelRow b v ht X
  change ((bosonicSubmodule b).starProjection r : ConfigurationL2 b) =ᵐ[volume] _
  rw [← bosonicSymmetrization_eq_starProjection]
  have hRel : ∀ᵐ Y ∂(volume : Measure (Configuration b)), ∀ σ : Equiv.Perm (Fin b.particles),
      r (relabelConfiguration b σ Y) = (interactionKernel b v t (X, relabelConfiguration b σ Y) : ℂ) :=
    ae_all_iff.mpr (fun σ ↦ (measurePreserving_relabelConfiguration b σ).quasiMeasurePreserving.ae
      (heatKernelRow_ae b v ht X))
  filter_upwards [bosonicSymmetrization_ae_eq b r, hRel] with Y hSym hRelY
  rw [hSym, symmetrizedHeatKernel]
  push_cast
  congr 1
  exact Finset.sum_congr rfl (fun σ _ ↦ hRelY σ)

private theorem labelledHeat_mem_bosonic (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (f : BosonicL2 b) : labelledHeat b v t ht f.val ∈ bosonicSubmodule b := by
  have hf := (isBosonic_iff_fixed b f.val).mp ((mem_bosonicSubmodule b f.val).mp f.property)
  rw [mem_bosonicSubmodule, isBosonic_iff_fixed]
  intro σ
  cases v with
  | bounded w => rw [labelledHeat, ← softPathTransition_relabel b w σ ht.le, hf σ]
  | hardSphere a => rw [labelledHeat, ← killedTransition_relabel b a σ t, hf σ]

private theorem labelledHeat_ae_inner_projectedRow (b : Box) (v : Interaction) {t : ℝ}
    (ht : 0 < t) (f : BosonicL2 b) :
    labelledHeat b v t ht f.val =ᵐ[volume]
      fun X ↦ ⟪projectedHeatKernelRow b v ht X, f⟫_ℂ := by
  refine (labelledHeat_ae_inner_heatKernelRow b v ht f.val).trans (Eventually.of_forall (fun X ↦ ?_))
  exact ((bosonicSubmodule b).inner_orthogonalProjectionOnto_eq_of_mem_right f
    (heatKernelRow b v ht X)).symm

theorem projectedHeatKernelRow_add_ae (b : Box) (v : Interaction) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    ∀ᵐ X ∂(volume : Measure (Configuration b)),
      (projectedHeatKernelRow b v (add_pos hs ht) X).val =
        labelledHeat b v t ht (projectedHeatKernelRow b v hs X).val := by
  let _ : Countable (Occupation b.particles) := (assignmentOccupation_surjective b.particles).countable
  let B := occupationBasis b
  let A := labelledHeat b v t ht
  let R (n : Occupation b.particles) : BosonicL2 b :=
    ⟨A (B n).val, labelledHeat_mem_bosonic b v ht (B n)⟩
  have h1 : ∀ᵐ X ∂(volume : Measure (Configuration b)), ∀ n : Occupation b.particles,
      labelledHeat b v (s+t) (add_pos hs ht) (B n).val X =
        ⟪projectedHeatKernelRow b v (add_pos hs ht) X, B n⟫_ℂ :=
    ae_all_iff.mpr (fun n ↦ labelledHeat_ae_inner_projectedRow b v (add_pos hs ht) (B n))
  have h2 : ∀ᵐ X ∂(volume : Measure (Configuration b)), ∀ n : Occupation b.particles,
      labelledHeat b v s hs (R n).val X = ⟪projectedHeatKernelRow b v hs X, R n⟫_ℂ :=
    ae_all_iff.mpr (fun n ↦ labelledHeat_ae_inner_projectedRow b v hs (R n))
  filter_upwards [h1, h2] with X h1X h2X
  let f := projectedHeatKernelRow b v hs X
  let g : BosonicL2 b := ⟨A f.val, labelledHeat_mem_bosonic b v ht f⟩
  have hsA := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_labelledHeat b v ht)
  have he (n : Occupation b.particles) :
      ⟪projectedHeatKernelRow b v (add_pos hs ht) X, B n⟫_ℂ = ⟪g, B n⟫_ℂ := by
    calc
      _ = labelledHeat b v (s+t) (add_pos hs ht) (B n).val X := (h1X n).symm
      _ = labelledHeat b v s hs (R n).val X := by rw [labelledHeat_add b v hs ht]; rfl
      _ = ⟪f, R n⟫_ℂ := h2X n
      _ = _ := (hsA f.val (B n).val).symm
  change (projectedHeatKernelRow b v (add_pos hs ht) X).val = g.val
  apply congrArg (fun a : BosonicL2 b ↦ a.val)
  apply B.repr.injective
  apply lp.ext
  funext n
  simp only [HilbertBasis.repr_apply_apply]
  calc
    _ = conj ⟪projectedHeatKernelRow b v (add_pos hs ht) X, B n⟫_ℂ :=
      (inner_conj_symm (B n) _).symm
    _ = conj ⟪g, B n⟫_ℂ := congrArg conj (he n)
    _ = _ := inner_conj_symm (B n) g

/-- The product of two symmetric heat-kernel rows integrated over their
common endpoint. -/
def symmetrizedKernelProduct (b : Box) (v : Interaction) (s t : ℝ) (p : LabelledEndpoints b) : ℝ :=
  ∫ Z : Configuration b, symmetrizedHeatKernel b v s (p.1, Z) * symmetrizedHeatKernel b v t (p.2, Z)

theorem measurable_symmetrizedKernelProduct (b : Box) (v : Interaction) (s t : ℝ) :
    Measurable (symmetrizedKernelProduct b v s t) := by
  have h₁ : Measurable (fun p : LabelledEndpoints b × Configuration b ↦
      symmetrizedHeatKernel b v s (p.1.1, p.2)) :=
    (measurable_symmetrizedHeatKernel b v s).comp (measurable_fst.fst.prodMk measurable_snd)
  have h₂ : Measurable (fun p : LabelledEndpoints b × Configuration b ↦
      symmetrizedHeatKernel b v t (p.1.2, p.2)) :=
    (measurable_symmetrizedHeatKernel b v t).comp (measurable_fst.snd.prodMk measurable_snd)
  exact (h₁.mul h₂).stronglyMeasurable.integral_prod_right'.measurable

theorem ofReal_symmetrizedKernelProduct_eq_inner (b : Box) (v : Interaction) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (X Y : Configuration b) :
    (symmetrizedKernelProduct b v s t (X, Y) : ℂ) =
      ⟪projectedHeatKernelRow b v ht Y, projectedHeatKernelRow b v hs X⟫_ℂ := by
  change _ = ⟪(projectedHeatKernelRow b v ht Y).val, (projectedHeatKernelRow b v hs X).val⟫_ℂ
  rw [L2.inner_def]
  unfold symmetrizedKernelProduct
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [projectedHeatKernelRow_ae_symmetrizedKernel b v hs X,
    projectedHeatKernelRow_ae_symmetrizedKernel b v ht Y] with Z hX hY
  rw [RCLike.inner_apply, hX, hY, Complex.conj_ofReal, Complex.ofReal_mul]

theorem symmetrizedHeatKernel_add_ae (b : Box) (v : Interaction) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    ∀ᵐ p ∂EndpointVolume b, symmetrizedHeatKernel b v (s+t) p = symmetrizedKernelProduct b v s t p := by
  have hS := measurableSet_eq_fun (measurable_symmetrizedHeatKernel b v (s+t))
    (measurable_symmetrizedKernelProduct b v s t)
  apply (Measure.ae_prod_iff_ae_ae hS).mpr
  filter_upwards [projectedHeatKernelRow_add_ae b v hs ht] with X hX
  have h := labelledHeat_ae_inner_projectedRow b v ht (projectedHeatKernelRow b v hs X)
  filter_upwards [projectedHeatKernelRow_ae_symmetrizedKernel b v (add_pos hs ht) X, h] with Y hY h
  apply Complex.ofReal_injective
  rw [ofReal_symmetrizedKernelProduct_eq_inner b v hs ht]
  rw [← hY, hX]
  exact h

theorem symmetrizedHeatKernel_symmetric_ae (b : Box) (v : Interaction) {t : ℝ}
    (ht : 0 < t) :
    ∀ᵐ p ∂EndpointVolume b, symmetrizedHeatKernel b v t p =
      symmetrizedHeatKernel b v t (p.2, p.1) := by
  let h := t/2
  have hh : 0 < h := half_pos ht
  have he : h+h = t := by dsimp only [h]; ring
  have hd := symmetrizedHeatKernel_add_ae b v hh hh
  rw [he] at hd
  have heSwap := (Measure.measurePreserving_swap (μ := volume) (ν := volume) (α := Configuration b)
    (β := Configuration b)).quasiMeasurePreserving.ae hd
  filter_upwards [hd, heSwap] with p h₁ h₂
  change symmetrizedHeatKernel b v t (p.2, p.1) = symmetrizedKernelProduct b v h h (p.2, p.1) at h₂
  rw [h₁, h₂, symmetrizedKernelProduct, symmetrizedKernelProduct]
  congr 1
  funext Z
  exact mul_comm _ _

end
end BoseEinstein
