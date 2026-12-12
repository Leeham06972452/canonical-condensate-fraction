import BoseEinstein.SparseFieldTiltedStationarity
import BoseEinstein.StaticProbeSemigroupVariational
import BoseEinstein.BoundedKernelTrace

/-! A finite orthonormal trace bound for the physical tilted path law. -/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal InnerProductSpace ComplexConjugate

open private measurable_wholePeriodInteractingFieldKernel from BoseEinstein.SparseFieldTiltedStationarity
open private endpointKernelLoopDensity measurable_endpointKernelLoopDensity
  endpointKernelLoopDensity_nonneg norm_sq_projected_boundedEndpointKernelRow
  from BoseEinstein.BoundedKernelTrace

noncomputable section

private theorem staticProbeRowInner_measurable (b : Box) {K : LabelledEndpoints b → ℝ≥0∞}
    (hK : Measurable K) {C : ℝ≥0∞} (hC : C ≠ ∞) (hB : ∀ p, K p ≤ C)
    (f : ConfigurationL2 b) :
    Measurable (fun X ↦ ⟪boundedEndpointKernelRow b hK hC hB X, f⟫_ℂ) := by
  let J (X : Configuration b) := ∫ Y, ((K (X, Y)).toReal : ℂ) * f Y
  have hJ : Measurable J := ((Complex.continuous_ofReal.measurable.comp hK.ennreal_toReal).mul
    ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  convert hJ using 1
  funext X
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundedEndpointKernelRow_ae b hK hC hB X] with Y hY
  change ⟪boundedEndpointKernelRow b hK hC hB X Y, f Y⟫_ℂ = _
  rw [RCLike.inner_apply, hY, Complex.conj_ofReal]
  exact mul_comm _ _

private theorem integral_endpointKernelLoopDensity_eq_staticMass (b : Box) (v : Interaction) (T : Temperature)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hB : ∀ p, wholePeriodInteractingFieldKernel b v (T.val⁻¹ / 2) w p ≤ C) :
    let K := wholePeriodInteractingFieldKernel b v (T.val⁻¹ / 2) w
    (∫ p, endpointKernelLoopDensity b K p ∂EndpointVolume b) =
      (canonicalStaticFieldLoopMeasure b v T w (-1) univ).toReal := by
  intro K
  let t := T.val⁻¹ / 2
  have hK : Measurable K := measurable_wholePeriodInteractingFieldKernel b v hw t
  let G (σ : Equiv.Perm (Fin b.particles)) (p : LabelledEndpoints b) :=
    K p * K (p.1, relabelConfiguration b σ p.2)
  have hG (σ : Equiv.Perm (Fin b.particles)) : Measurable (G σ) :=
    hK.mul (hK.comp (measurable_fst.prodMk ((relabelConfiguration b σ).measurable.comp measurable_snd)))
  have hGN (σ : Equiv.Perm (Fin b.particles)) (p : LabelledEndpoints b) : G σ p ≠ ∞ :=
    ENNReal.mul_ne_top (ne_top_of_le_ne_top hC (hB p)) (ne_top_of_le_ne_top hC (hB _))
  have hI (σ : Equiv.Perm (Fin b.particles)) : Integrable (fun p ↦ (G σ p).toReal) (EndpointVolume b) := by
    apply (integrable_const (C.toReal * C.toReal)).mono' (hG σ).ennreal_toReal.aestronglyMeasurable
    exact Eventually.of_forall (fun p ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_mul]
      exact mul_le_mul (ENNReal.toReal_mono hC (hB p)) (ENNReal.toReal_mono hC (hB _))
        ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hLoop := lintegral_canonicalStaticFieldLoopMeasure_cut b v T hw (-1)
    (show Measurable (1 : LabelledEndpoints b → ℝ≥0∞) from measurable_const)
  have hTime : (-1 : ℝ) / T.val / 2 = -t := by rw [neg_div, neg_div, one_div]
  rw [hTime] at hLoop
  have hMass : canonicalStaticFieldLoopMeasure b v T w (-1) univ =
      ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin b.particles),
        ∫⁻ p, G σ p ∂EndpointVolume b := by
    simpa only [G, K, Pi.one_apply, lintegral_const, mul_one, one_mul, Measure.restrict_univ,
      wholePeriodInteractingFieldKernel] using hLoop
  rw [hMass, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_sum]
  · unfold endpointKernelLoopDensity
    rw [integral_const_mul]
    congr 1
    have hIG : ∀ σ : Equiv.Perm (Fin b.particles), Integrable (fun p ↦ (K p).toReal *
        (K (p.1, relabelConfiguration b σ p.2)).toReal) (EndpointVolume b) := by
      intro σ
      simpa only [G, ENNReal.toReal_mul] using hI σ
    rw [integral_finsetSum _ (fun σ _ ↦ hIG σ)]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← integral_toReal (hG σ).aemeasurable (Eventually.of_forall (fun p ↦ lt_top_iff_ne_top.mpr (hGN σ p)))]
    simp only [G, ENNReal.toReal_mul]
  · intro σ _
    have hEq : (∫⁻ p, ENNReal.ofReal (G σ p).toReal ∂EndpointVolume b) =
        ∫⁻ p, G σ p ∂EndpointVolume b := lintegral_congr (fun p ↦ ENNReal.ofReal_toReal (hGN σ p))
    rw [← hEq, ← ofReal_integral_eq_lintegral_ofReal (hI σ)
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_ne_top

/-- The sum of squared integrals of half-period rows against any finite
orthonormal bosonic family is bounded by the exact tilted path mass. -/
theorem sum_staticProbe_halfPeriodRowInnerSq_le_loopMass {I : Type*}
    (b : Box) (v : Interaction) (T : Temperature) {w : Torus b.side → ℝ} (hw : Measurable w)
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hB : ∀ p, wholePeriodInteractingFieldKernel b v (T.val⁻¹ / 2) w p ≤ C)
    (ψ : I → BosonicL2 b) (hψ : Orthonormal ℂ ψ) (s : Finset I) :
    let K := wholePeriodInteractingFieldKernel b v (T.val⁻¹ / 2) w
    let hK : Measurable K := measurable_wholePeriodInteractingFieldKernel b v hw _
    let row := boundedEndpointKernelRow b hK hC hB
    (∑ i ∈ s, ∫ X, ‖⟪row X, (ψ i).val⟫_ℂ‖ ^ 2) ≤
      (canonicalStaticFieldLoopMeasure b v T w (-1) univ).toReal := by
  intro K hK row
  let P := bosonicSubmodule b
  let V (X : Configuration b) := P.orthogonalProjectionOnto (row X)
  let D := endpointKernelLoopDensity b K
  let Q (X : Configuration b) := ∫ Y, D (X, Y)
  have hV (X : Configuration b) : ‖V X‖ ^ 2 = Q X :=
    norm_sq_projected_boundedEndpointKernelRow b hK hC hB X
  have hLeft (i : I) (X : Configuration b) : ‖⟪row X, (ψ i).val⟫_ℂ‖ = ‖⟪ψ i, V X⟫_ℂ‖ := by
    have h := P.inner_orthogonalProjectionOnto_eq_of_mem_right (ψ i) (row X)
    have h' : ⟪V X, ψ i⟫_ℂ = ⟪row X, (ψ i).val⟫_ℂ := h
    rw [← h', norm_inner_symm]
  have hBound (U : Finset I) (X : Configuration b) :
      (∑ i ∈ U, ‖⟪row X, (ψ i).val⟫_ℂ‖ ^ 2) ≤ Q X := by
    simp only [hLeft, ← hV]
    exact hψ.sum_inner_products_le (V X)
  have hIntD : Integrable D (EndpointVolume b) := by
    let M := (b.particles.factorial : ℝ)⁻¹ *
      ((Fintype.card (Equiv.Perm (Fin b.particles)) : ℝ) * (C.toReal * C.toReal))
    apply (integrable_const M).mono' (measurable_endpointKernelLoopDensity b hK).aestronglyMeasurable
    exact Eventually.of_forall (fun p ↦ by
      rw [Real.norm_of_nonneg (endpointKernelLoopDensity_nonneg b K p)]
      change D p ≤ M
      unfold D endpointKernelLoopDensity M
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∑ _σ : Equiv.Perm (Fin b.particles), C.toReal * C.toReal :=
          Finset.sum_le_sum (fun σ _ ↦ mul_le_mul
            (ENNReal.toReal_mono hC (hB p)) (ENNReal.toReal_mono hC (hB (p.1, relabelConfiguration b σ p.2)))
            ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ])
  have hIntQ : Integrable Q (volume : Measure (Configuration b)) := hIntD.integral_prod_left
  have hInt (i : I) : Integrable (fun X ↦ ‖⟪row X, (ψ i).val⟫_ℂ‖ ^ 2)
      (volume : Measure (Configuration b)) := by
    apply hIntQ.mono' ((staticProbeRowInner_measurable b hK hC hB (ψ i).val).norm.pow_const 2).aestronglyMeasurable
    filter_upwards [] with X
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [Finset.sum_singleton] using hBound {i} X
  rw [← integral_finsetSum _ (fun i _ ↦ hInt i)]
  refine (integral_mono_ae (integrable_finsetSum _ (fun i _ ↦ hInt i)) hIntQ
    (Eventually.of_forall (hBound s))).trans_eq ?_
  change (∫ X, ∫ Y, D (X, Y)) = _
  rw [← integral_prod _ hIntD]
  exact integral_endpointKernelLoopDensity_eq_staticMass b v T hw hC hB

/-- Positive-time half-period kernels for a repulsive static probe are
measurable and uniformly bounded on the finite torus. -/
theorem exists_wholePeriodInteractingFieldKernel_bound_of_repulsive
    (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t) {w : Torus b.side → ℝ}
    (hw₀ : ∀ x, 0 ≤ w x) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ p, wholePeriodInteractingFieldKernel b v t w p ≤ C := by
  unfold wholePeriodInteractingFieldKernel
  apply bridgeEndpointKernel_bounded b ht
  intro ω
  refine (mul_le_mul' (interactionPathWeight_le_one b v ht.le ω) ?_).trans_eq (one_mul _)
  unfold staticFieldHalfWeight staticFieldHalfOccupation
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
    (integral_nonneg (fun u ↦ Finset.sum_nonneg (fun i _ ↦ hw₀ (ω u i))))

/-- The real row of the interacting positive-time kernel with a repulsive
one-body field. -/
def staticProbeKernelRow (b : Box) (v : Interaction) {w : Torus b.side → ℝ}
    (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {t : ℝ} (ht : 0 < t)
    (X : Configuration b) : ConfigurationL2 b :=
  let h := exists_wholePeriodInteractingFieldKernel_bound_of_repulsive b v ht hw₀
  boundedEndpointKernelRow b (measurable_wholePeriodInteractingFieldKernel b v hw t)
    h.choose_spec.1 h.choose_spec.2 X

theorem staticProbeKernelRow_ae (b : Box) (v : Interaction) {w : Torus b.side → ℝ}
    (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {t : ℝ} (ht : 0 < t) (X : Configuration b) :
    staticProbeKernelRow b v hw hw₀ ht X =ᵐ[volume] fun Y ↦
      ((wholePeriodInteractingFieldKernel b v t w (X, Y)).toReal : ℂ) := by
  unfold staticProbeKernelRow
  exact boundedEndpointKernelRow_ae b _ _ _ X

/-- Positive-time diagonal determined by the squared norm of the physical
half-period kernel acting on a trial state. -/
def staticProbePathDiagonal (b : Box) (v : Interaction) {w : Torus b.side → ℝ}
    (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) (ψ : BosonicL2 b) (t : ℝ) : ℝ :=
  if ht : 0 < t then ∫ X, ‖⟪staticProbeKernelRow b v hw hw₀ (half_pos ht) X, ψ.val⟫_ℂ‖ ^ 2
  else ‖ψ‖ ^ 2

theorem sum_staticProbePathDiagonal_le_loopMass {I : Type*}
    (b : Box) (v : Interaction) (T : Temperature) {w : Torus b.side → ℝ}
    (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) (ψ : I → BosonicL2 b)
    (hψ : Orthonormal ℂ ψ) (s : Finset I) :
    (∑ i ∈ s, staticProbePathDiagonal b v hw hw₀ (ψ i) T.val⁻¹) ≤
      (canonicalStaticFieldLoopMeasure b v T w (-1) univ).toReal := by
  simp only [staticProbePathDiagonal, dite_eq_left (inv_pos.mpr T.property), staticProbeKernelRow]
  exact sum_staticProbe_halfPeriodRowInnerSq_le_loopMass b v T hw _ _ ψ hψ s

end
end BoseEinstein
