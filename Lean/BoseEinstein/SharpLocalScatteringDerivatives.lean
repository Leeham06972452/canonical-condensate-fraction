import BoseEinstein.SharpLocalScattering
import BoseEinstein.LocalSobolevScaling

/-!
# Derivative errors for isolated scattering partners

The scaled second-order Sobolev estimate controls the gradient and Hessian
suprema by the first four derivative moments. Expanded balls have bounded
overlap, so summation over isolated partners preserves the radius powers.
-/

namespace BoseEinstein

open Filter MeasureTheory Metric Set
open scoped ContDiff Classical

noncomputable section

/-- The weighted derivative moment at the indicated order. -/
def localScatteringDerivativeMoment (F : Position → ℂ) (m : ℕ) (l : ℝ) (x : Position) : ℝ :=
  ‖iteratedFDeriv ℝ m F x‖ ^ 2 + l ^ 2 * ‖iteratedFDeriv ℝ (m + 1) F x‖ ^ 2 +
    l ^ 4 * ‖iteratedFDeriv ℝ (m + 2) F x‖ ^ 2

private def scatteringNormMoment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Position → E) (l : ℝ) (x : Position) : ℝ :=
  ‖G x‖ ^ 2 + l ^ 2 * ‖iteratedFDeriv ℝ 1 G x‖ ^ 2 + l ^ 4 * ‖iteratedFDeriv ℝ 2 G x‖ ^ 2

private theorem scatteringNormMoment_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Position → E) (l : ℝ) (x : Position) : 0 ≤ scatteringNormMoment G l x := by
  unfold scatteringNormMoment
  positivity

private theorem continuous_scatteringNormMoment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Position → E} (hG : ContDiff ℝ ∞ G) (l : ℝ) : Continuous (scatteringNormMoment G l) :=
  ((hG.continuous.norm.pow 2).add
    (continuous_const.mul ((hG.continuous_iteratedFDeriv (by simp)).norm.pow 2))).add
    (continuous_const.mul ((hG.continuous_iteratedFDeriv (by simp)).norm.pow 2))

private theorem scatteringNormMoment_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) (hL : ‖L‖ ≤ 1) {G : Position → E} (hG : ContDiff ℝ ∞ G)
    {a l : ℝ} (ha : 0 ≤ a) (hal : a ≤ l) (x : Position) :
    scatteringNormMoment (L ∘ G) a x ≤ scatteringNormMoment G l x := by
  have hDer (n : ℕ) : ‖iteratedFDeriv ℝ n (L ∘ G) x‖ ≤ ‖iteratedFDeriv ℝ n G x‖ :=
    (L.norm_iteratedFDeriv_comp_left hG.contDiffAt (by simp)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hL)
  have h₀ := hDer 0
  rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero] at h₀
  exact add_le_add (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₀ 2)
    (mul_le_mul (pow_le_pow_left₀ ha hal 2) (pow_le_pow_left₀ (norm_nonneg _) (hDer 1) 2)
      (sq_nonneg _) (sq_nonneg _)))
    (mul_le_mul (pow_le_pow_left₀ ha hal 4) (pow_le_pow_left₀ (norm_nonneg _) (hDer 2) 2)
      (sq_nonneg _) (pow_nonneg (ha.trans hal) _))

set_option maxHeartbeats 1200000 in
private theorem exists_isolatedScatteringPartner_sobolev_of_components {α E : Type*}
    [Fintype α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : α → E →L[ℝ] ℂ) (hL : ∀ i w, ‖L i w‖ ≤ ‖w‖) {A : ℝ} (hA : 0 ≤ A)
    (hNorm : ∀ w : E, ‖w‖ ^ 2 ≤ A * ∑ i, ‖L i w‖ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type*} (s : Finset ι) (y : ι → Position) {l : ℝ}, 0 < l →
      ∀ (G : Position → E), ContDiff ℝ ∞ G → Integrable (scatteringNormMoment G l) →
      ∃ M : ι → ℝ, (∀ j, 0 ≤ M j) ∧
        (∀ j ∈ isolatedScatteringPartners s y l, ∀ x ∈ closedBall (y j) l, ‖G x‖ ≤ M j) ∧
        (∑ j ∈ isolatedScatteringPartners s y l, (M j) ^ 2) ≤
          C / l ^ 3 * ∫ x, scatteringNormMoment G l x := by
  obtain ⟨C, hC, hSup⟩ := exists_local_sobolev_supremum_scaled
    (show Module.finrank ℝ Position = 3 by simp [Position])
  refine ⟨216 * (A * (Fintype.card α : ℝ) * C), by positivity, ?_⟩
  intro ι s y l hl G hG hInt
  let a := l / 2
  let J := isolatedScatteringPartners s y l
  let I (j : ι) := ∫ z in closedBall (y j) (2 * l), scatteringNormMoment G l z
  let K := A * (Fintype.card α : ℝ) * (C / a ^ 3)
  have ha : 0 < a := half_pos hl
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hI (j : ι) : 0 ≤ I j := integral_nonneg (scatteringNormMoment_nonneg G l)
  refine ⟨fun j ↦ Real.sqrt (K * I j), fun _ ↦ Real.sqrt_nonneg _, ?_, ?_⟩
  · intro j _ x hx
    have hx' : x ∈ closedBall (y j) (2 * a) := by
      simpa only [a, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), mul_comm] using hx
    have hComponent (i : α) : ‖L i (G x)‖ ^ 2 ≤ C / a ^ 3 * I j := by
      let f := L i ∘ G
      let B := closedBall (y j) (3 * a)
      have hf : ContDiff ℝ ∞ f := (L i).contDiff.comp hG
      have hNormL : ‖L i‖ ≤ 1 := (L i).opNorm_le_bound zero_le_one (fun w ↦ by simpa only [one_mul] using hL i w)
      have hMono : (∫ z in B, scatteringNormMoment f a z) ≤
          ∫ z in B, scatteringNormMoment G l z :=
        integral_mono_ae ((continuous_scatteringNormMoment hf a).continuousOn.integrableOn_compact
            (isCompact_closedBall _ _)) hInt.integrableOn
          (Eventually.of_forall (scatteringNormMoment_comp_le (L i) hNormL hG ha.le (half_le_self hl.le)))
      have hSub : B ⊆ closedBall (y j) (2 * l) :=
        closedBall_subset_closedBall (by dsimp only [a]; linarith only [hl.le])
      have hLe : (∫ z in B, scatteringNormMoment f a z) ≤ I j := hMono.trans
        (setIntegral_mono_set hInt.integrableOn (Eventually.of_forall (scatteringNormMoment_nonneg G l))
          (Eventually.of_forall fun _ hz ↦ hSub hz))
      exact (hSup (y j) a ha f hf x hx').trans
        (mul_le_mul_of_nonneg_left hLe (div_nonneg hC (pow_nonneg ha.le _)))
    have hSq : ‖G x‖ ^ 2 ≤ K * I j := by
      calc
        _ ≤ A * ∑ i, ‖L i (G x)‖ ^ 2 := hNorm _
        _ ≤ A * ∑ _ : α, C / a ^ 3 * I j :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hComponent i) hA
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, K]; ring
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt (mul_nonneg hK (hI j))]
  · have hOverlap := sum_setIntegral_le_of_card_overlap J (fun j ↦ closedBall (y j) (2 * l))
      (fun _ ↦ measurableSet_closedBall) (scatteringNormMoment G l) hInt
      (scatteringNormMoment_nonneg G l) 27 (card_isolatedScatteringPartners_closedBall_double_le s y hl)
    change (∑ j ∈ J, (Real.sqrt (K * I j)) ^ 2) ≤ _
    simp_rw [Real.sq_sqrt (mul_nonneg hK (hI _)), ← Finset.mul_sum]
    calc
      _ ≤ K * (27 * ∫ x, scatteringNormMoment G l x) :=
        mul_le_mul_of_nonneg_left (by simpa only [I, Nat.cast_ofNat] using hOverlap) hK
      _ = _ := by dsimp only [K, a]; field_simp; ring

private def scatteringBasis (i : Fin 3) : Position := EuclideanSpace.basisFun (Fin 3) ℝ i

private theorem scatteringBasis_norm (i : Fin 3) : ‖scatteringBasis i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one i

private theorem scattering_opNorm_sq_le_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Position →L[ℝ] E) : ‖T‖ ^ 2 ≤ 3 * ∑ i : Fin 3, ‖T (scatteringBasis i)‖ ^ 2 := by
  let R (i : Fin 3) := ‖T (scatteringBasis i)‖
  have hNorm : ‖T‖ ≤ ∑ i, R i := by
    apply T.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    intro v
    have hv : (∑ i, v i • scatteringBasis i) = v := by
      simpa only [scatteringBasis, EuclideanSpace.basisFun_repr] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
    calc
      ‖T v‖ = ‖∑ i, v i • T (scatteringBasis i)‖ := by
        conv_lhs => rw [← hv]
        simp only [map_sum, map_smul]
      _ ≤ ∑ i, ‖v i • T (scatteringBasis i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, R i * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (norm_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hSq : (∑ i, R i) ^ 2 ≤ 3 * ∑ i, R i ^ 2 := by
    simp only [Fin.sum_univ_three]
    nlinarith only [sq_nonneg (R 0 - R 1), sq_nonneg (R 0 - R 2), sq_nonneg (R 1 - R 2)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans hSq

private def scatteringEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) : (Position →L[ℝ] E) →L[ℝ] E :=
  ContinuousLinearMap.apply ℝ E (scatteringBasis i)

private theorem norm_scatteringEval_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (T : Position →L[ℝ] E) : ‖scatteringEval i T‖ ≤ ‖T‖ := by
  change ‖T (scatteringBasis i)‖ ≤ ‖T‖
  simpa only [scatteringBasis_norm, mul_one] using T.le_opNorm (scatteringBasis i)

private theorem scatteringNormMoment_fderiv {F : Position → ℂ} (l : ℝ) :
    scatteringNormMoment (fderiv ℝ F) l = localScatteringDerivativeMoment F 1 l := by
  ext x
  have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := F) (x := x) (n := 0)
  rw [norm_iteratedFDeriv_zero] at h
  simp only [scatteringNormMoment, localScatteringDerivativeMoment, norm_iteratedFDeriv_fderiv, h]

private theorem scatteringNormMoment_hessian {F : Position → ℂ} (l : ℝ) :
    scatteringNormMoment (fderiv ℝ (fderiv ℝ F)) l = localScatteringDerivativeMoment F 2 l := by
  ext x
  have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fderiv ℝ F) (x := x) (n := 0)
  rw [norm_iteratedFDeriv_zero] at h
  simp only [scatteringNormMoment, localScatteringDerivativeMoment, norm_iteratedFDeriv_fderiv, h]

set_option maxHeartbeats 3000000 in
/-- The squared gradient and Hessian bounds summed over all isolated partners
are controlled by the global derivative moments through order four. -/
theorem exists_isolatedScatteringPartner_derivative_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type*} (s : Finset ι) (y : ι → Position) {l : ℝ}, 0 < l →
      ∀ (F : Position → ℂ), ContDiff ℝ ∞ F →
      Integrable (localScatteringDerivativeMoment F 1 l) →
      Integrable (localScatteringDerivativeMoment F 2 l) →
      ∃ M₁ M₂ : ι → ℝ, (∀ j, 0 ≤ M₁ j ∧ 0 ≤ M₂ j) ∧
        (∀ j ∈ isolatedScatteringPartners s y l, ∀ x ∈ closedBall (y j) l,
          ‖fderiv ℝ F x‖ ≤ M₁ j ∧ ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ M₂ j) ∧
        ((∑ j ∈ isolatedScatteringPartners s y l, (M₁ j) ^ 2) ≤
          C / l ^ 3 * ∫ x, localScatteringDerivativeMoment F 1 l x) ∧
        ((∑ j ∈ isolatedScatteringPartners s y l, (M₂ j) ^ 2) ≤
          C / l ^ 3 * ∫ x, localScatteringDerivativeMoment F 2 l x) := by
  let L (i : Fin 3 × Fin 3) : (Position →L[ℝ] (Position →L[ℝ] ℂ)) →L[ℝ] ℂ :=
    (scatteringEval i.2).comp (scatteringEval i.1)
  have hL (i : Fin 3 × Fin 3) (T : Position →L[ℝ] (Position →L[ℝ] ℂ)) : ‖L i T‖ ≤ ‖T‖ :=
    (norm_scatteringEval_le i.2 (scatteringEval i.1 T)).trans (norm_scatteringEval_le i.1 T)
  have hLsum (T : Position →L[ℝ] (Position →L[ℝ] ℂ)) : ‖T‖ ^ 2 ≤ 9 * ∑ i, ‖L i T‖ ^ 2 := by
    calc
      _ ≤ 3 * ∑ i : Fin 3, ‖T (scatteringBasis i)‖ ^ 2 := scattering_opNorm_sq_le_sum T
      _ ≤ 3 * ∑ i : Fin 3, 3 * ∑ j : Fin 3, ‖(T (scatteringBasis i)) (scatteringBasis j)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ scattering_opNorm_sq_le_sum (T _)) (by norm_num)
      _ = _ := by simp only [Fintype.sum_prod_type, ← Finset.mul_sum, L, scatteringEval,
                  ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]; ring
  obtain ⟨C₁, hC₁, hGrad⟩ := exists_isolatedScatteringPartner_sobolev_of_components
    (scatteringEval (E := ℂ)) norm_scatteringEval_le (show 0 ≤ (3 : ℝ) by norm_num) scattering_opNorm_sq_le_sum
  obtain ⟨C₂, hC₂, hHess⟩ := exists_isolatedScatteringPartner_sobolev_of_components
    (α := Fin 3 × Fin 3) (E := Position →L[ℝ] (Position →L[ℝ] ℂ))
    L hL (A := 9) (by norm_num) (fun T ↦ by exact hLsum T)
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro ι s y l hl F hF hI₁ hI₂
  have hGradSmooth : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hHessSmooth : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ F)) := hGradSmooth.fderiv_right (by simp)
  obtain ⟨M₁, hM₁, hB₁, hSum₁⟩ := hGrad s y hl _ hGradSmooth (by rwa [scatteringNormMoment_fderiv])
  obtain ⟨M₂, hM₂, hB₂, hSum₂⟩ := hHess s y hl _ hHessSmooth (by rwa [scatteringNormMoment_hessian])
  rw [scatteringNormMoment_fderiv] at hSum₁
  rw [scatteringNormMoment_hessian] at hSum₂
  have hMoment (m : ℕ) (x : Position) : 0 ≤ localScatteringDerivativeMoment F m l x := by
    unfold localScatteringDerivativeMoment
    positivity
  refine ⟨M₁, M₂, fun j ↦ ⟨hM₁ j, hM₂ j⟩, fun j hj x hx ↦ ⟨hB₁ j hj x hx, hB₂ j hj x hx⟩,
    hSum₁.trans ?_, hSum₂.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [hC₂]) (pow_nonneg hl.le _))
      (integral_nonneg (hMoment 1))
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [hC₁]) (pow_nonneg hl.le _))
      (integral_nonneg (hMoment 2))

set_option maxHeartbeats 1200000 in
/-- The sharp scattering estimate on a smooth Euclidean position slice,
with the two replacement errors bounded by global derivative moments. -/
theorem exists_sharpLocalScattering_slice_isolatedPartners_momentBound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type*} (s : Finset ι) (y : ι → Position)
      {V : ℝ → ℝ} {H F : Position → ℂ} {μr : Measure ℝ} [IsProbabilityMeasure μr]
      {a l r₀ M q ε : ℝ}, 0 < l → 0 ≤ a → 0 ≤ r₀ → r₀ ≤ l → ε ∈ Ioo (0 : ℝ) 1 →
      (∀ r, 0 ≤ V r) → Measurable V → (∀ r, ‖V r‖ ≤ M) → (∀ r, r₀ < r → V r = 0) →
      (∫ x in ball (0 : Position) l, V ‖x‖ / 2) ≤ q →
      ContDiff ℝ 1 H → ContDiff ℝ ∞ F →
      (∀ᵐ r ∂μr, a < r ∧ r ≤ l) → (∫ x : Position, x ∂scatteringShellLaw μr) = 0 →
      (∀ r, a < r → r ≤ l → HasNormalizedScatteringProfile V a r) →
      Integrable (localScatteringKineticDensity H) → Integrable (fun x ↦ ‖H x + F x‖ ^ 2) →
      Integrable (localScatteringDerivativeMoment F 1 l) → Integrable (localScatteringDerivativeMoment F 2 l) →
      let J := isolatedScatteringPartners s y l
      let ψ (x : Position) := H x + F x
      (1 - ε) ^ 2 * a * (∑ j ∈ J, ‖localScatteringAverage μr ψ (y j)‖ ^ 2) -
        ((1 - ε) / ε) *
          (q * r₀ ^ 2 * (C / l ^ 3 * ∫ x, localScatteringDerivativeMoment F 1 l x) +
            (1 - ε) * a * l ^ 4 * (C / l ^ 3 * ∫ x, localScatteringDerivativeMoment F 2 l x)) ≤
        (1 - ε) * (∫ x, localScatteringKineticDensity H x) +
          ∑ j ∈ s, ∫ x, localScatteringPotentialDensity V ψ (y j) x := by
  obtain ⟨C, hC, hDeriv⟩ := exists_isolatedScatteringPartner_derivative_bounds
  refine ⟨C, hC, ?_⟩
  intro ι s y V H F μr hProb a l r₀ M q ε hl ha hr₀ hr₀l hε hV hVm hVb hRange hMass
    hH hF hSupp hCenter hProfile hK hψ hI₁ hI₂
  obtain ⟨M₁, M₂, hM, hB, hSum₁, hSum₂⟩ := hDeriv s y hl F hF hI₁ hI₂
  have hε₀ : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2.le
  have hq : 0 ≤ q := (integral_nonneg fun x ↦ div_nonneg (hV ‖x‖) (by norm_num)).trans hMass
  have hSharp := sharpLocalScattering_slice_isolatedPartners s y M₁ M₂ ha hr₀ hε hV hVm hVb hRange hMass
    hH (hF.of_le (by simp))
    (fun j hj x hx ↦ (hB j hj x (closedBall_subset_closedBall hr₀l hx)).1)
    (fun j ↦ fun _ ↦ (hM j).2) (fun j hj x hx ↦ (hB j hj x hx).2)
    hSupp hCenter hProfile hK hψ
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hSum₁ (mul_nonneg hq (sq_nonneg _)))
      (mul_le_mul_of_nonneg_left hSum₂ (mul_nonneg (mul_nonneg hε₀ ha) (by positivity))))
    (div_nonneg hε₀ hε.1.le)) _).trans hSharp

end
end BoseEinstein
