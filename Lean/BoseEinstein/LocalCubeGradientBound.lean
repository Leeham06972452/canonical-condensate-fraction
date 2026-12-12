import BoseEinstein.LocalSobolevScaling
import BoseEinstein.LocalGridOverlap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# A gradient supremum bound involving derivatives of orders one to three
-/

namespace BoseEinstein

open Filter Function MeasureTheory Metric Set
open scoped ContDiff

noncomputable section

private theorem pi_operator_norm_sq_le_sum_coordinate_sq (A : (Fin 3 → ℝ) →L[ℝ] ℂ) :
    ‖A‖ ^ 2 ≤ 3 * ∑ j : Fin 3, ‖A (Pi.single j (1 : ℝ))‖ ^ 2 := by
  let R (j : Fin 3) := ‖A (Pi.single j (1 : ℝ))‖
  have hR₀ : 0 ≤ ∑ j, R j := Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
  have hA : ‖A‖ ≤ ∑ j, R j := by
    apply A.opNorm_le_bound hR₀
    intro v
    have hv : v = ∑ j, v j • Pi.single j (1 : ℝ) := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      simp
    calc
      ‖A v‖ = ‖∑ j, v j • A (Pi.single j (1 : ℝ))‖ := by
        conv_lhs => rw [hv]
        simp only [map_sum, map_smul]
      _ ≤ ∑ j, ‖v j • A (Pi.single j (1 : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ j, R j * ‖v‖ := by
        refine Finset.sum_le_sum (fun j _ ↦ ?_)
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hSum : (∑ j, R j) ^ 2 ≤ 3 * ∑ j, R j ^ 2 := by
    simp only [Fin.sum_univ_three]
    nlinarith only [sq_nonneg (R 0 - R 1), sq_nonneg (R 0 - R 2), sq_nonneg (R 1 - R 2)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hA 2).trans hSum

private theorem norm_position_of_pointwise_bound (x : Fin 3 → ℝ) {l : ℝ} (hl : 0 ≤ l)
    (hx : ∀ i, ‖x i‖ ≤ l) : ‖(WithLp.toLp 2 x : Position)‖ ≤ 2 * l := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hl)).1
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin 3, l ^ 2 := Finset.sum_le_sum (fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hx i) 2)
    _ ≤ _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
                nlinarith only [sq_nonneg l]

theorem positionNorm_eq_displacement (x : Position) :
    ‖x‖ = positionDisplacementNorm (WithLp.ofLp x) := by
  rw [EuclideanSpace.norm_eq, positionDisplacementNorm]
  simp_rw [Real.norm_eq_abs, sq_abs]

set_option maxHeartbeats 1500000 in
/-- The square of the local low-wave derivative bound costs the three
positive derivative moments with the cube side length at their physical powers. -/
theorem exists_localCube_gradient_supremum_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (o : Fin 3 → ℝ) (l : ℝ), 0 < l →
      ∀ (w : (Fin 3 → ℝ) → ℂ), ContDiff ℝ ∞ w → ∀ x ∈ localClosedCube o l,
      ‖fderiv ℝ w x‖ ^ 2 ≤ C / l ^ 3 *
        ∫ y in localGridEnlargedCube o l, (‖iteratedFDeriv ℝ 1 w y‖ ^ 2 +
          l ^ 2 * ‖iteratedFDeriv ℝ 2 w y‖ ^ 2 + l ^ 4 * ‖iteratedFDeriv ℝ 3 w y‖ ^ 2) := by
  have hDim : Module.finrank ℝ Position = 3 := by simp [Position]
  obtain ⟨C, hC, hSup⟩ := exists_local_sobolev_supremum_scaled hDim
  refine ⟨9 * C, mul_nonneg (by norm_num) hC, ?_⟩
  intro o l hl w hw x hx
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  let eM := e.toHomeomorph.toMeasurableEquiv
  let B := closedBall (e.symm o) (3 * l)
  let Q := localGridEnlargedCube o l
  let A (j : Fin 3) : ((Fin 3 → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ (Pi.single j (1 : ℝ))
  let g₀ (j : Fin 3) : (Fin 3 → ℝ) → ℂ := A j ∘ fderiv ℝ w
  let g (j : Fin 3) : Position → ℂ := g₀ j ∘ e
  let F (y : Fin 3 → ℝ) := ‖iteratedFDeriv ℝ 1 w y‖ ^ 2 +
    l ^ 2 * ‖iteratedFDeriv ℝ 2 w y‖ ^ 2 + l ^ 4 * ‖iteratedFDeriv ℝ 3 w y‖ ^ 2
  have hE : MeasurePreserving eM (volume : Measure Position) volume := PiLp.volume_preserving_ofLp (Fin 3)
  have hNormE : ‖e.toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun j ↦ PiLp.norm_apply_le y j)
  have hNormA (j : Fin 3) : ‖A j‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro T
    change ‖T (Pi.single j (1 : ℝ))‖ ≤ 1 * ‖T‖
    exact (T.le_opNorm _).trans_eq (by simp [Pi.norm_single])
  have hwD : ContDiff ℝ ∞ (fderiv ℝ w) := hw.fderiv_right (by simp)
  have hg₀ (j : Fin 3) : ContDiff ℝ ∞ (g₀ j) := (A j).contDiff.comp hwD
  have hg (j : Fin 3) : ContDiff ℝ ∞ (g j) := (hg₀ j).comp e.contDiff
  have hWithin : e.symm x ∈ closedBall (e.symm o) (2 * l) := by
    rw [mem_closedBall, dist_eq_norm, ← map_sub e.symm]
    refine norm_position_of_pointwise_bound (x - o) hl.le (fun j ↦ ?_)
    have hX : x j ∈ Icc (o j) (o j + l) := hx j (mem_univ j)
    change ‖x j - o j‖ ≤ l
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith only [hl.le, hX.1], by linarith only [hX.2]⟩
  have hInside : eM '' B ⊆ Q := by
    rintro _ ⟨y, hy, rfl⟩
    change y ∈ closedBall (e.symm o) (3 * l) at hy
    have hyNorm : ‖y - e.symm o‖ ≤ 3 * l := by simpa only [mem_closedBall, dist_eq_norm] using hy
    refine mem_localGridEnlargedCube_of_norm o (eM y) (le_trans ?_ hyNorm)
    have hEq : (WithLp.ofLp (y - e.symm o) : Fin 3 → ℝ) = eM y - o := by
      change e (y - e.symm o) = e y - o
      rw [map_sub, e.apply_symm_apply]
    rw [positionNorm_eq_displacement, hEq]
  have hDer (j : Fin 3) (y : Position) (k : ℕ) :
      ‖iteratedFDeriv ℝ k (g j) y‖ ≤ ‖iteratedFDeriv ℝ (k + 1) w (e y)‖ := by
    have hm : (k : WithTop ℕ∞) ≤ ∞ := by simp
    change ‖iteratedFDeriv ℝ k (g₀ j ∘ e.toContinuousLinearMap) y‖ ≤ _
    rw [e.toContinuousLinearMap.iteratedFDeriv_comp_right (hg₀ j) y hm]
    calc
      _ ≤ ‖iteratedFDeriv ℝ k (g₀ j) (e y)‖ * ∏ _ : Fin k, ‖e.toContinuousLinearMap‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ ‖iteratedFDeriv ℝ k (g₀ j) (e y)‖ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hNormE)
      _ ≤ ‖A j‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ w) (e y)‖ :=
        (A j).norm_iteratedFDeriv_comp_left hwD.contDiffAt hm
      _ ≤ _ := by
        rw [norm_iteratedFDeriv_fderiv]
        exact mul_le_of_le_one_left (norm_nonneg _) (hNormA j)
  have hComp (j : Fin 3) (y : Position) :
      ‖g j y‖ ^ 2 + l ^ 2 * ‖iteratedFDeriv ℝ 1 (g j) y‖ ^ 2 +
        l ^ 4 * ‖iteratedFDeriv ℝ 2 (g j) y‖ ^ 2 ≤ F (eM y) := by
    have h₀ := hDer j y 0
    rw [norm_iteratedFDeriv_zero] at h₀
    exact add_le_add (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₀ 2)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hDer j y 1) 2) (sq_nonneg l)))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hDer j y 2) 2) (pow_nonneg hl.le 4))
  have hF : Continuous F := (((hw.continuous_iteratedFDeriv (by simp)).norm.pow 2).add
    (continuous_const.mul ((hw.continuous_iteratedFDeriv (by simp)).norm.pow 2))).add
    (continuous_const.mul ((hw.continuous_iteratedFDeriv (by simp)).norm.pow 2))
  have hBound (j : Fin 3) :
      ‖(fderiv ℝ w x) (Pi.single j (1 : ℝ))‖ ^ 2 ≤ C / l ^ 3 * ∫ y in Q, F y := by
    let G (y : Position) := ‖g j y‖ ^ 2 + l ^ 2 * ‖iteratedFDeriv ℝ 1 (g j) y‖ ^ 2 +
      l ^ 4 * ‖iteratedFDeriv ℝ 2 (g j) y‖ ^ 2
    have hG : Continuous G := (((hg j).continuous.norm.pow 2).add
      (continuous_const.mul (((hg j).continuous_iteratedFDeriv (by simp)).norm.pow 2))).add
      (continuous_const.mul (((hg j).continuous_iteratedFDeriv (by simp)).norm.pow 2))
    have h := hSup (e.symm o) l hl (g j) (hg j) (e.symm x) hWithin
    have hgx : g j (e.symm x) = (fderiv ℝ w x) (Pi.single j (1 : ℝ)) := by
      change (fderiv ℝ w (e (e.symm x))) (Pi.single j (1 : ℝ)) = _
      rw [e.apply_symm_apply]
    rw [hgx] at h
    change _ ≤ C / l ^ 3 * ∫ y in B, G y at h
    have hB : IsCompact B := isCompact_closedBall _ _
    have hECont : Continuous eM := e.continuous
    have hInt : (∫ y in B, G y) ≤ ∫ y in B, F (eM y) :=
      integral_mono_ae (hG.continuousOn.integrableOn_compact hB)
        ((hF.comp hECont).continuousOn.integrableOn_compact hB) (Eventually.of_forall (hComp j))
    have hM := hE.setIntegral_image_emb eM.measurableEmbedding F B
    have hMInt : (∫ y in eM '' B, F y) ≤ ∫ y in Q, F y :=
      setIntegral_mono_set (hF.continuousOn.integrableOn_compact (isCompact_localGridEnlargedCube o l))
        (Eventually.of_forall (fun x ↦ show 0 ≤ F x by dsimp only [F]; positivity))
        (Eventually.of_forall (fun _ hx ↦ hInside hx))
    exact h.trans (mul_le_mul_of_nonneg_left (hInt.trans (hM.symm.trans_le hMInt))
      (div_nonneg hC (pow_nonneg hl.le _)))
  calc
    _ ≤ 3 * ∑ j : Fin 3, ‖(fderiv ℝ w x) (Pi.single j (1 : ℝ))‖ ^ 2 :=
      pi_operator_norm_sq_le_sum_coordinate_sq _
    _ ≤ 3 * ∑ _ : Fin 3, C / l ^ 3 * ∫ y in Q, F y :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ ↦ hBound j)) (by norm_num)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
                ring

end
end BoseEinstein
