import BoseEinstein.LocalSobolevCutoff
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Scaling and centering the local Sobolev supremum estimate
-/

namespace BoseEinstein

open Filter Function MeasureTheory Metric Set
open scoped Pointwise ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem setIntegral_closedBall_offset_smul (hE : Module.finrank ℝ E = 3)
    (G : E → ℝ) (a : E) {l : ℝ} (hl : 0 < l) :
    (∫ y in closedBall (0 : E) 3, G (a + l • y)) =
      (l ^ 3)⁻¹ * ∫ y in closedBall a (3 * l), G y := by
  let T := MeasurableEquiv.addLeft a
  have hT : MeasurePreserving T (volume : Measure E) volume := measurePreserving_add_left _ a
  have hPre : T ⁻¹' closedBall a (3 * l) = closedBall (0 : E) (3 * l) := by
    ext y
    change dist (a + y) a ≤ 3 * l ↔ dist y 0 ≤ 3 * l
    rw [dist_eq_norm, dist_eq_norm, add_comm a, add_sub_cancel_right, sub_zero]
  have hShift := hT.setIntegral_preimage_emb T.measurableEmbedding G (closedBall a (3 * l))
  rw [hPre] at hShift
  change (∫ y in closedBall (0 : E) (3 * l), G (a + y)) = _ at hShift
  have hScale := Measure.setIntegral_comp_smul_of_pos (volume : Measure E) (fun y ↦ G (a + y))
    (closedBall (0 : E) 3) hl
  rw [hE, smul_closedBall _ _ (by norm_num : (0 : ℝ) ≤ 3), smul_zero, Real.norm_of_nonneg hl.le,
    mul_comm l 3, smul_eq_mul, hShift] at hScale
  exact hScale

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_iteratedFDeriv_affine_scale_le (g : E → ℂ) (hg : ContDiff ℝ ∞ g) (a : E)
    {l : ℝ} (hl : 0 ≤ l) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y ↦ g (a + l • y)) x‖ ≤ l ^ n * ‖iteratedFDeriv ℝ n g (a + l • x)‖ := by
  let L : E →L[ℝ] E := l • ContinuousLinearMap.id ℝ E
  let gT (y : E) := g (a + y)
  have hL : ‖L‖ ≤ l := by
    dsimp only [L]
    rw [norm_smul, Real.norm_of_nonneg hl]
    exact mul_le_of_le_one_right hl ContinuousLinearMap.norm_id_le
  have hgT : ContDiff ℝ ∞ gT := hg.comp (contDiff_const.add contDiff_id)
  have hD := L.iteratedFDeriv_comp_right hgT x (show (n : WithTop ℕ∞) ≤ ∞ from by simp)
  have hT : iteratedFDeriv ℝ n gT (L x) = iteratedFDeriv ℝ n g (a + L x) :=
    iteratedFDeriv_comp_add_left (f := g) n a (L x)
  change ‖iteratedFDeriv ℝ n (gT ∘ L) x‖ ≤ l ^ n * ‖iteratedFDeriv ℝ n g (a + l • x)‖
  rw [hD, hT]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n g (a + L x)‖ * ∏ _ : Fin n, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ n g (a + l • x)‖ * ‖L‖ ^ n := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl
    _ ≤ _ := by
      rw [mul_comm (l ^ n)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL n) (norm_nonneg _)

set_option maxHeartbeats 1600000 in
/-- In dimension three, a ball of size \(l\) bounds the local supremum by
the integrals of the first three derivative orders with their scaling factors. -/
theorem exists_local_sobolev_supremum_scaled (hE : Module.finrank ℝ E = 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : E) (l : ℝ), 0 < l → ∀ (g : E → ℂ), ContDiff ℝ ∞ g →
      ∀ x ∈ closedBall a (2 * l), ‖g x‖ ^ 2 ≤ C / l ^ 3 *
        ∫ y in closedBall a (3 * l),
          (‖g y‖ ^ 2 + l ^ 2 * ‖iteratedFDeriv ℝ 1 g y‖ ^ 2 + l ^ 4 * ‖iteratedFDeriv ℝ 2 g y‖ ^ 2) := by
  obtain ⟨C, hC, hUnit⟩ := exists_local_sobolev_supremum_unit hE
  refine ⟨C, hC, ?_⟩
  intro a l hl g hg x hx
  let y := l⁻¹ • (x - a)
  let p (z : E) := a + l • z
  let w (z : E) := g (p z)
  let B := closedBall (0 : E) 3
  let F (z : E) := ‖g z‖ ^ 2 + l ^ 2 * ‖iteratedFDeriv ℝ 1 g z‖ ^ 2 +
    l ^ 4 * ‖iteratedFDeriv ℝ 2 g z‖ ^ 2
  let S (z : E) := ‖w z‖ ^ 2 + ‖iteratedFDeriv ℝ 1 w z‖ ^ 2 + ‖iteratedFDeriv ℝ 2 w z‖ ^ 2
  have hy : y ∈ closedBall (0 : E) 2 := by
    rw [mem_closedBall, dist_eq_norm] at hx
    change dist (l⁻¹ • (x - a)) 0 ≤ 2
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hl.le), ← div_eq_inv_mul]
    exact (div_le_iff₀ hl).2 hx
  have hp : Continuous p := continuous_const.add (continuous_const_smul l)
  have hw : ContDiff ℝ ∞ w := hg.comp (contDiff_const.add (contDiff_id.const_smul l))
  have hx' : p y = x := by
    change a + l • (l⁻¹ • (x - a)) = x
    rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul, add_comm, sub_add_cancel]
  have hD₁ (z : E) : ‖iteratedFDeriv ℝ 1 w z‖ ^ 2 ≤ l ^ 2 * ‖iteratedFDeriv ℝ 1 g (p z)‖ ^ 2 := by
    have h := norm_iteratedFDeriv_affine_scale_le g hg a hl.le 1 z
    simpa only [pow_one, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2
  have hD₂ (z : E) : ‖iteratedFDeriv ℝ 2 w z‖ ^ 2 ≤ l ^ 4 * ‖iteratedFDeriv ℝ 2 g (p z)‖ ^ 2 := by
    have h := norm_iteratedFDeriv_affine_scale_le g hg a hl.le 2 z
    simpa only [mul_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide] using
      pow_le_pow_left₀ (norm_nonneg _) h 2
  have hPoint (z : E) : S z ≤ F (p z) := add_le_add (add_le_add le_rfl (hD₁ z)) (hD₂ z)
  have hS : Continuous S := ((hw.continuous.norm.pow 2).add
    ((hw.continuous_iteratedFDeriv (by simp)).norm.pow 2)).add
    ((hw.continuous_iteratedFDeriv (by simp)).norm.pow 2)
  have hF : Continuous F := ((hg.continuous.norm.pow 2).add
    (continuous_const.mul ((hg.continuous_iteratedFDeriv (by simp)).norm.pow 2))).add
    (continuous_const.mul ((hg.continuous_iteratedFDeriv (by simp)).norm.pow 2))
  have hB : IsCompact B := isCompact_closedBall _ _
  have hIC : (∫ z in B, S z) ≤ ∫ z in B, F (p z) :=
    integral_mono_ae (hS.continuousOn.integrableOn_compact hB)
      ((hF.comp hp).continuousOn.integrableOn_compact hB) (Eventually.of_forall hPoint)
  have hUnitBound := hUnit w hw y hy
  change ‖g (p y)‖ ^ 2 ≤ C * (∫ z in B, S z) at hUnitBound
  rw [hx'] at hUnitBound
  have hChange : (∫ z in B, F (p z)) = (l ^ 3)⁻¹ * ∫ z in closedBall a (3 * l), F z :=
    setIntegral_closedBall_offset_smul hE F a hl
  calc
    ‖g x‖ ^ 2 ≤ C * (∫ z in B, S z) := hUnitBound
    _ ≤ C * (∫ z in B, F (p z)) := mul_le_mul_of_nonneg_left hIC hC
    _ = _ := by rw [hChange, div_eq_mul_inv, mul_assoc]

end
end BoseEinstein
