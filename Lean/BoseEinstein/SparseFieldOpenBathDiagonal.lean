import BoseEinstein.SparseFieldTiltedStationarity
import BoseEinstein.SparseFieldSmoothingEndpoint

/-! The open static-field bath can be bounded by the closed diagonals. -/

namespace BoseEinstein

open MeasureTheory Set Function
open OAI.HardSphere
open scoped ENNReal NNReal

open private measurable_wholePeriodInteractingFieldKernel wholePeriodInteractingFieldKernel_swap_relabel from BoseEinstein.SparseFieldTiltedStationarity

noncomputable section

private def sparseFieldSymmetricRow (b : Box) (K : LabelledEndpoints b → ℝ≥0∞)
    (X Y : Configuration b) : ℝ≥0∞ :=
  (b.particles.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin b.particles),
    K (X, relabelConfiguration b σ Y)

private theorem measurable_sparseFieldSymmetricRow_left (b : Box) {K : LabelledEndpoints b → ℝ≥0∞}
    (hK : Measurable K) (Y : Configuration b) : Measurable (fun X ↦ sparseFieldSymmetricRow b K X Y) := by
  unfold sparseFieldSymmetricRow
  exact (Finset.measurable_fun_sum _ (fun σ _ ↦ hK.comp (measurable_id.prodMk measurable_const))).const_mul _

private theorem sparseFieldSymmetricRow_relabel_left (b : Box) {K : LabelledEndpoints b → ℝ≥0∞}
    (hK : ∀ σ X Y, K (relabelConfiguration b σ X, relabelConfiguration b σ Y) = K (X, Y))
    (σ : Equiv.Perm (Fin b.particles)) (X Y : Configuration b) :
    sparseFieldSymmetricRow b K (relabelConfiguration b σ X) Y = sparseFieldSymmetricRow b K X Y := by
  unfold sparseFieldSymmetricRow
  congr 1
  calc
    _ = ∑ τ : Equiv.Perm (Fin b.particles), K (X, relabelConfiguration b (τ * σ⁻¹) Y) := by
      apply Finset.sum_congr rfl
      intro τ _
      have h : relabelConfiguration b σ (relabelConfiguration b (τ * σ⁻¹) Y) =
          relabelConfiguration b τ Y := by
        funext i k
        simp only [relabelConfiguration_apply, Equiv.Perm.mul_apply]
        change Y (τ (σ.symm (σ i))) k = Y (τ i) k
        rw [Equiv.symm_apply_apply]
      rw [← h, hK]
    _ = _ := (Equiv.sum_comp (Equiv.mulRight σ⁻¹) (fun τ ↦ K (X, relabelConfiguration b τ Y)))

private theorem sparseField_lintegral_raw_mul_symm_eq (b : Box) {K : LabelledEndpoints b → ℝ≥0∞}
    (hK : Measurable K)
    (hCov : ∀ σ X Y, K (relabelConfiguration b σ X, relabelConfiguration b σ Y) = K (X, Y))
    (X Y : Configuration b) :
    (∫⁻ W : Configuration b, K (W, X) * sparseFieldSymmetricRow b K W Y) =
      ∫⁻ W : Configuration b, sparseFieldSymmetricRow b K W X * sparseFieldSymmetricRow b K W Y := by
  let H (W : Configuration b) := sparseFieldSymmetricRow b K W Y
  let F (σ : Equiv.Perm (Fin b.particles)) (W : Configuration b) := K (W, relabelConfiguration b σ X) * H W
  have hF (σ : Equiv.Perm (Fin b.particles)) : Measurable (F σ) :=
    (hK.comp (measurable_id.prodMk measurable_const)).mul (measurable_sparseFieldSymmetricRow_left b hK Y)
  have hSame (σ : Equiv.Perm (Fin b.particles)) : (∫⁻ W, F σ W) = ∫⁻ W, K (W, X) * H W := by
    rw [← (measurePreserving_relabelConfiguration b σ).lintegral_comp_emb
      (relabelConfiguration b σ).measurableEmbedding (F σ)]
    apply lintegral_congr
    intro W
    unfold F H
    rw [hCov, sparseFieldSymmetricRow_relabel_left b hCov]
  symm
  let N : ℝ≥0∞ := b.particles.factorial
  calc
    _ = ∫⁻ W : Configuration b, N⁻¹ * (∑ σ, F σ W) := by
      apply lintegral_congr
      intro W
      simp only [sparseFieldSymmetricRow, N, F, H, mul_assoc, Finset.sum_mul]
    _ = N⁻¹ * ∑ σ, ∫⁻ W, F σ W := by
      rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ (fun σ _ ↦ hF σ)), lintegral_finsetSum]
      exact fun σ _ ↦ hF σ
    _ = _ := by
      simp_rw [hSame]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, ENNReal.inv_mul_cancel (by simp [N, Nat.factorial_ne_zero]) (by simp [N]), one_mul]

/-- The bosonic open bath weight, averaged over the physical permutations. -/
def wholePeriodAveragedOpenBathWeight (b : Box) (v : Interaction) (t : ℝ)
    (w : Torus b.side → ℝ) (root : Fin b.particles) (x y : Torus b.side) : ℝ≥0∞ :=
  (b.particles.factorial : ℝ≥0∞)⁻¹ *
    ∑ σ : Equiv.Perm (Fin b.particles), wholePeriodOpenBathWeight b v t w root σ x y

private theorem wholePeriodAveragedOpenBathWeight_eq_rows (b : Box) (v : Interaction) (t : ℝ)
    {w : Torus b.side → ℝ} (hw : Measurable w) (root : Fin b.particles) (x y : Torus b.side) :
    let K := wholePeriodInteractingFieldKernel b v t w
    let R := splitRootConfiguration b root
    wholePeriodAveragedOpenBathWeight b v t w root x y =
      ∫⁻ d : BathConfiguration b root, ∫⁻ z : Configuration b,
        sparseFieldSymmetricRow b K z (R.symm (x, d)) *
          sparseFieldSymmetricRow b K z (R.symm (y, d)) := by
  intro K R
  let X := Configuration b
  let D := BathConfiguration b root
  let μ : Measure X := volume
  let ν : Measure D := volume
  let A (p : X × D) := R.symm (x, p.2)
  let B (p : X × D) := R.symm (y, p.2)
  let G (σ : Equiv.Perm (Fin b.particles)) (p : X × D) := K (p.1, A p) * K (p.1, relabelConfiguration b σ (B p))
  have hK : Measurable K := measurable_wholePeriodInteractingFieldKernel b v hw t
  have hA : Measurable A := R.symm.measurable.comp (measurable_const.prodMk measurable_snd)
  have hB : Measurable B := R.symm.measurable.comp (measurable_const.prodMk measurable_snd)
  have hG (σ : Equiv.Perm (Fin b.particles)) : Measurable (G σ) :=
    (hK.comp (measurable_fst.prodMk hA)).mul
      (hK.comp (measurable_fst.prodMk ((relabelConfiguration b σ).measurable.comp hB)))
  let N : ℝ≥0∞ := b.particles.factorial
  have hN : Measurable (fun p : X × D ↦ N⁻¹ * ∑ σ, G σ p) :=
    (Finset.measurable_fun_sum _ (fun σ _ ↦ hG σ)).const_mul _
  calc
    _ = ∫⁻ p : X × D, N⁻¹ * ∑ σ, G σ p ∂(μ.prod ν) := by
      change N⁻¹ * (∑ σ, ∫⁻ p, G σ p ∂(μ.prod ν)) = _
      rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ (fun σ _ ↦ hG σ)),
        lintegral_finsetSum _ (fun σ _ ↦ hG σ)]
    _ = ∫⁻ d : D, ∫⁻ z : X, K (z, R.symm (x, d)) * sparseFieldSymmetricRow b K z (R.symm (y, d)) ∂μ ∂ν := by
      rw [lintegral_prod_symm' _ hN]
      apply lintegral_congr
      intro d
      apply lintegral_congr
      intro z
      simp only [G, A, B, sparseFieldSymmetricRow, N, ← Finset.mul_sum]
      ac_rfl
    _ = _ := by
      apply lintegral_congr
      intro d
      exact sparseField_lintegral_raw_mul_symm_eq b hK
        (wholePeriodInteractingFieldKernel_relabel b v t w) _ _

private theorem twice_ennreal_mul_le_sq_add_sq (a b : ℝ≥0∞) :
    2 * (a * b) ≤ a * a + b * b := by
  by_cases ha : a = ∞
  · simp [ha]
  by_cases hb : b = ∞
  · simp [hb]
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  exact_mod_cast (show 2 * ((a : ℝ) * (b : ℝ)) ≤ (a : ℝ) * a + (b : ℝ) * b from by
    nlinarith only [sq_nonneg ((a : ℝ) - (b : ℝ))])

/-- The open static-field bath is bounded by the arithmetic mean of its
closed diagonal weights. This uses the relabeling symmetry of the path
kernel and requires no spectral identification of the tilted state. -/
theorem twice_wholePeriodAveragedOpenBathWeight_le_diagonals (b : Box) (v : Interaction) (t : ℝ)
    {w : Torus b.side → ℝ} (hw : Measurable w) (root : Fin b.particles) (x y : Torus b.side) :
    2 * wholePeriodAveragedOpenBathWeight b v t w root x y ≤
      wholePeriodAveragedOpenBathWeight b v t w root x x +
        wholePeriodAveragedOpenBathWeight b v t w root y y := by
  let K := wholePeriodInteractingFieldKernel b v t w
  let R := splitRootConfiguration b root
  let J (x : Torus b.side) (p : BathConfiguration b root × Configuration b) :=
    sparseFieldSymmetricRow b K p.2 (R.symm (x, p.1))
  have hK := measurable_wholePeriodInteractingFieldKernel b v hw t
  have hJ (x : Torus b.side) : Measurable (J x) := by
    unfold J sparseFieldSymmetricRow
    refine (Finset.measurable_fun_sum _ (fun σ _ ↦ ?_)).const_mul _
    exact hK.comp (measurable_snd.prodMk ((relabelConfiguration b σ).measurable.comp
      (R.symm.measurable.comp (measurable_const.prodMk measurable_fst))))
  have hDiag (x : Torus b.side) (d : BathConfiguration b root) :
      Measurable (fun z : Configuration b ↦ J x (d, z) * J x (d, z)) :=
    ((hJ x).mul (hJ x)).comp measurable_prodMk_left
  have hDiag' (x : Torus b.side) :
      Measurable (fun d : BathConfiguration b root ↦ ∫⁻ z, J x (d, z) * J x (d, z)) :=
    ((hJ x).mul (hJ x)).lintegral_prod_right'
  simp only [wholePeriodAveragedOpenBathWeight_eq_rows b v t hw]
  change 2 * (∫⁻ d, ∫⁻ z, J x (d, z) * J y (d, z)) ≤
    (∫⁻ d, ∫⁻ z, J x (d, z) * J x (d, z)) + (∫⁻ d, ∫⁻ z, J y (d, z) * J y (d, z))
  rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
    ← lintegral_add_left (hDiag' x)]
  apply lintegral_mono
  intro d
  change 2 * (∫⁻ z, J x (d, z) * J y (d, z)) ≤
    (∫⁻ z, J x (d, z) * J x (d, z)) + (∫⁻ z, J y (d, z) * J y (d, z))
  rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞), ← lintegral_add_left (hDiag x d)]
  exact lintegral_mono (fun z ↦ twice_ennreal_mul_le_sq_add_sq (J x (d, z)) (J y (d, z)))

private theorem sparseFieldSymmetricRow_swap (b : Box) (v : Interaction) (t : ℝ)
    {w : Torus b.side → ℝ} (hw : Measurable w) (X Y : Configuration b) :
    sparseFieldSymmetricRow b (wholePeriodInteractingFieldKernel b v t w) X Y =
      sparseFieldSymmetricRow b (wholePeriodInteractingFieldKernel b v t w) Y X := by
  unfold sparseFieldSymmetricRow
  congr 1
  calc
    _ = ∑ σ : Equiv.Perm (Fin b.particles),
        wholePeriodInteractingFieldKernel b v t w (Y, relabelConfiguration b σ.symm X) := by
      apply Finset.sum_congr rfl
      intro σ _
      exact wholePeriodInteractingFieldKernel_swap_relabel b v t hw σ X Y
    _ = _ := Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin b.particles)))
      (fun σ ↦ wholePeriodInteractingFieldKernel b v t w (Y, relabelConfiguration b σ X))

/-- The sum of normalized open-bath diagonals equals the one-body position
density of the tilted cut law, with the same static potential on both sides. -/
theorem normalize_sum_wholePeriodAveragedOpenBathWeight_diagonal_eq_cutOneBody
    (b : Box) (v : Interaction) (T : Temperature) {w : Torus b.side → ℝ} (hw : Measurable w)
    (x : Torus b.side) :
    (canonicalStaticFieldLoopMeasure b v T w (-1) univ)⁻¹ *
      (∑ root : Fin b.particles, wholePeriodAveragedOpenBathWeight b v (T.val⁻¹ / 2) w root x x) =
    canonicalStaticFieldCutOneBodyDensity b v T w (-1) x := by
  let t := T.val⁻¹ / 2
  let K := wholePeriodInteractingFieldKernel b v t w
  let V := (canonicalStaticFieldLoopMeasure b v T w (-1) univ)⁻¹
  let S (Y : Configuration b) := ∫⁻ W : Configuration b, K (W, Y) * sparseFieldSymmetricRow b K W Y
  have hK : Measurable K := measurable_wholePeriodInteractingFieldKernel b v hw t
  have hS : Measurable S := by
    let F (p : LabelledEndpoints b) := K (p.2, p.1) * sparseFieldSymmetricRow b K p.2 p.1
    have hRow : Measurable (fun p : LabelledEndpoints b ↦ sparseFieldSymmetricRow b K p.2 p.1) := by
      unfold sparseFieldSymmetricRow
      refine (Finset.measurable_fun_sum _ (fun σ _ ↦ ?_)).const_mul _
      exact hK.comp (measurable_snd.prodMk ((relabelConfiguration b σ).measurable.comp measurable_fst))
    have hF : Measurable F := (hK.comp measurable_swap).mul hRow
    exact hF.lintegral_prod_right'
  have hKernel : staticFieldEndpointKernel b v t w ((-1 : ℝ) / T.val / 2) = K := by
    have hT : (-1 : ℝ) / T.val / 2 = -t := by rw [neg_div, neg_div, one_div]
    unfold staticFieldEndpointKernel K wholePeriodInteractingFieldKernel
    rw [hT]
    rfl
  have hDensity (X : Configuration b) : V * S X = canonicalStaticFieldCutConfigurationDensity b v T w (-1) X := by
    unfold S canonicalStaticFieldCutConfigurationDensity
    have hM : Measurable (fun W : Configuration b ↦ K (W, X) * sparseFieldSymmetricRow b K W X) :=
      (hK.comp (measurable_id.prodMk measurable_const)).mul (measurable_sparseFieldSymmetricRow_left b hK X)
    rw [← lintegral_const_mul V hM]
    apply lintegral_congr
    intro W
    unfold canonicalStaticFieldEndpointDensity
    change V * (K (W, X) * sparseFieldSymmetricRow b K W X) = V *
      (ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin b.particles), staticFieldEndpointKernel b v t w ((-1 : ℝ) / T.val / 2) (X, W) *
          staticFieldEndpointKernel b v t w ((-1 : ℝ) / T.val / 2) (X, relabelConfiguration b σ W))
    have hM : ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) = (b.particles.factorial : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
    have hSwap : K (W, X) = K (X, W) := wholePeriodInteractingFieldKernel_symm b v t hw (W, X)
    have hRowSwap : sparseFieldSymmetricRow b K W X = sparseFieldSymmetricRow b K X W :=
      sparseFieldSymmetricRow_swap b v t hw W X
    rw [hRowSwap, hSwap, hKernel, hM, sparseFieldSymmetricRow, ← Finset.mul_sum]
    ac_rfl
  unfold canonicalStaticFieldCutOneBodyDensity
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro root _
  let R := splitRootConfiguration b root
  have hSR : Measurable (fun d : BathConfiguration b root ↦ S (R.symm (x, d))) :=
    hS.comp (R.symm.measurable.comp (measurable_const.prodMk measurable_id))
  rw [wholePeriodAveragedOpenBathWeight_eq_rows b v t hw]
  have hDiag : (∫⁻ d : BathConfiguration b root, ∫⁻ W : Configuration b,
        sparseFieldSymmetricRow b K W (R.symm (x, d)) * sparseFieldSymmetricRow b K W (R.symm (x, d))) =
      ∫⁻ d : BathConfiguration b root, S (R.symm (x, d)) := by
    apply lintegral_congr
    intro d
    exact (sparseField_lintegral_raw_mul_symm_eq b hK
      (wholePeriodInteractingFieldKernel_relabel b v t w) _ _).symm
  rw [hDiag, ← lintegral_const_mul V hSR]
  exact lintegral_congr (fun d ↦ hDensity (R.symm (x, d)))

/-- The normalized sum of open bath weights is majorized by the exact
one-body density at its two endpoints. -/
theorem normalize_sum_wholePeriodAveragedOpenBathWeight_le_cutOneBody
    (b : Box) (v : Interaction) (T : Temperature) {w : Torus b.side → ℝ} (hw : Measurable w)
    (x y : Torus b.side) :
    (canonicalStaticFieldLoopMeasure b v T w (-1) univ)⁻¹ *
      (∑ root : Fin b.particles, wholePeriodAveragedOpenBathWeight b v (T.val⁻¹ / 2) w root x y) ≤
    (2 : ℝ≥0∞)⁻¹ * (canonicalStaticFieldCutOneBodyDensity b v T w (-1) x +
      canonicalStaticFieldCutOneBodyDensity b v T w (-1) y) := by
  let V := (canonicalStaticFieldLoopMeasure b v T w (-1) univ)⁻¹
  let t := T.val⁻¹ / 2
  let A (x y : Torus b.side) := ∑ root : Fin b.particles, wholePeriodAveragedOpenBathWeight b v t w root x y
  have h : 2 * A x y ≤ A x x + A y y := by
    simp only [A, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun root _ ↦ twice_wholePeriodAveragedOpenBathWeight_le_diagonals b v t hw root x y
  have h' := mul_le_mul_of_nonneg_left h (zero_le (a := V))
  rw [mul_add, normalize_sum_wholePeriodAveragedOpenBathWeight_diagonal_eq_cutOneBody b v T hw x,
    normalize_sum_wholePeriodAveragedOpenBathWeight_diagonal_eq_cutOneBody b v T hw y] at h'
  have h₂ : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hRearrange : V * A x y = (2 : ℝ≥0∞)⁻¹ * (V * (2 * A x y)) := by
    calc
      _ = ((2 : ℝ≥0∞)⁻¹ * 2) * (V * A x y) := by rw [h₂, one_mul]
      _ = _ := by ac_rfl
  rw [hRearrange]
  exact mul_le_mul_of_nonneg_left h' zero_le

/-- The two field-weighted bridges paired with the normalized open bath
are bounded by one free convolution of the physical tilted density. -/
theorem lintegral_normalized_wholePeriodOpenBathFieldPair_le
    (b : Box) (v : Interaction) (T : Temperature) {w : Torus b.side → ℝ} (hw : Measurable w)
    {l : ℝ} (hl : 0 < l) (c : ℝ≥0∞)
    (hHeat : ∀ x y, wholePeriodOneParticleFieldKernel b.side l w (x, y) ≤
      c * freeTorusHeatKernel b.side l x y) (x : Torus b.side) :
    let V := (canonicalStaticFieldLoopMeasure b v T w (-1) univ)⁻¹
    let n := canonicalStaticFieldCutOneBodyDensity b v T w (-1)
    (∫⁻ y : Torus b.side, ∫⁻ z : Torus b.side,
      wholePeriodOneParticleFieldKernel b.side l w (y, x) *
        (V * (∑ root : Fin b.particles, wholePeriodAveragedOpenBathWeight b v (T.val⁻¹ / 2) w root z y)) *
        wholePeriodOneParticleFieldKernel b.side l w (x, z)) ≤
      c * c * ∫⁻ y : Torus b.side, freeTorusHeatKernel b.side l x y * n y := by
  intro V n
  let K := wholePeriodOneParticleFieldKernel b.side l w
  let g := freeTorusHeatKernel b.side l
  let W (z y : Torus b.side) :=
    V * (∑ root : Fin b.particles, wholePeriodAveragedOpenBathWeight b v (T.val⁻¹ / 2) w root z y)
  have hn : Measurable n := Finset.measurable_sum _ fun root _ ↦
    ((measurable_canonicalStaticFieldCutConfigurationDensity b v T hw (-1)).comp
      (splitRootConfiguration b root).symm.measurable).lintegral_prod_right'
  have hPair (y z : Torus b.side) : K (y, x) * W z y * K (x, z) ≤
      (2 : ℝ≥0∞)⁻¹ * (c * c) * g y x * (n y + n z) * g x z := by
    have hD := normalize_sum_wholePeriodAveragedOpenBathWeight_le_cutOneBody b v T hw z y
    change W z y ≤ (2 : ℝ≥0∞)⁻¹ * (n z + n y) at hD
    rw [add_comm (n z)] at hD
    exact (mul_le_mul' (mul_le_mul' (hHeat y x) hD) (hHeat x z)).trans_eq (by dsimp only [g]; ac_rfl)
  have h₂ : 2 * (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have h := sparseField_lintegral_freeHeatEndpointPair_le b.side hl x n hn
    (fun y z ↦ K (y, x) * W z y * K (x, z)) ((2 : ℝ≥0∞)⁻¹ * (c * c)) hPair
  rw [← mul_assoc, h₂, one_mul] at h
  exact h

end
end BoseEinstein

