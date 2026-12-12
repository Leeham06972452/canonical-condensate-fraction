import BoseEinstein.CanonicalTwoCutDiagonal
import BoseEinstein.CanonicalTerminalCountMean

/-! The interacting bath kernel is bounded by its canonical particle density. -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere
open scoped ENNReal Classical

noncomputable section

open private uniformConfigurationShift from BoseEinstein.CuttingTranslations
open private loopBranchWeight_commonShift from BoseEinstein.CanonicalTerminalCountMean

private theorem interactionKernel_shift (b : Box) (v : Interaction) (t : ℝ)
    (z : Torus b.side) (X Y : Configuration b) :
    let a := uniformConfigurationShift b z
    interactionKernel b v t (X + a, Y + a) = interactionKernel b v t (X, Y) := by
  intro a
  have h := lintegral_congr (μ := loopBranchReference b)
    (loopBranchWeight_commonShift b v t z (X, Y))
  rw [lintegral_loopBranchWeight, lintegral_loopBranchWeight] at h
  exact congrArg ENNReal.toReal h

private theorem openRootDensity_shift (b : Box) (v : Interaction) (t : ℝ)
    (j : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) (x y z : Torus b.side) :
    openRootDensity b v t j σ (x + z) (y + z) = openRootDensity b v t j σ x y := by
  let a := uniformConfigurationShift b z
  let c : BathConfiguration b j := fun _ ↦ z
  let _ := configurationVolume_isAddHaarMeasure b
  let _ := localState_torusVolume_isAddHaarMeasure b.side
  let _ : (volume : Measure (Configuration b)).IsAddRightInvariant := IsAddLeftInvariant.isAddRightInvariant
  let _ : (volume : Measure (BathConfiguration b j)).IsAddRightInvariant := IsAddLeftInvariant.isAddRightInvariant
  let hX := measurePreserving_add_right (volume : Measure (Configuration b)) a
  let hY := measurePreserving_add_right (volume : Measure (BathConfiguration b j)) c
  unfold openRootDensity
  rw [← hX.lintegral_comp_emb (MeasurableEquiv.addRight a).measurableEmbedding]
  apply lintegral_congr
  intro X
  rw [← hY.lintegral_comp_emb (MeasurableEquiv.addRight c).measurableEmbedding]
  apply lintegral_congr
  intro Y
  have hMerge (w : Torus b.side) : (splitRootConfiguration b j).symm (w + z, Y + c) =
      (splitRootConfiguration b j).symm (w, Y) + a := by
    funext i
    by_cases hi : i = j
    · subst i
      simp only [Pi.add_apply, mergeRootConfiguration_root, a, uniformConfigurationShift]
    · have h₁ := mergeRootConfiguration_bath b j (w + z) (Y + c) ⟨i, hi⟩
      have h₂ := mergeRootConfiguration_bath b j w Y ⟨i, hi⟩
      change (splitRootConfiguration b j).symm (w + z, Y + c) i = (Y + c) ⟨i, hi⟩ at h₁
      rw [h₁]
      change Y ⟨i, hi⟩ + z = (splitRootConfiguration b j).symm (w, Y) i + z
      exact congrArg (· + z) h₂.symm
  have hRelabel (U : Configuration b) : relabelConfiguration b σ (U + a) = relabelConfiguration b σ U + a := by
    funext i
    simp only [relabelConfiguration_apply, Pi.add_apply, a, uniformConfigurationShift]
  change ENNReal.ofReal (openRootPair b v t j σ (X + a) (Y + c) (x + z) (y + z)) = _
  unfold openRootPair
  rw [hMerge x, hMerge y, hRelabel, interactionKernel_shift b v t z, interactionKernel_shift b v t z]

private theorem openRootDensity_diag_mul_volume (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (j : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) (x : Torus b.side) :
    openRootDensity b v t j σ x x * (volume : Measure (Torus b.side)) univ =
      (fixedPermutationLoopMeasure b v t σ) univ := by
  have h := congrArg (fun m : Measure (Torus b.side) ↦ m univ)
    (map_fixedTwoCutLoopMeasure_root_eq_openRootDensityDiagonal b v ht j (Equiv.refl _) σ)
  have hMeas : Measurable (fun p : LoopPathSample b ↦ p.1.2 j) :=
    (measurable_pi_apply j).comp measurable_fst.snd
  rw [Measure.map_apply hMeas MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have hEq : fixedTwoCutLoopMeasure b v t (Equiv.refl _) σ = fixedPermutationLoopMeasure b v t σ := by
    have he (u : Configuration b) : relabelConfiguration b (Equiv.refl _) u = u := by ext; simp
    unfold fixedTwoCutLoopMeasure fixedPermutationLoopMeasure loopSampleWeight
    simp only [he, Prod.eta]
  rw [hEq] at h
  have hPerm : σ * (Equiv.refl (Fin b.particles)).symm = σ := mul_one σ
  simp only [openRootDensityTwoCuts_eq, hPerm] at h
  have hConstant (y : Torus b.side) : openRootDensity b v t j σ y y = openRootDensity b v t j σ x x := by
    have hy : x + (y - x) = y := by abel
    simpa only [hy] using openRootDensity_shift b v t j σ x x (y - x)
  simp only [hConstant, lintegral_const] at h
  exact h.symm

/-- The canonical diagonal at every root position equals the uniform
particle density, including for the actual interacting bath. -/
theorem canonicalOpenCycleKernel_eq_density_diag (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (x : Torus b.side) :
    canonicalOpenCycleKernel b v T x x = (b.particles : ℝ≥0∞) /
      (volume : Measure (Torus b.side)) univ := by
  let μ : Measure (Torus b.side) := volume
  let Z := ENNReal.ofReal (interactionPartitionFunction b v T)
  let Nf := (b.particles.factorial : ℝ≥0∞)
  let t := T.val⁻¹ / 2
  let P := Equiv.Perm (Fin b.particles)
  let M (σ : P) := fixedPermutationLoopMeasure b v t σ
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hμ : μ univ ≠ 0 := by
    have hVol := localState_torusVolumeReal b.side
    exact fun h ↦ (pow_pos b.side.property 3).ne' (by simpa [measureReal_def, h, μ] using hVol.symm)
  have hS : Z⁻¹ * Nf⁻¹ * ∑ σ : P, M σ univ = 1 := by
    let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
    have h := measure_univ (μ := canonicalLoopMeasure b v T)
    have hMap (σ : P) : ((M σ).map (fun p : LoopPathSample b ↦ (σ, p))) univ = M σ univ := by
      rw [Measure.map_apply (show Measurable (fun p : LoopPathSample b ↦ (σ, p)) from
        measurable_const.prodMk measurable_id) MeasurableSet.univ, preimage_univ]
    simp only [canonicalLoopMeasure, permutationLoopMeasure, Measure.smul_apply, smul_eq_mul,
      Measure.finsetSum_apply, ← mul_assoc, ENNReal.ofReal_inv_of_pos (by positivity : 0 < (b.particles.factorial : ℝ)),
      ENNReal.ofReal_natCast] at h
    change Z⁻¹ * Nf⁻¹ * ∑ σ : P, ((M σ).map (fun p : LoopPathSample b ↦ (σ, p))) univ = 1 at h
    simpa only [hMap] using h
  apply (ENNReal.eq_div_iff hμ (measure_ne_top μ _)).2
  rw [mul_comm (μ univ)]
  change (Z⁻¹ * Nf⁻¹ * ∑ j : Fin b.particles, ∑ σ : P, openRootDensity b v t j σ x x) * μ univ = _
  rw [mul_assoc, Finset.sum_mul]
  simp_rw [Finset.sum_mul]
  change Z⁻¹ * Nf⁻¹ * (∑ j : Fin b.particles, ∑ σ : P,
    openRootDensity b v t j σ x x * (volume : Measure (Torus b.side)) univ) = _
  simp_rw [openRootDensity_diag_mul_volume b v ht]
  rw [Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (b.particles : ℝ≥0∞) * (Z⁻¹ * Nf⁻¹ * ∑ σ : P, M σ univ) = _
  rw [hS, mul_one]

set_option maxHeartbeats 700000 in
private theorem sum_openRootDensityTwoCuts_le_diagonals (b : Box) (v : Interaction) (t : ℝ)
    (j : Fin b.particles) (x y : Torus b.side) :
    let P := Equiv.Perm (Fin b.particles)
    let D w z := ∑ τ : P, ∑ σ : P, openRootDensityTwoCuts b v t j τ σ w z
    (2 : ℝ≥0∞) * D x y ≤ D x x + D y y := by
  intro P D
  let C := Configuration b
  let B := BathConfiguration b j
  let W (τ : P) (w : Torus b.side) (p : C × B) :=
    interactionKernel b v t (p.1, relabelConfiguration b τ ((splitRootConfiguration b j).symm (w, p.2)))
  let K (w : Torus b.side) (p : C × B) := ∑ τ : P, W τ w p
  have hW (τ : P) (w : Torus b.side) : Measurable (W τ w) :=
    (measurable_interactionKernel b v t).comp (measurable_fst.prodMk
      ((relabelConfiguration b τ).measurable.comp
        ((splitRootConfiguration b j).symm.measurable.comp (measurable_const.prodMk measurable_snd))))
  have hK (w : Torus b.side) : Measurable (K w) := Finset.measurable_fun_sum _ (fun τ _ ↦ hW τ w)
  have hProd (w z : Torus b.side) : Measurable (fun p ↦ ENNReal.ofReal (K w p * K z p)) :=
    ((hK w).mul (hK z)).ennreal_ofReal
  have hW₀ (τ : P) (w : Torus b.side) (p : C × B) : 0 ≤ W τ w p := interactionKernel_nonneg b v t _
  have hK₀ (w : Torus b.side) (p : C × B) : 0 ≤ K w p := Finset.sum_nonneg (fun τ _ ↦ hW₀ τ w p)
  have hPair (τ σ : P) (w z : Torus b.side) :
      Measurable (fun p : C × B ↦ ENNReal.ofReal (W τ w p * W σ z p)) :=
    ((hW τ w).mul (hW σ z)).ennreal_ofReal
  have hExpand (w z : Torus b.side) : D w z = ∫⁻ p : C × B, ENNReal.ofReal (K w p * K z p)
      ∂(volume : Measure C).prod (volume : Measure B) := by
    rw [lintegral_prod _ (hProd w z).aemeasurable]
    have hPoint (p : C × B) : ENNReal.ofReal (K w p * K z p) =
        ∑ τ : P, ∑ σ : P, ENNReal.ofReal (W τ w p * W σ z p) := by
      dsimp only [K]
      rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun τ _ ↦ mul_nonneg (hW₀ τ w p) (hK₀ z p))]
      apply Finset.sum_congr rfl
      intro τ _
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ mul_nonneg (hW₀ τ w p) (hW₀ σ z p))]
    simp_rw [hPoint]
    let G (τ σ : P) (X : C) (Y : B) := ENNReal.ofReal (W τ w (X, Y) * W σ z (X, Y))
    have hG (τ σ : P) (X : C) : Measurable (G τ σ X) := (hPair τ σ w z).comp measurable_prodMk_left
    have hG' (τ σ : P) : Measurable (fun X ↦ ∫⁻ Y, G τ σ X Y) := (hPair τ σ w z).lintegral_prod_right'
    have hInner (X : C) : (∫⁻ Y : B, ∑ τ : P, ∑ σ : P, G τ σ X Y) =
        ∑ τ : P, ∑ σ : P, ∫⁻ Y : B, G τ σ X Y := by
      rw [lintegral_finsetSum _ (f := fun τ Y ↦ ∑ σ : P, G τ σ X Y)
        (fun τ _ ↦ Finset.measurable_fun_sum _ (fun σ _ ↦ hG τ σ X))]
      apply Finset.sum_congr rfl
      intro τ _
      exact lintegral_finsetSum _ (fun σ _ ↦ hG τ σ X)
    change D w z = ∫⁻ X : C, ∫⁻ Y : B, ∑ τ : P, ∑ σ : P, G τ σ X Y
    simp_rw [hInner]
    rw [lintegral_finsetSum _ (f := fun τ X ↦ ∑ σ : P, ∫⁻ Y : B, G τ σ X Y)
      (fun τ _ ↦ Finset.measurable_fun_sum _ (fun σ _ ↦ hG' τ σ))]
    apply Finset.sum_congr rfl
    intro τ _
    exact (lintegral_finsetSum _ (fun σ _ ↦ hG' τ σ)).symm
  rw [hExpand x y, hExpand x x, hExpand y y]
  rw [← lintegral_const_mul _ (hProd x y), ← lintegral_add_left (hProd x x)]
  apply lintegral_mono
  intro p
  change (2 : ℝ≥0∞) * ENNReal.ofReal (K x p * K y p) ≤
    ENNReal.ofReal (K x p * K x p) + ENNReal.ofReal (K y p * K y p)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_add (mul_nonneg (hK₀ x p) (hK₀ x p)) (mul_nonneg (hK₀ y p) (hK₀ y p))]
  exact ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg (K x p - K y p)])

/-- Positivity of the two-cut representation bounds the interacting open
kernel by the canonical density, uniformly in both endpoints. -/
theorem canonicalOpenCycleKernel_le_density (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (x y : Torus b.side) :
    canonicalOpenCycleKernel b v T x y ≤ (b.particles : ℝ≥0∞) /
      (volume : Measure (Torus b.side)) univ := by
  let c := (b.particles : ℝ≥0∞) / (volume : Measure (Torus b.side)) univ
  let Nf : ℝ≥0∞ := b.particles.factorial
  let f := (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ * Nf⁻¹ * Nf⁻¹
  let K w z := canonicalOpenCycleKernel b v T w z
  let D (j : Fin b.particles) w z := ∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles),
    openRootDensityTwoCuts b v (T.val⁻¹ / 2) j τ σ w z
  have h (w z : Torus b.side) : K w z = f * ∑ j, D j w z := canonicalOpenCycleKernel_eq_twoCuts b v T w z
  have hBound : (2 : ℝ≥0∞) * K x y ≤ K x x + K y y := by
    rw [h x y, h x x, h y y, ← mul_add, ← Finset.sum_add_distrib, mul_left_comm 2 f, Finset.mul_sum]
    exact mul_le_mul' le_rfl (Finset.sum_le_sum (fun j _ ↦ sum_openRootDensityTwoCuts_le_diagonals b v _ j x y))
  change K x y ≤ c
  have hDiag (z : Torus b.side) : K z z = c := canonicalOpenCycleKernel_eq_density_diag b v T hZ z
  rw [hDiag x, hDiag y, ← two_mul] at hBound
  exact (ENNReal.mul_le_mul_iff_left (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mp (by simpa only [mul_comm] using hBound)

end
end BoseEinstein
