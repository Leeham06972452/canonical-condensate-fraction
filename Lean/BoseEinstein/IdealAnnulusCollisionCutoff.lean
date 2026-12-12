import BoseEinstein.IdealAnnulusCollisionVolume
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth collision cutoffs for a finite cell

The cutoff is symmetric in the particle labels. Its gradient is of
order the inverse separation radius and is supported in close-pair
neighborhoods.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private def positionBump : ContDiffBump (0 : Fin 3 → ℝ) :=
  ⟨1, 2, zero_lt_one, by norm_num⟩

private theorem fderiv_positionBump_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ (positionBump : (Fin 3 → ℝ) → ℝ) x‖ ≤ C := by
  let f := fderiv ℝ (positionBump : (Fin 3 → ℝ) → ℝ)
  have hf : Continuous f := (positionBump.contDiff (n := 1)).continuous_fderiv (by norm_num)
  have hs : IsCompact (tsupport f) := positionBump.hasCompactSupport.fderiv (𝕜 := ℝ)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left _ _)
  · have he := image_eq_zero_of_notMem_tsupport hx
    change ‖f x‖ ≤ _
    rw [he, norm_zero]
    exact le_max_right _ _

private def scaledPositionDifference {ι : Type*} [Fintype ι] (r : ℝ) (p : ι × ι) :
    (ι → Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  r⁻¹ • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ Fin 3 → ℝ) p.1 -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ Fin 3 → ℝ) p.2)

private theorem scaledPositionDifference_apply {ι : Type*} [Fintype ι]
    (r : ℝ) (p : ι × ι) (x : ι → Fin 3 → ℝ) :
    scaledPositionDifference r p x = r⁻¹ • (x p.1 - x p.2) := rfl

private theorem norm_scaledPositionDifference_le {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 < r) (p : ι × ι) :
    ‖scaledPositionDifference r p‖ ≤ 2 * r⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (inv_nonneg.2 hr.le)) (fun x ↦ ?_)
  rw [scaledPositionDifference_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  calc
    _ ≤ r⁻¹ * (‖x p.1‖ + ‖x p.2‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.2 hr.le)
    _ ≤ r⁻¹ * (‖x‖ + ‖x‖) := mul_le_mul_of_nonneg_left
      (add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _)) (inv_nonneg.2 hr.le)
    _ = _ := by ring

private def pairSeparationCutoff {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ) (p : ι × ι)
    (x : ι → Fin 3 → ℝ) : ℝ :=
  if p.1 = p.2 then 1 else 1 - positionBump (scaledPositionDifference r p x)

private theorem pairSeparationCutoff_eq_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (p : ι × ι) (hp : p.1 = p.2) : pairSeparationCutoff r p = fun _ ↦ 1 :=
  funext fun _ ↦ ite_eq_left hp

private theorem pairSeparationCutoff_eq_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (p : ι × ι) (hp : p.1 ≠ p.2) :
    pairSeparationCutoff r p = fun x ↦ 1 - positionBump (scaledPositionDifference r p x) :=
  funext fun _ ↦ ite_eq_right hp

/-- The symmetric product of the cutoffs for the distinct particle pairs. -/
def separationCutoff {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ) (x : ι → Fin 3 → ℝ) : ℝ :=
  ∏ p : ι × ι, pairSeparationCutoff r p x

private theorem pairSeparationCutoff_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (p : ι × ι) (x : ι → Fin 3 → ℝ) :
    0 ≤ pairSeparationCutoff r p x := by
  unfold pairSeparationCutoff
  split
  · exact zero_le_one
  · exact sub_nonneg.2 positionBump.le_one

private theorem pairSeparationCutoff_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (p : ι × ι) (x : ι → Fin 3 → ℝ) :
    pairSeparationCutoff r p x ≤ 1 := by
  unfold pairSeparationCutoff
  split
  · exact le_rfl
  · exact sub_le_self _ positionBump.nonneg

theorem separationCutoff_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ) (x : ι → Fin 3 → ℝ) :
    0 ≤ separationCutoff r x :=
  Finset.prod_nonneg fun p _ ↦ pairSeparationCutoff_nonneg r p x

theorem separationCutoff_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ) (x : ι → Fin 3 → ℝ) :
    separationCutoff r x ≤ 1 :=
  Finset.prod_le_one₀ (fun p _ ↦ pairSeparationCutoff_nonneg r p x)
    (fun p _ ↦ pairSeparationCutoff_le_one r p x)

theorem separationCutoff_permute {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ)
    (σ : Equiv.Perm ι) (x : ι → Fin 3 → ℝ) :
    separationCutoff r (x ∘ σ) = separationCutoff r x := by
  have heq (p : ι × ι) : pairSeparationCutoff r p (x ∘ σ) =
      pairSeparationCutoff r ((σ.prodCongr σ) p) x := by
    rw [show (σ.prodCongr σ) p = (σ p.1, σ p.2) from rfl]
    simp only [pairSeparationCutoff, EmbeddingLike.apply_eq_iff_eq,
      scaledPositionDifference_apply, Function.comp_apply]
  simp only [separationCutoff, heq]
  exact (σ.prodCongr σ).prod_comp (fun p ↦ pairSeparationCutoff r p x)

private theorem pairSeparationCutoff_contDiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (p : ι × ι) : ContDiff ℝ smoothOrder (pairSeparationCutoff r p) := by
  by_cases h : p.1 = p.2
  · rw [pairSeparationCutoff_eq_const r p h]
    exact contDiff_const
  · rw [pairSeparationCutoff_eq_sub r p h]
    exact contDiff_const.sub (positionBump.contDiff.comp (scaledPositionDifference r p).contDiff)

theorem separationCutoff_contDiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) : ContDiff ℝ smoothOrder (separationCutoff r : (ι → Fin 3 → ℝ) → ℝ) := by
  unfold separationCutoff
  exact contDiff_prod (fun p _ ↦ pairSeparationCutoff_contDiff r p)

/-- The cutoff excludes every configuration with a distinct pair at
coordinate separation at most its radius. -/
theorem separationCutoff_zero_of_close {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℝ} (hr : 0 < r) (x : ι → Fin 3 → ℝ) {i j : ι} (hij : i ≠ j)
    (h : ‖x i - x j‖ ≤ r) : separationCutoff r x = 0 := by
  unfold separationCutoff
  apply Finset.prod_eq_zero (i := (i, j)) (Finset.mem_univ _)
  rw [pairSeparationCutoff_eq_sub r (i, j) hij]
  apply sub_eq_zero.2
  symm
  apply positionBump.one_of_mem_closedBall
  change dist (scaledPositionDifference r (i, j) x) 0 ≤ 1
  rw [dist_zero_right, scaledPositionDifference_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.2 hr.le)).trans_eq (inv_mul_cancel₀ hr.ne')

/-- All cutoffs equal one outside the union of the close-pair neighborhoods. -/
theorem separationCutoff_eq_one_of_far {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℝ} (hr : 0 < r) (x : ι → Fin 3 → ℝ)
    (h : ∀ i j, i ≠ j → 2 * r ≤ ‖x i - x j‖) : separationCutoff r x = 1 := by
  apply Finset.prod_eq_one
  intro p _
  by_cases hp : p.1 = p.2
  · rw [pairSeparationCutoff_eq_const r p hp]
  · rw [pairSeparationCutoff_eq_sub r p hp]
    change 1 - positionBump (scaledPositionDifference r p x) = 1
    rw [sub_eq_self]
    apply positionBump.zero_of_le_dist
    change (2 : ℝ) ≤ dist (scaledPositionDifference r p x) 0
    rw [dist_zero_right, scaledPositionDifference_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    exact (show (2 : ℝ) = r⁻¹ * (2 * r) by field_simp [hr.ne']).trans_le
      (mul_le_mul_of_nonneg_left (h p.1 p.2 hp) (inv_nonneg.2 hr.le))

private theorem fderiv_pairSeparationCutoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (p : ι × ι) (hp : p.1 ≠ p.2) (x : ι → Fin 3 → ℝ) :
    fderiv ℝ (pairSeparationCutoff r p) x =
      -((fderiv ℝ (positionBump : (Fin 3 → ℝ) → ℝ) (scaledPositionDifference r p x)).comp
        (scaledPositionDifference r p)) := by
  rw [pairSeparationCutoff_eq_sub r p hp, fderiv_const_sub]
  congr 1
  exact ((((positionBump.contDiff (n := 1)).differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp
    x (scaledPositionDifference r p).hasFDerivAt).fderiv

/-- A uniform derivative bound for the fixed-cell cutoff. Its constant
depends only on the number of particle labels. -/
theorem separationCutoff_fderiv_bound {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r > (0 : ℝ), ∀ x : ι → Fin 3 → ℝ,
      ‖fderiv ℝ (separationCutoff r) x‖ ≤ C * r⁻¹ := by
  obtain ⟨A, hA, hAb⟩ := fderiv_positionBump_bound
  refine ⟨(Fintype.card (ι × ι) : ℝ) * (A * 2), by positivity, fun r hr x ↦ ?_⟩
  have hpair (p : ι × ι) : ‖fderiv ℝ (pairSeparationCutoff r p) x‖ ≤ A * (2 * r⁻¹) := by
    by_cases hp : p.1 = p.2
    · rw [pairSeparationCutoff_eq_const r p hp, fderiv_fun_const, Pi.zero_apply, norm_zero]
      exact mul_nonneg hA (mul_nonneg (by norm_num) (inv_nonneg.2 hr.le))
    · rw [fderiv_pairSeparationCutoff r p hp x, norm_neg]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hAb _) (norm_scaledPositionDifference_le hr p) (norm_nonneg _) hA)
  unfold separationCutoff
  rw [fderiv_finsetProd (fun p _ ↦ (pairSeparationCutoff_contDiff r p).differentiable (by simp) |>.differentiableAt)]
  calc
    _ ≤ ∑ p : ι × ι, ‖(∏ j ∈ Finset.univ.erase p, pairSeparationCutoff r j x) •
        fderiv ℝ (pairSeparationCutoff r p) x‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι × ι, A * (2 * r⁻¹) := by
      apply Finset.sum_le_sum
      intro p _
      rw [norm_smul, Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ pairSeparationCutoff_nonneg r j x)]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (Finset.prod_le_one₀ (fun j _ ↦ pairSeparationCutoff_nonneg r j x)
          (fun j _ ↦ pairSeparationCutoff_le_one r j x))).trans (hpair p)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The derivative vanishes wherever every distinct pair is farther
apart than twice the cutoff radius. -/
theorem separationCutoff_fderiv_zero_of_far {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℝ} (hr : 0 < r) (x : ι → Fin 3 → ℝ)
    (h : ∀ i j, i ≠ j → 2 * r < ‖x i - x j‖) :
    fderiv ℝ (separationCutoff r) x = 0 := by
  unfold separationCutoff
  rw [fderiv_finsetProd (fun p _ ↦ (pairSeparationCutoff_contDiff r p).differentiable (by simp) |>.differentiableAt)]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : p.1 = p.2
  · rw [pairSeparationCutoff_eq_const r p hp, fderiv_fun_const, Pi.zero_apply, smul_zero]
  rw [fderiv_pairSeparationCutoff r p hp x]
  have hb : scaledPositionDifference r p x ∉ tsupport (positionBump : (Fin 3 → ℝ) → ℝ) := by
    rw [positionBump.tsupport_eq]
    change ¬ dist (scaledPositionDifference r p x) 0 ≤ 2
    rw [dist_zero_right, scaledPositionDifference_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    exact ((show (2 : ℝ) = r⁻¹ * (2 * r) by field_simp [hr.ne']).trans_lt
      (mul_lt_mul_of_pos_left (h p.1 p.2 hp) (inv_pos.2 hr))).not_ge
  rw [fderiv_of_notMem_tsupport ℝ hb, ContinuousLinearMap.zero_comp, neg_zero, smul_zero]

private theorem lintegral_sq_on_cube_le_of_collisionNeighborhood {ι : Type*} [Fintype ι]
    (S r M : ℝ) (f : (ι → Fin 3 → ℝ) → ℝ)
    (hf : ∀ x, ‖f x‖ ≤ M)
    (hsupport : ∀ x, ‖x‖ ≤ S → x ∉ collisionNeighborhood S r → f x = 0) :
    (∫⁻ x in Metric.closedBall (0 : ι → Fin 3 → ℝ) S, ENNReal.ofReal (f x ^ 2)) ≤
      ENNReal.ofReal (M ^ 2) * volume (collisionNeighborhood (ι := ι) S r) := by
  let C := Metric.closedBall (0 : ι → Fin 3 → ℝ) S
  let U := collisionNeighborhood (ι := ι) S r
  have hC : MeasurableSet C := Metric.isClosed_closedBall.measurableSet
  have hU : MeasurableSet U := (isClosed_collisionNeighborhood S r).measurableSet
  rw [← lintegral_indicator hC, ← lintegral_indicator_const hU]
  apply lintegral_mono
  intro x
  by_cases hxC : x ∈ C
  · rw [indicator_of_mem hxC]
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU]
      apply ENNReal.ofReal_le_ofReal
      simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
    · rw [indicator_of_notMem hxU, hsupport x (by simpa only [C, Metric.mem_closedBall, dist_zero_right]
        using hxC) hxU, zero_pow (by decide), ENNReal.ofReal_zero]
  · rw [indicator_of_notMem hxC]
    exact zero_le

private theorem far_of_notMem_collisionNeighborhood {ι : Type*} [Fintype ι]
    {S r : ℝ} {x : ι → Fin 3 → ℝ} (hS : ‖x‖ ≤ S) (h : x ∉ collisionNeighborhood S r) :
    ∀ i j, i ≠ j → r < ‖x i - x j‖ := by
  intro i j hij
  exact lt_of_not_ge fun hr ↦ h ⟨hS, i, j, hij, hr⟩

/-- The squared gradient mass of the collision cutoff in a fixed cell
is at most a constant times the exclusion radius. -/
theorem separationCutoff_lintegral_fderiv_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r > (0 : ℝ),
      (∫⁻ x in Metric.closedBall (0 : ι → Fin 3 → ℝ) S,
        ENNReal.ofReal (‖fderiv ℝ (separationCutoff r) x‖ ^ 2)) ≤ ENNReal.ofReal (C * r) := by
  obtain ⟨A, hA, hAb⟩ := separationCutoff_fderiv_bound (ι := ι)
  obtain ⟨D, hD, hDb⟩ := volume_collisionNeighborhood_le (ι := ι) S
  refine ⟨8 * D * A ^ 2, by positivity, fun r hr ↦ ?_⟩
  have hbound (x : ι → Fin 3 → ℝ) : ‖‖fderiv ℝ (separationCutoff r) x‖‖ ≤ A * r⁻¹ := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hAb r hr x
  have hzero (x : ι → Fin 3 → ℝ) (hS : ‖x‖ ≤ S) (hx : x ∉ collisionNeighborhood S (2 * r)) :
      ‖fderiv ℝ (separationCutoff r) x‖ = 0 := by
    rw [separationCutoff_fderiv_zero_of_far hr x (far_of_notMem_collisionNeighborhood hS hx), norm_zero]
  calc
    _ ≤ ENNReal.ofReal ((A * r⁻¹) ^ 2) * volume (collisionNeighborhood (ι := ι) S (2 * r)) :=
      lintegral_sq_on_cube_le_of_collisionNeighborhood S (2 * r) (A * r⁻¹) _ hbound hzero
    _ ≤ ENNReal.ofReal ((A * r⁻¹) ^ 2) * ENNReal.ofReal (D * (2 * r) ^ 3) := by
      gcongr
      exact hDb (2 * r) (by positivity)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      field_simp [hr.ne']
      ring

/-- The squared error of the cutoff relative to the constant one in a
fixed cell is at most a constant times the cubed exclusion radius. -/
theorem separationCutoff_lintegral_sub_one_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r > (0 : ℝ),
      (∫⁻ x in Metric.closedBall (0 : ι → Fin 3 → ℝ) S,
        ENNReal.ofReal ((separationCutoff r x - 1) ^ 2)) ≤ ENNReal.ofReal (C * r ^ 3) := by
  obtain ⟨D, hD, hDb⟩ := volume_collisionNeighborhood_le (ι := ι) S
  refine ⟨8 * D, by positivity, fun r hr ↦ ?_⟩
  have hbound (x : ι → Fin 3 → ℝ) : ‖separationCutoff r x - 1‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 (separationCutoff_le_one r x)), neg_sub]
    exact sub_le_self _ (separationCutoff_nonneg r x)
  have hzero (x : ι → Fin 3 → ℝ) (hS : ‖x‖ ≤ S) (hx : x ∉ collisionNeighborhood S (2 * r)) :
      separationCutoff r x - 1 = 0 := by
    rw [separationCutoff_eq_one_of_far hr x (fun i j hij ↦ (far_of_notMem_collisionNeighborhood hS hx i j hij).le),
      sub_self]
  calc
    _ ≤ ENNReal.ofReal ((1 : ℝ) ^ 2) * volume (collisionNeighborhood (ι := ι) S (2 * r)) :=
      lintegral_sq_on_cube_le_of_collisionNeighborhood S (2 * r) 1 _ hbound hzero
    _ ≤ ENNReal.ofReal (D * (2 * r) ^ 3) := by
      simpa only [one_pow, ENNReal.ofReal_one, one_mul] using hDb (2 * r) (by positivity)
    _ = _ := by congr 1; ring

end
end BoseEinstein
