import BoseEinstein.VacancyMeshJensen
import BoseEinstein.VacancyHeatJensen
import BoseEinstein.VacancyHoleMask
import BoseEinstein.HalfPeriodKernelContraction

/-!
# Spectral bound on the dyadic vacancy trace

The heat step between two exterior masks gives a finite trace after
raising it to the number of intervals in the period. The localized
eigenvectors give a uniform trace lower bound on all dyadic meshes.
-/

namespace BoseEinstein

open OAI.HardSphere
open scoped InnerProductSpace
noncomputable section

/-- The temperature associated to one step of a dyadic half-period. -/
def vacancyStepTemperature (T : Temperature) (n : ℕ) : Temperature :=
  ⟨((2 ^ (n + 1) : ℕ) : ℝ) * T.val, mul_pos (by positivity) T.property⟩

/-- One hard-sphere heat step with observations at both endpoints. -/
def hardSphereVacancyStep (b : Box) (a : {a : ℝ // 0 < a}) (r : ℝ) (z : Torus b.side)
    (T : Temperature) (n : ℕ) : HardSphereL2 b a.val →L[ℂ] HardSphereL2 b a.val :=
  let P := hardSphereHoleMask b a r z
  let S := vacancyStepTemperature T n
  P * hardSphereHeat b a S.val⁻¹ (inv_nonneg.mpr S.property.le) * P

set_option maxHeartbeats 800000 in
theorem isSelfAdjoint_hardSphereVacancyStep (b : Box) (a : {a : ℝ // 0 < a}) (r : ℝ) (z : Torus b.side)
    (T : Temperature) (n : ℕ) : IsSelfAdjoint (hardSphereVacancyStep b a r z T n) := by
  let P := hardSphereHoleMask b a r z
  let S := vacancyStepTemperature T n
  let H := hardSphereHeat b a S.val⁻¹ (inv_nonneg.mpr S.property.le)
  have hP : IsSelfAdjoint P := isSelfAdjoint_hardSphereHoleMask b a r z
  have hH : IsSelfAdjoint H := isSelfAdjoint_hardSphereHeat b a (inv_pos.mpr S.property)
  change star (P * H * P) = P * H * P
  rw [star_mul, star_mul, hP.star_eq, hH.star_eq, ← mul_assoc]

private theorem hardSphereVacancyStep_diagonal_cutoff (b : Box) (a : {a : ℝ // 0 < a}) {r : ℝ}
    (hr : r ≤ 9 * a.val / 4) (z : Torus b.side) (T : Temperature) (n : ℕ) (f : HardSphereL2 b a.val) :
    let S := vacancyStepTemperature T n
    let x := hardSphereRadialCutoff b a z f
    ⟪x, hardSphereVacancyStep b a r z T n x⟫_ℂ =
      ⟪x, hardSphereHeat b a S.val⁻¹ (inv_nonneg.mpr S.property.le) x⟫_ℂ := by
  intro S x
  let P := hardSphereHoleMask b a r z
  let H := hardSphereHeat b a S.val⁻¹ (inv_nonneg.mpr S.property.le)
  have hP := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_hardSphereHoleMask b a r z)
  have hp : P x = x := hardSphereHoleMask_cutoff_apply b a hr z f
  change ⟪x, P (H (P x))⟫_ℂ = ⟪x, H x⟫_ℂ
  rw [← (show ⟪P x, H (P x)⟫_ℂ = ⟪x, P (H (P x))⟫_ℂ from hP _ _), hp]

set_option maxHeartbeats 850000 in
/-- A localized eigenvector's Boltzmann weight is bounded by its
squared heat norm after a dyadic half-period in the hole. -/
theorem radialVacancyTrialWeight_le_dyadic_heatNorm_sq (b : Box) (a : {a : ℝ // 0 < a})
    (hL : 6 * a.val < b.side.val) {r : ℝ} (hr : r ≤ 9 * a.val / 4) (z : Torus b.side)
    (T : Temperature) (n : ℕ) (i : HardSphereEigenIndex b a) :
    let x := hardSphereRadialCutoff b a z (hardSphereEigenbasis b a i)
    let E := hardSphereEigenenergy b a i * radialVacancyEigenMass b a z i + radialVacancyEigenError b a hL z i
    trialBoltzmannWeight T (radialVacancyEigenMass b a z i) E ≤
      ‖(hardSphereVacancyStep b a r z T n ^ (2 ^ n : ℕ)) x‖ ^ 2 := by
  intro x E
  let S := vacancyStepTemperature T n
  let K := hardSphereVacancyStep b a r z T n
  let U := radialVacancyEigenTrial b a hL z i
  have hMass : radialVacancyEigenMass b a z i = ‖x‖ ^ 2 := rfl
  have hEmb : hardSphereFormEmbedding b a U = x := hardSphereFormEmbedding_radialVacancyEigenTrial b a hL z i
  have hE := quadraticEnergy_radialVacancyEigenTrial b a hL z i
  have hStep := trialBoltzmannWeight_le_hardSphereHeat_diagonal b a S U
  dsimp only at hStep
  rw [hEmb, hE, ← hardSphereVacancyStep_diagonal_cutoff b a hr z T n (hardSphereEigenbasis b a i)] at hStep
  change ‖x‖ ^ 2 * Real.exp (-(E / ‖x‖ ^ 2) / S.val) ≤ (⟪x, K x⟫_ℂ).re at hStep
  have h := norm_sq_exp_le_re_inner_dyadic_pow K (isSelfAdjoint_hardSphereVacancyStep b a r z T n)
    x (n + 1) (-(E / ‖x‖ ^ 2) / S.val) hStep
  have hT : ((2 ^ (n + 1) : ℕ) : ℝ) * (-(E / ‖x‖ ^ 2) / S.val) = -(E / ‖x‖ ^ 2) / T.val := by
    change ((2 ^ (n + 1) : ℕ) : ℝ) * (-(E / ‖x‖ ^ 2) / (((2 ^ (n + 1) : ℕ) : ℝ) * T.val)) = _
    have hp : ((2 ^ (n + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hp, T.property.ne']
  have hSquare : (⟪x, (K ^ (2 ^ (n + 1) : ℕ)) x⟫_ℂ).re = ‖(K ^ (2 ^ n : ℕ)) x‖ ^ 2 := by
    let A := K ^ (2 ^ n : ℕ)
    have hA : IsSelfAdjoint A := (isSelfAdjoint_hardSphereVacancyStep b a r z T n).pow _
    have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA
    have hNext : ⟪x, (K ^ (2 ^ (n + 1) : ℕ)) x⟫_ℂ = ⟪A x, A x⟫_ℂ := by
      rw [pow_succ (2 : ℕ), pow_mul, pow_two]
      exact (hs x (A x)).symm
    rw [hNext]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hT, hSquare] at h
  simpa only [trialBoltzmannWeight, hMass] using h

set_option maxHeartbeats 900000 in
theorem summable_hardSphereVacancyHalfTrace (b : Box) (a : {a : ℝ // 0 < a}) (r : ℝ)
    (z : Torus b.side) (T : Temperature) (n : ℕ) :
    Summable (fun i ↦ ‖(hardSphereVacancyStep b a r z T n ^ (2 ^ n : ℕ)) (hardSphereEigenbasis b a i)‖ ^ 2) := by
  let P := hardSphereHoleMask b a r z
  let S := vacancyStepTemperature T n
  let H := hardSphereHeat b a S.val⁻¹ (inv_nonneg.mpr S.property.le)
  let K := hardSphereVacancyStep b a r z T n
  let B := hardSphereEigenbasis b a
  have hPn : ContinuousLinearMap.opNorm P ≤ 1 := norm_hardSphereHoleMask_le b a r z
  have hP (y : HardSphereL2 b a.val) : ‖P y‖ ≤ ‖y‖ :=
    (P.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) hPn)
  have hH (y : HardSphereL2 b a.val) : ‖H y‖ ≤ ‖y‖ := by
    let J := hardSphereZeroExtension b a
    have hs : killedTransition b.particles b.side a.val S.val⁻¹ (J y) = J (H y) :=
      DFunLike.congr_fun (killedTransition_comp_hardSphereZeroExtension b a (inv_pos.mpr S.property)) y
    change ‖J (H y)‖ ≤ ‖J y‖
    rw [← hs]
    exact killedTransition_apply_contraction b.particles b.side a.val S.val⁻¹ (J y)
  have hK (y : HardSphereL2 b a.val) : ‖K y‖ ≤ ‖y‖ := (hP _).trans ((hH _).trans (hP _))
  have hPow (m : ℕ) (y : HardSphereL2 b a.val) : ‖(K ^ m) y‖ ≤ ‖y‖ := by
    induction m with
    | zero => simp only [pow_zero, one_apply_eq_self, le_refl]
    | succ m ih =>
      rw [pow_succ']
      exact (hK _).trans ih
  have hDom (i : HardSphereEigenIndex b a) : ‖(K ^ (2 ^ n : ℕ)) (B i)‖ ≤ ‖H (P (B i))‖ := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show (2 ^ n : ℕ) ≠ 0 by positivity)
    rw [hm, pow_succ]
    exact (hPow m (K (B i))).trans (hP _)
  let S₂ : Temperature := ⟨S.val / 2, div_pos S.property (by positivity)⟩
  have hTrace : Summable (fun i ↦ ‖H (B i)‖ ^ 2) := by
    refine (hardSphereBoltzmannTrace b a S₂).1.congr (fun i ↦ ?_)
    rw [show H (B i) = (Real.exp (-S.val⁻¹ * hardSphereEigenenergy b a i) : ℂ) • B i from
      hardSphereHeat_eigenbasis b a S.val⁻¹ (inv_nonneg.mpr S.property.le) i,
      norm_smul, B.orthonormal.norm_eq_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), pow_two, ← Real.exp_add]
    unfold boltzmannWeight
    congr 1
    change -hardSphereEigenenergy b a i / (S.val / 2) = _
    field_simp [S.property.ne']
    ring
  apply summable_of_sum_le (fun i ↦ sq_nonneg _) (c := ∑' i, ‖H (B i)‖ ^ 2)
  intro s
  refine (Finset.sum_le_sum (fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hDom i) 2)).trans ?_
  exact sum_norm_sq_operator_cutoffs_le_trace H (isSelfAdjoint_hardSphereHeat b a (inv_pos.mpr S.property)) P
    hPn B hTrace B B.orthonormal s

/-- The localized eigenbasis tests against the finite-mesh hole heat trace. -/
theorem radialVacancyTrialWeight_sum_le_dyadic_trace (b : Box) (a : {a : ℝ // 0 < a})
    (hL : 6 * a.val < b.side.val) {r : ℝ} (hr : r ≤ 9 * a.val / 4) (z : Torus b.side) (T : Temperature)
    (n : ℕ) (s : Finset (HardSphereEigenIndex b a)) :
    (∑ i ∈ s, trialBoltzmannWeight T (radialVacancyEigenMass b a z i)
      (hardSphereEigenenergy b a i * radialVacancyEigenMass b a z i + radialVacancyEigenError b a hL z i)) ≤
        ∑' i, ‖(hardSphereVacancyStep b a r z T n ^ (2 ^ n : ℕ)) (hardSphereEigenbasis b a i)‖ ^ 2 := by
  let M := hardSphereRadialCutoff b a z
  let A := hardSphereVacancyStep b a r z T n ^ (2 ^ n : ℕ)
  let B := hardSphereEigenbasis b a
  refine (Finset.sum_le_sum (fun i _ ↦ radialVacancyTrialWeight_le_dyadic_heatNorm_sq b a hL hr z T n i)).trans ?_
  exact sum_norm_sq_operator_cutoffs_le_trace A ((isSelfAdjoint_hardSphereVacancyStep b a r z T n).pow _)
    M (norm_hardSphereRadialCutoff_le b a z) B (summable_hardSphereVacancyHalfTrace b a r z T n)
    B B.orthonormal s

end
end BoseEinstein
