import BoseEinstein.LocalSobolevSupremum
import BoseEinstein.LocalCubeCoercivity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Local second-order Sobolev bounds with a compact smooth cutoff
-/

namespace BoseEinstein

open Filter Function MeasureTheory Metric Set
open scoped Real SchwartzMap Laplacian ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_laplacian_le_iteratedFDeriv_two (hE : Module.finrank ℝ E = 3)
    (g : E → ℂ) (x : E) : ‖(Δ g) x‖ ≤ 3 * ‖iteratedFDeriv ℝ 2 g x‖ := by
  let e := stdOrthonormalBasis ℝ E
  change ‖(Δ g) x‖ ≤ _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g e]
  have hNorm (i : Fin (Module.finrank ℝ E)) :
      ‖iteratedFDeriv ℝ 2 g x ![e i, e i]‖ ≤ ‖iteratedFDeriv ℝ 2 g x‖ :=
    (ContinuousMultilinearMap.le_opNorm _ ![e i, e i]).trans_eq (by
      rw [Fin.prod_univ_two]
      simp [e])
  calc
    _ ≤ ∑ i, ‖iteratedFDeriv ℝ 2 g x ![e i, e i]‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (Module.finrank ℝ E), ‖iteratedFDeriv ℝ 2 g x‖ :=
      Finset.sum_le_sum (fun i _ ↦ hNorm i)
    _ = _ := by simp [hE, nsmul_eq_mul]

private theorem norm_sq_sum_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

set_option maxHeartbeats 2000000 in
/-- A fixed-ball supremum bound using only orders zero, one and two of the
derivative on a ball of radius three. -/
theorem exists_local_sobolev_supremum_unit (hE : Module.finrank ℝ E = 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : E → ℂ), ContDiff ℝ ∞ g → ∀ x ∈ closedBall (0 : E) 2,
      ‖g x‖ ^ 2 ≤ C * ∫ y in closedBall (0 : E) 3,
        (‖g y‖ ^ 2 + ‖iteratedFDeriv ℝ 1 g y‖ ^ 2 + ‖iteratedFDeriv ℝ 2 g y‖ ^ 2) := by
  let χ : ContDiffBump (0 : E) := ⟨2, 3, by norm_num, by norm_num⟩
  let χS : 𝓢(E, ℝ) := χ.hasCompactSupport.toSchwartzMap χ.contDiff
  let W (k : ℕ) := SchwartzMap.seminorm ℝ 0 k χS
  let M : ℝ := 1 + W 1 + W 2
  let c : ℝ := ((2 * π) ^ 2)⁻¹
  let H : ℝ := M * (1 + 6 * c)
  let J : ℝ := ∫ k : E, ((1 + ‖k‖ ^ 2 : ℝ)⁻¹) ^ 2
  let B := closedBall (0 : E) 3
  have hW₀ (k : ℕ) : 0 ≤ W k := apply_nonneg _ _
  have hM₁ : 1 ≤ M := by dsimp only [M]; linarith only [hW₀ 1, hW₀ 2]
  have hM₀ : 0 ≤ M := zero_le_one.trans hM₁
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hJ₀ : 0 ≤ J := integral_nonneg (fun _ ↦ sq_nonneg _)
  refine ⟨J * (3 * H ^ 2), mul_nonneg hJ₀ (by positivity), ?_⟩
  intro g hg x hx
  let ψ (y : E) := χ y • g y
  have hψ : ContDiff ℝ ∞ ψ := χ.contDiff.smul hg
  let f : 𝓢(E, ℂ) := χ.hasCompactSupport.smul_right.toSchwartzMap hψ
  have hB : IsCompact B := isCompact_closedBall _ _
  have hSup : tsupport ψ ⊆ B := by
    have h := tsupport_smul_subset_left (χ : E → ℝ) g
    rw [χ.tsupport_eq] at h
    exact h
  have hfx : f x = g x := by
    change χ x • g x = g x
    rw [χ.one_of_mem_closedBall hx, one_smul]
  have hχ₀ (y : E) : ‖iteratedFDeriv ℝ 0 χ y‖ ≤ M := by
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (χ.nonneg)]
    exact χ.le_one.trans hM₁
  have hχₖ (k : ℕ) (y : E) : ‖iteratedFDeriv ℝ k χ y‖ ≤ W k := χS.norm_iteratedFDeriv_le_seminorm ℝ k y
  have hD₂ (y : E) :
      ‖iteratedFDeriv ℝ 2 ψ y‖ ≤ M *
        (‖g y‖ + 2 * ‖iteratedFDeriv ℝ 1 g y‖ + ‖iteratedFDeriv ℝ 2 g y‖) := by
    have h := norm_iteratedFDeriv_smul_le (f := (χ : E → ℝ)) χ.contDiff hg y (n := 2) (by simp)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, one_mul,
      Nat.sub_zero, Nat.reduceSub, norm_iteratedFDeriv_zero] at h
    refine h.trans ?_
    have hχ (y : E) : ‖χ y‖ ≤ M := by simpa only [norm_iteratedFDeriv_zero] using hχ₀ y
    have hχ₁ : ‖iteratedFDeriv ℝ 1 χ y‖ ≤ M := (hχₖ 1 y).trans (by
      dsimp only [M]; linarith only [hW₀ 2])
    have hχ₂ : ‖iteratedFDeriv ℝ 2 χ y‖ ≤ M := (hχₖ 2 y).trans (by
      dsimp only [M]; linarith only [hW₀ 1])
    calc
      _ ≤ M * ‖iteratedFDeriv ℝ 2 g y‖ + 2 * M * ‖iteratedFDeriv ℝ 1 g y‖ + M * ‖g y‖ :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right (hχ y) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hχ₁ (by norm_num)) (norm_nonneg _)))
          (mul_le_mul_of_nonneg_right hχ₂ (norm_nonneg _))
      _ = _ := by ring
  let p (y : E) := f y - c • (Δ f) y
  let A (y : E) := ‖g y‖
  let D (y : E) := ‖iteratedFDeriv ℝ 1 g y‖
  let F (y : E) := ‖iteratedFDeriv ℝ 2 g y‖
  have hP (y : E) : ‖p y‖ ≤ H * (A y + D y + F y) := by
    have hχy : ‖χ y‖ ≤ M := by simpa only [norm_iteratedFDeriv_zero] using hχ₀ y
    have hfy : ‖f y‖ ≤ M * A y := by
      change ‖χ y • g y‖ ≤ _
      exact (norm_smul _ _).le.trans (mul_le_mul_of_nonneg_right hχy (norm_nonneg _))
    have hLap : ‖(Δ f) y‖ ≤ 3 * (M * (A y + 2 * D y + F y)) := by
      rw [SchwartzMap.laplacian_apply]
      exact (norm_laplacian_le_iteratedFDeriv_two hE ψ y).trans
        (mul_le_mul_of_nonneg_left (hD₂ y) (by norm_num))
    calc
      _ ≤ ‖f y‖ + c * ‖(Δ f) y‖ := by
        dsimp only [p]
        exact (norm_sub_le (f y) (c • (Δ f) y)).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hc])
      _ ≤ M * A y + c * (3 * (M * (A y + 2 * D y + F y))) :=
        add_le_add hfy (mul_le_mul_of_nonneg_left hLap hc)
      _ ≤ _ := by
        dsimp only [H]
        nlinarith only [mul_nonneg (mul_nonneg hM₀ hc) (norm_nonneg (g y)),
          mul_nonneg (mul_nonneg hM₀ hc) (norm_nonneg (iteratedFDeriv ℝ 2 g y)),
          mul_nonneg hM₀ (norm_nonneg (iteratedFDeriv ℝ 1 g y)),
          mul_nonneg hM₀ (norm_nonneg (iteratedFDeriv ℝ 2 g y))]
  have hPSq (y : E) : ‖p y‖ ^ 2 ≤ (3 * H ^ 2) * (A y ^ 2 + D y ^ 2 + F y ^ 2) := by
    calc
      _ ≤ (H * (A y + D y + F y)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hP y) 2
      _ = H ^ 2 * (A y + D y + F y) ^ 2 := mul_pow _ _ _
      _ ≤ H ^ 2 * (3 * (A y ^ 2 + D y ^ 2 + F y ^ 2)) :=
        mul_le_mul_of_nonneg_left (norm_sq_sum_three_le _ _ _) (sq_nonneg _)
      _ = _ := by ring
  have hOutside (y : E) (hy : y ∉ B) : p y = 0 := by
    have hOut : y ∉ tsupport ψ := fun h ↦ hy (hSup h)
    have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport hOut
    have hD : iteratedFDeriv ℝ 2 ψ y = 0 := by
      by_contra! h
      exact hOut (support_iteratedFDeriv_subset 2 (show y ∈ Function.support (iteratedFDeriv ℝ 2 ψ) from h))
    have hLap : (Δ f) y = 0 := by
      apply norm_eq_zero.mp
      rw [SchwartzMap.laplacian_apply]
      have h := norm_laplacian_le_iteratedFDeriv_two hE ψ y
      rw [hD, norm_zero, mul_zero] at h
      exact le_antisymm h (norm_nonneg _)
    simp [p, hfy, hLap]
  have hInt : Integrable (fun y ↦ ‖p y‖ ^ 2) :=
    ((f - c • (Δ f)).memLp 2).integrable_norm_pow (by norm_num)
  have hAF : Continuous (fun y ↦ A y ^ 2 + D y ^ 2 + F y ^ 2) :=
    ((hg.continuous.norm.pow 2).add ((hg.continuous_iteratedFDeriv (by simp)).norm.pow 2)).add
      ((hg.continuous_iteratedFDeriv (by simp)).norm.pow 2)
  have hGInt : IntegrableOn (fun y ↦ (3 * H ^ 2) * (A y ^ 2 + D y ^ 2 + F y ^ 2)) B :=
    (hAF.continuousOn.integrableOn_compact hB).const_mul _
  have hIntegral : (∫ y, ‖p y‖ ^ 2) ≤ (3 * H ^ 2) * ∫ y in B, A y ^ 2 + D y ^ 2 + F y ^ 2 := by
    have hInd : (∫ y, ‖p y‖ ^ 2) = ∫ y in B, ‖p y‖ ^ 2 := by
      rw [← integral_indicator hB.measurableSet]
      refine integral_congr_ae (Eventually.of_forall (fun y ↦ ?_))
      by_cases hy : y ∈ B
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy]
        change ‖p y‖ ^ 2 = 0
        rw [hOutside y hy, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    rw [hInd, ← integral_const_mul]
    exact integral_mono_ae hInt.integrableOn hGInt (Eventually.of_forall hPSq)
  have h := schwartz_norm_sq_le_integral_bessel_two hE f x
  rw [hfx] at h
  change ‖g x‖ ^ 2 ≤ J * (∫ y, ‖p y‖ ^ 2) at h
  change ‖g x‖ ^ 2 ≤ (J * (3 * H ^ 2)) * ∫ y in B, A y ^ 2 + D y ^ 2 + F y ^ 2
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hIntegral hJ₀)

end
end BoseEinstein
