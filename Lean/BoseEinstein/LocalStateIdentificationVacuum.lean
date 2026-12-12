import BoseEinstein.LocalStateCompactness

/-!
# Joint expectations with a vacuum compression

In the zero-temperature limit of Section 4.3, an upper-mode observable has
scalar compression to the vacuum sector. Projecting a joint state onto that
sector gives a quantitative factorization estimate for the joint expectation.
-/

namespace BoseEinstein

open scoped InnerProductSpace

theorem norm_mixedLocalExpectation_vacuum_sub_le {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p : ι → ℝ) (u : ι → H) (hp : ∀ i, 0 ≤ p i) (hP : HasSum p 1)
    (hu : ∀ i, ‖u i‖ ≤ 1) (P A B : H →L[ℂ] H) (b : ℂ)
    (hPnorm : ‖P‖ ≤ 1) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hproj : ∀ x, P (P x) = P x)
    (hself : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ)
    (hcomm : ∀ x, P (A x) = A (P x))
    (hcompress : ∀ x, P (B (P x)) = b • P x) :
    ‖mixedLocalExpectation p u (A * B) - b * mixedLocalExpectation p u A‖ ≤
      4 * Real.sqrt (∑' i, p i * ‖u i - P (u i)‖ ^ 2) := by
  let v : ι → H := fun i ↦ P (u i)
  let D : H →L[ℂ] H := A * B - b • A
  have hv (i : ι) : ‖v i‖ ≤ 1 :=
    (P.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hu i)).trans hPnorm)
  have hD : ‖D‖ ≤ 2 := by
    calc
      _ ≤ ‖A * B‖ + ‖b • A‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
        apply add_le_add
        · exact (norm_mul_le A B).trans ((mul_le_of_le_one_right (norm_nonneg _) hB).trans hA)
        · rw [norm_smul]
          exact (mul_le_of_le_one_right (norm_nonneg _) hA).trans hb
      _ = _ := by norm_num
  have hVacuum (x : H) : ⟪P x, D (P x)⟫_ℂ = 0 := by
    change ⟪P x, A (B (P x)) - b • A (P x)⟫_ℂ = 0
    rw [hself, map_sub, map_smul, hcomm (B (P x)), hcomm (P x), hcompress x, hproj x,
      map_smul, sub_self, inner_zero_right]
  have hZero : mixedLocalExpectation p v D = 0 := by
    rw [mixedLocalExpectation_apply p v hp hP.summable hv D]
    simp only [v, hVacuum, mul_zero, tsum_zero]
  have hCut := norm_mixedLocalExpectation_sub_le_sqrt p u v hp hP hu hv
  calc
    _ = ‖(mixedLocalExpectation p u - mixedLocalExpectation p v) D‖ := by
      change _ = ‖mixedLocalExpectation p u D - mixedLocalExpectation p v D‖
      rw [hZero, sub_zero]
      simp only [D, map_sub, map_smul, smul_eq_mul]
    _ ≤ ‖mixedLocalExpectation p u - mixedLocalExpectation p v‖ * ‖D‖ :=
      (mixedLocalExpectation p u - mixedLocalExpectation p v).le_opNorm D
    _ ≤ (2 * Real.sqrt (∑' i, p i * ‖u i - v i‖ ^ 2)) * 2 :=
      mul_le_mul hCut hD (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [v]; ring

end BoseEinstein
