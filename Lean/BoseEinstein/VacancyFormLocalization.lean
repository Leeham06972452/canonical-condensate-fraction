import BoseEinstein.HardSphereGibbs
import BoseEinstein.VacancyCutoffBounds

/-!
# Weak-form energy identity for localization

Testing an eigenform against the squared cutoff cancels the mixed
gradient terms. The energy of a localized wave is the eigenvalue
times its new mass plus the squared cutoff derivatives.
-/

namespace BoseEinstein

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

/-- The localization identity expressed using the cutoff and its
derivatives as multiplication operators. -/
theorem cutoffEnergy_eq_of_weakEigenform {H P : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype P]
    (C : H →L[ℂ] H) (hC : IsSelfAdjoint C) (D : P → (H →L[ℂ] H)) (ψ : H) (u : P → H)
    (E : ℝ) (hWeak : (∑ p, ⟪u p, C (C (u p)) + (2 : ℂ) • C (D p ψ)⟫_ℂ) =
      (E : ℂ) * ⟪ψ, C (C ψ)⟫_ℂ) :
    (∑ p, ‖C (u p) + D p ψ‖ ^ 2) = E * ‖C ψ‖ ^ 2 + ∑ p, ‖D p ψ‖ ^ 2 := by
  have hSym (x y : H) : ⟪C x, y⟫_ℂ = ⟪x, C y⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hC x y
  have hNorm (x : H) : (⟪x, C (C x)⟫_ℂ).re = ‖C x‖ ^ 2 := by
    rw [← hSym x (C x)]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (C x)
  have hPoint (p : P) : ‖C (u p) + D p ψ‖ ^ 2 =
      (⟪u p, C (C (u p)) + (2 : ℂ) • C (D p ψ)⟫_ℂ).re + ‖D p ψ‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
      ← hSym (u p) (D p ψ), hNorm]
    norm_num
  have hReal := congrArg Complex.re hWeak
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hNorm] at hReal
  simp_rw [hPoint, Finset.sum_add_distrib, hReal]

set_option maxHeartbeats 650000 in
/-- On a hard-sphere eigenform, the analytic product rules for a cutoff
and its square give the exact localized energy. -/
theorem hardSphereEigenform_cutoffEnergy_eq (b : Box) (a : {a : ℝ // 0 < a})
    (i : HardSphereEigenIndex b a) (C : ConfigurationL2 b →L[ℂ] ConfigurationL2 b)
    (hC : IsSelfAdjoint C) (D : Direction b → (ConfigurationL2 b →L[ℂ] ConfigurationL2 b))
    (U V : hilbertFormDomain b (.hardSphere a)) :
    let u := hilbertJetEquiv b (hardSphereEigenform b a i).val
    let U' := hilbertJetEquiv b U.val
    let V' := hilbertJetEquiv b V.val
    U'.1 = C u.1 →
    (∀ p, U'.2 p = C (u.2 p) + D p u.1) →
    V'.1 = C (C u.1) →
    (∀ p, V'.2 p = C (C (u.2 p)) + (2 : ℂ) • C (D p u.1)) →
    quadraticEnergy b (.hardSphere a) U' =
      hardSphereEigenenergy b a i * ‖U'.1‖ ^ 2 + ∑ p, ‖D p u.1‖ ^ 2 := by
  intro u U' V' hU hGrad hV hSqGrad
  have hWeak := hardSphereEigenform_weakEq b a i V
  change (∑ p : Direction b, ⟪u.2 p, V'.2 p⟫_ℂ) = (hardSphereEigenenergy b a i : ℂ) * ⟪u.1, V'.1⟫_ℂ at hWeak
  simp only [hV, hSqGrad] at hWeak
  have h := cutoffEnergy_eq_of_weakEigenform C hC D u.1 u.2 (hardSphereEigenenergy b a i) hWeak
  simpa only [quadraticEnergy, Interaction.pairEnergy, zero_mul, integral_zero, add_zero, hU, hGrad] using h

end
end BoseEinstein
