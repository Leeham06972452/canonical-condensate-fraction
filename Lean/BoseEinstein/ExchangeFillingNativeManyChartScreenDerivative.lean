import BoseEinstein.ExchangeFillingNativeManyChartRouting
import BoseEinstein.ExchangeFillingNativeManyChartUpperScreen
import BoseEinstein.ExchangeFillingNativeManyChartLowerScreen
import BoseEinstein.ExchangeFillingNativeAuxGradient

/-! Actual torus differentiability of both canonical simultaneous screens. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Set
open scoped BigOperators
noncomputable section

variable {C ι : Type*} [Fintype C] [DecidableEq C] [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
local notation "InPoint" => ExchangeFillingManyChartInputPoint C L M
local notation:max "upperZone" K:arg => (canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4))

omit [Fintype C] [DecidableEq C] [Fintype ι] in
private theorem inputShiftAt_apply_scaled (a : ι) (j : Fin 3) (t : ℝ) (x : ι → InPoint) (i : ι) :
    inputShiftAt a j t x i = inputShiftPoint j ((if i = a then 1 else 0 : ℝ) * t) (x i) := by
  by_cases h : i = a
  · subst i
    simp [inputShiftAt]
  · rcases hx : x i with y | ⟨c, y⟩ <;> simp [inputShiftAt, inputShiftPoint, h, hx]

omit [Fintype C] [DecidableEq C] in
private theorem inputDirectionallyDifferentiable_screen_of_pair
    (P : C → Torus M → InPoint → ℝ)
    (hP : ∀ c y x j dy dx, DifferentiableAt ℝ
      (fun t ↦ P c (y + exchangeTorusShift M j (dy * t)) (inputShiftPoint j (dx * t) x)) 0)
    (a b : ι) (j : Fin 3) :
    InputDirectionallyDifferentiable a j
      (fun x : ι → InPoint ↦ match x b with
        | .inl _ => 0
        | .inr (c, y) => exchangeScreenAngle Finset.univ (fun i ↦ if i = b then 0 else P c y (x i))) := by
  intro x
  rcases hx : x b with y | ⟨c, y⟩
  · simp_rw [inputShiftAt_apply_scaled, hx, inputShiftPoint]
    exact differentiableAt_const _
  · simp_rw [inputShiftAt_apply_scaled, hx, inputShiftPoint]
    unfold exchangeScreenAngle
    apply DifferentiableAt.const_mul
    apply DifferentiableAt.const_sub
    apply DifferentiableAt.fun_finsetProd
    intro i _
    by_cases hi : i = b
    · simp [hi]
    · simp only [hi, ite_false]
      exact ((hP c y (x i) j (if b = a then 1 else 0) (if i = a then 1 else 0)).pow 2).const_sub 1

omit [Fintype C] in
/-- The simultaneous canonical upper screen is differentiable in every actual native direction. -/
theorem inputDirectionallyDifferentiable_upperScreenAngle {K r : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalUpper K) (hr : 0 < r)
    (hL : 6 * r < L.val) (hM : 6 * r < M.val) (a b : ι) (j : Fin 3) :
    InputDirectionallyDifferentiable a j (F.upperScreenAngle K r b) := by
  refine inputDirectionallyDifferentiable_screen_of_pair (F.upperPairScreen K r) ?_ a b j
  intro c y x d dy dx
  let H := 5 * K
  let δ := K / 8
  let ζ := upperZone K
  have hδ : 0 < δ := by unfold δ; positivity
  have hFit : H ≤ M.val := by rw [show H = F.H c from (hF.1 c).symm]; exact F.auxiliaryFits c
  have hab : K / 8 < K / 4 := by linarith
  have hSupp : Function.support ζ ⊆ localExchangeInset H δ := support_canonicalExchangeInsetCutoff_subset hab
  rcases x with x | ⟨e, z⟩
  · exact differentiableAt_exchangeFillingCrossTorusPair_shift L M (F.physicalOrigin c) (F.auxiliaryOrigin c)
      hδ hFit hr hL (contDiff_canonicalExchangeInsetCutoff _ _ _) hSupp x y d dx dy
  · by_cases he : e = c
    · subst e
      obtain ⟨A, hA, hBound⟩ := exists_canonicalExchangeInsetCutoff_fderiv_bound
      have hGrad (z : Fin 3 → ℝ) : ‖fderiv ℝ ζ z‖ ≤ A / (K / 4 - K / 8) := hBound _ _ _ hab z
      have hζ : ContDiff ℝ 1 ζ := (contDiff_canonicalExchangeInsetCutoff _ _ _).of_le (by simp)
      obtain ⟨_, hDeriv⟩ := hasDerivAt_exchangeFillingAuxPair_shift M (F.auxiliaryOrigin c)
        hFit hδ hr hM hζ hSupp (div_nonneg hA.le (sub_nonneg.mpr hab.le)) hGrad z y d dx dy
      simpa only [inputShiftPoint, upperPairScreen, ite_true] using hDeriv.differentiableAt
    · simpa only [inputShiftPoint, upperPairScreen, he, ite_false] using
        (differentiableAt_const (c := (0 : ℝ)) (x := (0 : ℝ)))

omit [Fintype C] [DecidableEq C] in
/-- The simultaneous canonical lower screen is differentiable in every actual native direction. -/
theorem inputDirectionallyDifferentiable_lowerScreenAngle {H K r : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r) (hL : 6 * r < L.val)
    (a b : ι) (j : Fin 3) :
    InputDirectionallyDifferentiable a j (F.lowerScreenAngle H K r b) := by
  refine inputDirectionallyDifferentiable_screen_of_pair (F.lowerPairScreen H K r) ?_ a b j
  intro c y x d dy dx
  rcases x with x | ⟨e, z⟩
  · have hFit : H ≤ M.val := (hF.1 c) ▸ F.auxiliaryFits c
    exact differentiableAt_exchangeFillingCrossTorusPair_shift L M (F.physicalOrigin c) (F.auxiliaryOrigin c)
      (by positivity : 0 < K / 4) hFit hr hL (contDiff_canonicalExchangeLowerScreen H K)
      (fun _ hz ↦ (support_canonicalExchangeLowerScreen_subset hK hz).1) x y d dx dy
  · exact differentiableAt_const _

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
