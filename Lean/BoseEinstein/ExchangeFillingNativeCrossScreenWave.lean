import BoseEinstein.ExchangeFillingParametricChartWave
import BoseEinstein.LocalExchangeScreeningTorus
import BoseEinstein.ExchangeFillingHardSphereWave

/-! Native mixed-pair screening in the physical and auxiliary tori. -/

namespace BoseEinstein

open Set
noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- Screen an auxiliary coordinate in the chart using a periodic
proximity test against a physical particle. The zone leaves a margin at
the auxiliary chart boundary, so the lifted transport is used only inside. -/
def exchangeFillingCrossTorusPairTest (L M : SideLength) (o : Torus L) (p : Torus M) (r : ℝ)
    (ζ : (Fin 3 → ℝ) → ℝ) (x : Torus L) (y : Torus M) : ℝ :=
  localExchangeAngle M p ζ y *
    exchangeTorusPairTest L r (fun _ ↦ 1) x (localExchangeTransport M L p o y)

/-- The native cross-torus pair screen is smooth on the full Cartesian
covers of both species, including the seams of the original tori. -/
theorem contDiff_exchangeFillingCrossTorusPairTest (L M : SideLength) (o : Torus L) (p : Torus M)
    {H δ r : ℝ} (hδ : 0 < δ) (hM : H ≤ M.val) (hr : 0 < r) (hL : 6 * r < L.val)
    {ζ : (Fin 3 → ℝ) → ℝ} (hζ : ContDiff ℝ smoothOrder ζ)
    (hsupp : Function.support ζ ⊆ localExchangeInset H δ) :
    ContDiff ℝ smoothOrder (fun xy : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      exchangeFillingCrossTorusPairTest L M o p r ζ (localExchangeProject L o xy.1)
        (localExchangeProject M p xy.2)) := by
  let χ (z : Fin 3 → ℝ) : ℂ := ζ z
  have hχ : ContDiff ℝ smoothOrder χ := Complex.ofRealCLM.contDiff.comp hζ
  have hSupport : Function.support χ ⊆ localExchangeInset H δ := by
    intro z hz
    exact hsupp (fun hn ↦ hz (by simp [χ, hn]))
  let F (xy : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℂ :=
    exchangeTorusPairTest L r (fun _ ↦ 1)
      (localExchangeProject L o xy.1) (localExchangeProject L o xy.2)
  have hF : ContDiff ℝ smoothOrder F := by
    have h := Complex.ofRealCLM.contDiff.comp
      (contDiff_exchangeTorusPairTest L hr hL (fun _ ↦ 1) contDiff_const)
    convert h using 1
    funext z
    change ((exchangeTorusPairTest L r (fun _ ↦ 1) (localExchangeProject L o z.1)
      (localExchangeProject L o z.2) : ℝ) : ℂ) =
      ((exchangeTorusPairTest L r (fun _ ↦ 1) (localTorusPositionProject L z.1)
        (localTorusPositionProject L z.2) : ℝ) : ℂ)
    simp only [exchangeTorusPairTest, localExchangeProject, add_sub_add_right_eq_sub]
  have h := Complex.reCLM.contDiff.comp
    (contDiff_exchangeFilling_chartPayload M p hδ hM hχ hSupport hF)
  convert h using 1
  funext z
  change (_ : ℝ) = (χ _ * F _).re
  simp only [χ, F, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

/-- The native cross-torus screen is complete on a close particle pair
when the auxiliary point is in the unit zone. -/
theorem exchangeFillingCrossTorusPairTest_eq_one (L M : SideLength) (o : Torus L) (p : Torus M)
    {r : ℝ} (hr : 0 < r) (ζ : (Fin 3 → ℝ) → ℝ) {x : Torus L} {y : Torus M}
    (hZone : localExchangeAngle M p ζ y = 1)
    (hxy : torusDistance L (localExchangeTransport M L p o y) x ≤ 2 * r) :
    exchangeFillingCrossTorusPairTest L M o p r ζ x y = 1 := by
  rw [exchangeFillingCrossTorusPairTest, hZone, one_mul]
  exact exchangeTorusPairTest_eq_one L hr _ rfl hxy

/-- A native cross test can be active only in the auxiliary zone and
within the stated periodic distance of the physical particle. -/
theorem exchangeFillingCrossTorusPairTest_active (L M : SideLength) (o : Torus L) (p : Torus M)
    {r : ℝ} (hr : 0 < r) (ζ : (Fin 3 → ℝ) → ℝ) {x : Torus L} {y : Torus M}
    (h : exchangeFillingCrossTorusPairTest L M o p r ζ x y ≠ 0) :
    localExchangeAngle M p ζ y ≠ 0 ∧ torusDistance L (localExchangeTransport M L p o y) x < 3 * r := by
  refine ⟨left_ne_zero_of_mul h, lt_of_not_ge (fun hdist ↦ h ?_)⟩
  rw [exchangeFillingCrossTorusPairTest, exchangeTorusPairTest_eq_zero L hr _ hdist, mul_zero]

end
end BoseEinstein
