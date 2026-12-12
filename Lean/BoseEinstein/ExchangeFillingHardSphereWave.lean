import BoseEinstein.CanonicalExchangeCollarGeometry
import BoseEinstein.LocalExchangeScreeningTorus
import BoseEinstein.LocalExchangeInteractionScreening

/-!
# Hard-sphere exclusion under the exchange rotation

The receiving torus detects the same close pairs as the sending torus
whenever a coefficient moves a particle through the common chart. In the
lower-count exchange, close mixed pairs that contribute to either output
give a completed periodic proximity test on their auxiliary label.
-/

namespace BoseEinstein

open MeasureTheory

noncomputable section

private theorem exchangeCoefficient_zero_of_opposite {b : Bool} :
    localExchangeCoefficient 0 b (!b) = 0 := by
  cases b <;> simp [localExchangeCoefficient]

private theorem exchangeCoefficient_plateau_of_equal {b : Bool} :
    localExchangeCoefficient (Real.pi / 2) b b = 0 := by
  cases b <;> simp [localExchangeCoefficient, Real.cos_pi_div_two]

private theorem exchangeMixed_not_deterministic {α β : ℝ} (b : Bool)
    (h : localExchangeCoefficient α b false * localExchangeCoefficient β b true ≠ 0) :
    ¬ (α = 0 ∧ β = 0) ∧ ¬ (α = Real.pi / 2 ∧ β = Real.pi / 2) := by
  cases b
  · exact ⟨fun ⟨_, hβ⟩ ↦ h (by rw [hβ]; simp [localExchangeCoefficient]),
      fun ⟨hα, _⟩ ↦ h (by rw [hα, exchangeCoefficient_plateau_of_equal, zero_mul])⟩
  · exact ⟨fun ⟨hα, _⟩ ↦ h (by rw [hα]; simp [localExchangeCoefficient]),
      fun ⟨_, hβ⟩ ↦ h (by rw [hβ, exchangeCoefficient_plateau_of_equal, mul_zero])⟩

/-- A close pair in the receiving torus that includes a transferred
coordinate lies in the common chart and was close in the sending torus. -/
theorem exchangeFilling_transferredPair_close (L M : SideLength)
    (o : Torus L) (p : Torus M) {H a d : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (ha : 0 < a) (hd : d < a) {φ : (Fin 3 → ℝ) → ℝ}
    (hφ : Function.support φ ⊆ localExchangeInset H a)
    {x y : Torus L} {b : Bool}
    (hx : localExchangeCoefficient (localExchangeAngle L o φ x) b (!b) ≠ 0)
    (hxy : torusDistance L x y ≤ d) :
    x ∈ localExchangeCell L o H ∧ y ∈ localExchangeCell L o H ∧
      torusDistance M (localExchangeTransport L M o p x)
        (localExchangeTransport L M o p y) ≤ d := by
  have hx₀ : localExchangeAngle L o φ x ≠ 0 := fun hz ↦
    hx (by rw [hz, exchangeCoefficient_zero_of_opposite])
  have hx' : localExchangeLift L o x ∈ localExchangeInset H a := hφ hx₀
  have hy := localExchangeCell_mem_of_torusDistance_le L o hL hd hx' hxy
  exact ⟨localExchangeInset_subset ha hx', hy,
    (localExchangeTransport_torusDistance_le_iff L M o p hL hM hd hx' hy).2 hxy⟩

/-- In the lower-count physical output, any close mixed pair with nonzero
rotation coefficients completes the actual Stage A test on the auxiliary
torus. Here the physical point stays in place and the auxiliary point is
described in the receiving torus. -/
theorem exchangeFilling_lower_physicalPairTest_eq_one (L M : SideLength)
    (o : Torus L) (p : Torus M) {H K d r : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hL : H ≤ L.val) (hM : H ≤ M.val)
    (hd : d ≤ K / 2) (hdr : d ≤ 2 * r) {x y : Torus L}
    (hxy : torusDistance L x y ≤ d)
    (hCoeff : localExchangeCoefficient
      (localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K)) x) false false *
      localExchangeCoefficient
      (localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K)) y) false true ≠ 0) :
    exchangeTorusPairTest M r (localExchangeAngle M p (canonicalExchangeLowerScreen H K))
      (localExchangeTransport L M o p x) (localExchangeTransport L M o p y) = 1 := by
  let φ := canonicalExchangeRotationAngle H K (3 * K)
  have hy : localExchangeCoefficient (localExchangeAngle L o φ y) false (!false) ≠ 0 :=
    right_ne_zero_of_mul hCoeff
  have hyx : torusDistance L y x ≤ d := by rw [torusDistance_comm]; exact hxy
  obtain ⟨hyChart, hxChart, hDist⟩ := exchangeFilling_transferredPair_close L M o p hL hM
    hK (by linarith : d < K)
    (support_canonicalExchangeRotationAngle_subset (by linarith : K < 3 * K)) hy hyx
  have hMixed := exchangeMixed_not_deterministic false hCoeff
  have hMixed' : ¬ (localExchangeAngle M p φ (localExchangeTransport L M o p x) = 0 ∧
      localExchangeAngle M p φ (localExchangeTransport L M o p y) = 0) ∧
      ¬ (localExchangeAngle M p φ (localExchangeTransport L M o p x) = Real.pi / 2 ∧
        localExchangeAngle M p φ (localExchangeTransport L M o p y) = Real.pi / 2) := by
    rw [localExchangeAngle_transport L M o p φ hM hxChart,
      localExchangeAngle_transport L M o p φ hM hyChart]
    exact hMixed
  refine exchangeTorusPairTest_eq_one M hr _ ?_ (hDist.trans hdr)
  apply canonicalExchangeLowerScreen_eq_one_of_mixed_torus M p hK hM hd _ hMixed'
  rwa [torusDistance_comm]

/-- In the lower-count auxiliary output, a transferred physical point and
a retained auxiliary point give a completed test on their receiving torus. -/
theorem exchangeFilling_lower_auxiliaryPairTest_eq_one (M : SideLength)
    (p : Torus M) {H K d r : ℝ} (hK : 0 < K) (hr : 0 < r) (hM : H ≤ M.val)
    (hd : d ≤ K / 2) (hdr : d ≤ 2 * r) {x y : Torus M}
    (hxy : torusDistance M x y ≤ d)
    (hCoeff : localExchangeCoefficient
      (localExchangeAngle M p (canonicalExchangeRotationAngle H K (3 * K)) x) true false *
      localExchangeCoefficient
      (localExchangeAngle M p (canonicalExchangeRotationAngle H K (3 * K)) y) true true ≠ 0) :
    exchangeTorusPairTest M r (localExchangeAngle M p (canonicalExchangeLowerScreen H K)) x y = 1 := by
  refine exchangeTorusPairTest_eq_one M hr _
    (canonicalExchangeLowerScreen_eq_one_of_mixed_torus M p hK hM hd hxy
      (exchangeMixed_not_deterministic true hCoeff)) ?_
  rw [torusDistance_comm]
  exact hxy.trans hdr

/-- In the upper-count physical output, screening uses the prescribed
enlarged rotation zone and the periodic auxiliary pair test. -/
theorem exchangeFilling_upper_physicalPairTest_eq_one (L M : SideLength)
    (o : Torus L) (p : Torus M) {K d r : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hL : 5 * K ≤ L.val) (hM : 5 * K ≤ M.val)
    (hRange : 3 * r ≤ K / 4) (hdr : d ≤ 2 * r) {x y : Torus L}
    (hxy : torusDistance L x y ≤ d)
    (hCoeff : localExchangeCoefficient
      (localExchangeAngle L o (canonicalExchangeRotationAngle (5 * K) (K / 2) (3 * K / 2)) y)
        false true ≠ 0) :
    exchangeTorusPairTest M r
      (localExchangeAngle M p (canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4)))
      (localExchangeTransport L M o p x) (localExchangeTransport L M o p y) = 1 := by
  let φ := canonicalExchangeRotationAngle (5 * K) (K / 2) (3 * K / 2)
  have hab : K / 2 < 3 * K / 2 := by linarith
  have hd : d < K / 2 := by linarith
  have hyx : torusDistance L y x ≤ d := by rw [torusDistance_comm]; exact hxy
  obtain ⟨hyChart, _, hDist⟩ := exchangeFilling_transferredPair_close L M o p hL hM
    (by positivity : 0 < K / 2) hd (support_canonicalExchangeRotationAngle_subset hab) hCoeff hyx
  have hyAngle : localExchangeAngle L o φ y ≠ 0 := fun hz ↦
    hCoeff (by rw [hz]; simp [localExchangeCoefficient])
  refine exchangeTorusPairTest_eq_one M hr _ ?_ (hDist.trans hdr)
  change canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4)
    (localExchangeLift M p (localExchangeTransport L M o p y)) = 1
  rw [localExchangeLift_transport L M o p hM hyChart]
  exact canonicalExchangeUpperScreen_eq_one_near_rotation hK hRange hyAngle
    (show positionDisplacementNorm (localExchangeLift L o y - localExchangeLift L o y) ≤ 3 * r by
      simpa [positionDisplacementNorm] using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hr.le))

end
end BoseEinstein
