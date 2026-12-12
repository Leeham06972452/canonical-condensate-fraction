import BoseEinstein.ExchangeFillingNativeInteraction

/-! Upper-chart screening removes every incoming interacting physical pair. -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal
noncomputable section

open private exchangeFillingChartSwap exchangeFillingChartCos exchangeFillingChartSin
  from BoseEinstein.ExchangeFillingLabelledSmoothWave
open private swapAt from BoseEinstein.ExchangeFillingCoordinateRotationWave

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "Point" => ExchangeFillingChartPoint L M M
local notation "InputPoint" => Torus L ⊕ Torus M
local notation:max "upperChart" K:arg => (5 * K)
local notation:max "upperAngle" K:arg => (canonicalExchangeRotationAngle (5 * K) (K / 2) (3 * K / 2))
local notation:max "upperScreen" K:arg => (canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4))

private theorem upperNativeSin_physical_inset {K : ℝ} (hK : 0 < K) {x : Torus L}
    (hx : exchangeFillingChartSin (D := M) o p (upperAngle K) (.inl (.inl x)) ≠ 0) :
    localExchangeLift L o x ∈ localExchangeInset (upperChart K) (K / 2) := by
  apply support_canonicalExchangeRotationAngle_subset (by linarith : K / 2 < 3 * K / 2)
  intro h0
  apply hx
  change Real.sin ((upperAngle K) (localExchangeLift L o x)) = 0
  rw [h0, Real.sin_zero]

private theorem upperNativeSwap_physical {K : ℝ} (hK : 0 < K) {x : Torus L}
    (hx : localExchangeLift L o x ∈ localExchangeInset (upperChart K) (K / 2)) :
    exchangeFillingChartSwap (D := M) o p (upperChart K) (.inl (.inl x)) =
      .inl (.inr (localExchangeTransport L M o p x)) := by
  change Sum.inl (localExchangeSwap L M o p (upperChart K) (.inl x)) = _
  rw [localExchangeSwap_inl_of_mem L M o p (localExchangeInset_subset (by positivity : 0 < K / 2) hx)]

set_option maxHeartbeats 700000 in
private theorem exchangeFillingNativeUpper_crossed_zero {K d r : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hL : upperChart K ≤ L.val) (hM : upperChart K ≤ M.val)
    (hRange : 3 * r ≤ K / 4) (hdr : d ≤ 2 * r) (U : (ι → InputPoint) → ℂ)
    {a b : ι} (hab : a ≠ b) (z : ι → Point) (x y : Torus L)
    (ha : z a = .inl (.inl x)) (hb : z b = .inl (.inl y)) (hNear : torusDistance L y x ≤ d)
    (hA : exchangeFillingChartSin o p (upperAngle K) (z a) ≠ 0) :
    exchangeFillingNativeRoutingValue (exchangeFillingNativeScreenAngle o p (upperScreen K) r true) U
      (swapAt (exchangeFillingChartSwap o p (upperChart K)) a z) = 0 := by
  let S := exchangeFillingChartSwap (D := M) o p (upperChart K)
  let t := swapAt S a z
  rw [ha] at hA
  have hx := upperNativeSin_physical_inset o p hK hA
  have hxCell : x ∈ localExchangeCell L o (upperChart K) := localExchangeInset_subset (by positivity : 0 < K / 2) hx
  let x' := localExchangeTransport L M o p x
  have hxa : t a = .inl (.inr x') := by
    have ha' : t a = S (z a) := by simp [t, swapAt]
    rw [ha', ha]
    exact upperNativeSwap_physical o p hK hx
  have hya : t b = .inl (.inl y) := by simpa [t, swapAt, hab.symm] using hb
  have hx' : x' ∈ localExchangeCell M p (upperChart K) := localExchangeTransport_mem L M o p hM hxCell
  have hInv := localExchangeTransport_inverse L M o p hM hxCell
  have hCoeff : localExchangeCoefficient (localExchangeAngle L o (upperAngle K) x) false true ≠ 0 := hA
  have hComplete := exchangeFillingNativeCrossTorus_upper_physical_eq_one L M o p hK hr hL hM hRange hdr
    (x := y) hx' (by rwa [hInv]) (by rwa [hInv])
  apply exchangeFillingNativeRoutedScreen_zero_of_complete o p _ r true U t a b hxa hab.symm
  rw [hya]
  exact hComplete

set_option maxHeartbeats 850000 in
private theorem exchangeFillingNativeUpper_double_zero {K d r : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hL : upperChart K ≤ L.val) (hM : upperChart K ≤ M.val)
    (hd : d < K / 2) (hdr : d ≤ 2 * r) (U : (ι → InputPoint) → ℂ)
    {a b : ι} (hab : a ≠ b) (z : ι → Point) (x y : Torus L)
    (ha : z a = .inl (.inl x)) (hb : z b = .inl (.inl y)) (hNear : torusDistance L x y ≤ d)
    (hA : exchangeFillingChartSin o p (upperAngle K) (z a) ≠ 0)
    (hB : exchangeFillingChartSin o p (upperAngle K) (z b) ≠ 0) :
    exchangeFillingNativeRoutingValue (exchangeFillingNativeScreenAngle o p (upperScreen K) r true) U
      (swapAt (exchangeFillingChartSwap o p (upperChart K)) b
        (swapAt (exchangeFillingChartSwap o p (upperChart K)) a z)) = 0 := by
  let S := exchangeFillingChartSwap (D := M) o p (upperChart K)
  let t := swapAt S b (swapAt S a z)
  rw [ha] at hA
  rw [hb] at hB
  have hx := upperNativeSin_physical_inset o p hK hA
  have hy := upperNativeSin_physical_inset o p hK hB
  have hxCell : x ∈ localExchangeCell L o (upperChart K) := localExchangeInset_subset (by positivity : 0 < K / 2) hx
  have hyCell : y ∈ localExchangeCell L o (upperChart K) := localExchangeInset_subset (by positivity : 0 < K / 2) hy
  let x' := localExchangeTransport L M o p x
  let y' := localExchangeTransport L M o p y
  have hxa : t a = .inl (.inr x') := by
    have h : t a = S (z a) := by simp [t, swapAt, hab]
    rw [h, ha]
    exact upperNativeSwap_physical o p hK hx
  have hyb : t b = .inl (.inr y') := by
    have h : t b = S (z b) := by simp [t, swapAt, hab.symm]
    rw [h, hb]
    exact upperNativeSwap_physical o p hK hy
  have hDist : torusDistance M x' y' ≤ d :=
    (localExchangeTransport_torusDistance_le_iff L M o p hL hM hd hx hyCell).mpr hNear
  have hZone : localExchangeAngle M p (upperScreen K) x' = 1 := by
    change (upperScreen K) (localExchangeLift M p (localExchangeTransport L M o p x)) = 1
    rw [localExchangeLift_transport L M o p hM hxCell]
    apply canonicalExchangeInsetCutoff_eq_one_of_mem (by linarith : K / 8 < K / 4)
    intro j hj
    obtain ⟨h1, h2⟩ := hx j hj
    exact ⟨by linarith, by linarith⟩
  have hDone := exchangeTorusPairTest_eq_one M hr _ hZone (hDist.trans hdr)
  apply exchangeFillingNativeRoutedScreen_zero_of_complete o p _ r true U t a b hxa hab.symm
  rw [hyb]
  exact hDone

set_option maxHeartbeats 900000 in
/-- At a close physical output pair, only the original physical–physical
stay branch survives: mixed and double-auxiliary inputs are screened. -/
theorem exchangeFillingNativeUpper_physicalPair_expand {K d r : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hL : upperChart K ≤ L.val) (hM : upperChart K ≤ M.val)
    (hRange : 3 * r ≤ K / 4) (hdr : d ≤ 2 * r) (U : (ι → InputPoint) → ℂ)
    {a b : ι} (hab : a ≠ b) (z : ι → Point) (x y : Torus L)
    (ha : z a = .inl (.inl x)) (hb : z b = .inl (.inl y)) (hNear : torusDistance L x y ≤ d) :
    let V := exchangeFillingNativeRoutingValue (exchangeFillingNativeScreenAngle o p (upperScreen K) r true) U
    let c := exchangeFillingChartCos (D := M) o p (upperAngle K)
    exchangeFillingPointwiseChartRotation o p (upperChart K) (upperAngle K) [a, b] V z =
      ((c (z a) * c (z b) : ℝ) : ℂ) * V z := by
  let S := exchangeFillingChartSwap (D := M) o p (upperChart K)
  let c := exchangeFillingChartCos (D := M) o p (upperAngle K)
  let s := exchangeFillingChartSin (D := M) o p (upperAngle K)
  let V := exchangeFillingNativeRoutingValue (exchangeFillingNativeScreenAngle o p (upperScreen K) r true) U
  have hA : ((s (z a) * c (z b) : ℝ) : ℂ) * V (swapAt S a z) = 0 := by
    by_cases hS : s (z a) = 0
    · simp [hS]
    · have hY : torusDistance L y x ≤ d := by rwa [torusDistance_comm]
      have h : V (swapAt S a z) = 0 :=
        exchangeFillingNativeUpper_crossed_zero o p hK hr hL hM hRange hdr U hab z x y ha hb hY hS
      rw [h, mul_zero]
  have hB : ((c (z a) * s (z b) : ℝ) : ℂ) * V (swapAt S b z) = 0 := by
    by_cases hS : s (z b) = 0
    · simp [hS]
    · have h : V (swapAt S b z) = 0 :=
        exchangeFillingNativeUpper_crossed_zero o p hK hr hL hM hRange hdr U hab.symm z y x hb ha hNear hS
      rw [h, mul_zero]
  have hBoth : ((s (z a) * s (z b) : ℝ) : ℂ) * V (swapAt S b (swapAt S a z)) = 0 := by
    by_cases hSa : s (z a) = 0
    · simp [hSa]
    by_cases hSb : s (z b) = 0
    · simp [hSb]
    have h : V (swapAt S b (swapAt S a z)) = 0 :=
      exchangeFillingNativeUpper_double_zero o p hK hr hL hM (by linarith) hdr U hab z x y ha hb hNear hSa hSb
    rw [h, mul_zero]
  change exchangeFillingPointwiseChartRotation o p _ _ [a, b] V z = _
  have h := exchangeFillingPointwiseChartPair_expand o p hab (upperChart K) (upperAngle K) V z
  change _ = ((c (z a) * c (z b) : ℝ) : ℂ) * V z + _ + _ + _ at h
  rwa [hB, hA, hBoth, add_zero, add_zero, add_zero] at h

end
end BoseEinstein
